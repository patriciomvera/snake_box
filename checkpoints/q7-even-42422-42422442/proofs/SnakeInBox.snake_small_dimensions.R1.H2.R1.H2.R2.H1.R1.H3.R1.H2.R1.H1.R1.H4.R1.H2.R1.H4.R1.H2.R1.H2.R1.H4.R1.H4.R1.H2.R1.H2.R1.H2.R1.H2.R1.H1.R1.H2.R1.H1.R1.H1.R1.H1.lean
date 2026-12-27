import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s35740 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 57349) (lf 57349)) (node (lf 119307280490633) (lf 783705505637187600) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288703145) (lf 8855337969871575646252) (lf 106115288703145) (lf 106115288703145)) (node (lf 778323) (lf 1605700) (lf 778323) (lf 778323))) (node (node (lf 79791760533807327459983364) (lf 3539291) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239724199943) (lf 7896026202248525037592) (lf 30239724199943) (lf 30239724199943)) (node (lf 581699) (lf 131953475846196) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 134152767569976) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046286980976582794) (lf 810737553727979550) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739125901) (lf 8855301932278463594524) (lf 130303739125901) (lf 130303739125901)) (node (lf 972888033719779464) (lf 81372987424776) (lf 972888033719779464) (lf 972888033719779464)) (lf 1080994218402152652)) (node (node (lf 86321931657349) (lf 123156241842260) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025301) (lf 8855337962174994251806) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 90169483231246) (lf 64327135043605) (lf 64327135043605)) (lf 7852597305))) (node (node (node (lf 1335443) (lf 3457327) (lf 1335443) (lf 1335443)) (node (lf 121506572181645) (lf 7896071233846752313360) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564861) (lf 7084369475098456277038) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 108864805060676) (lf 14832738461) (lf 14832738461))) (node (node (lf 110512261111941) (lf 3244397) (lf 110512261111941) (lf 110512261111941)) (node (lf 22542605918217) (lf 1080947480969510936) (lf 22542605918217) (lf 22542605918217)) (node (lf 918844288368394372) (lf 123157516910646) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911015) (lf 134155988795496) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938927759) (lf 963862690173468712) (lf 96217938927759) (lf 96217938927759)) (node (lf 11142328850567594852390) (lf 123155772080156) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5167947789) (lf 134149546344456) (lf 5167947789) (lf 5167947789)) (lf 16040943791)) (node (node (lf 30238650327047) (lf 6641512492847125954576) (lf 30238650327047) (lf 30238650327047)) (node (lf 93694038668630720082395158) (lf 8855220874082240544808) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215052822) (lf 130851816718356) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16175079617))) (node (node (node (lf 11074084997) (lf 3473729) (lf 11074084997) (lf 11074084997)) (node (lf 303139) (lf 131951059927056) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 117659421818926) (lf 12953559197) (lf 12953559197)) (node (lf 1876131) (lf 135255500439656) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 101716168335497) (lf 6641584557038233780252) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486466154191170060422) (lf 117660629778496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608430249) (lf 9076843020541638803512) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1224988445433233416) (lf 95668451049518) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1466419) (lf 8855211861385427648542) (lf 1466419) (lf 1466419)) (node (lf 16040681671) (lf 7305739390291907379208) (lf 16040681671) (lf 16040681671)) (lf 16577896691)) (node (node (lf 100615985488007) (lf 702640712344371216) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 105564391079976) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 108861718052886) (lf 1777753) (lf 1777753)) (lf 3211529))) (node (node (node (lf 10134560903) (lf 3244369) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 8855193843688383250456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 105565196386356) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 9003074047650059616292) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049483) (lf 10201096216) (lf 95118293049483) (lf 95118293049483)) (node (lf 3154468875) (lf 95667980976156) (lf 3154468875) (lf 3154468875)) (node (lf 57729259970569) (lf 1080976068271833164) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071986469458493610) (lf 8707908146763358076998) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 945853788350218387) (lf 12215148598) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 64325255864341) (lf 98966650126366) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510157841) (lf 8707908112678497615880) (lf 6510157841) (lf 6510157841)) (lf 7986798647)) (node (node (lf 48932092846103) (lf 6420223621556246741008) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655833) (lf 8855446054063609479208) (lf 3825655833) (lf 3825655833)) (node (lf 6510288969) (lf 9003074039953478221846) (lf 6510288969) (lf 6510288969)) (lf 3424537)))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 1106053) (lf 1106053)) (node (lf 972861642219094152) (lf 7527082309176361648144) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 864792845495992488) (lf 112161729380396) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810635) (lf 1933420) (lf 1810635) (lf 1810635))) (node (node (lf 79791760605869320014209028) (lf 3440993) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 127005338443943) (lf 8265006119719660945432) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630403) (lf 8855301946572114755638) (lf 1630403) (lf 1630403)) (node (lf 7986864231) (lf 129755526299716) (lf 7986864231) (lf 7986864231))) (node (node (lf 17043571204107) (lf 918823944785068062) (lf 17043571204107) (lf 17043571204107)) (node (lf 130304812884109) (lf 8265042150715703230492) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663051) (lf 7231799291609604079624) (lf 1663051) (lf 1663051)) (lf 1080994217999302828)) (node (node (lf 6641530511650192507012) (lf 14362632278) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 6936804533563976614036) (lf 1008893184392724510) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974708232082422267924) (lf 134149948997646) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1693418338862825528))) (node (node (node (lf 872488965) (lf 3522869) (lf 872488965) (lf 872488965)) (node (lf 120958896808076) (lf 7527172381168909221904) (lf 120958896808076) (lf 120958896808076)) (node (lf 1564843) (lf 100067235512366) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 134153572876356) (lf 6376054815) (lf 6376054815))) (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112241161) (lf 8855446045267516456984) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 8265042170506912530496) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 135256305746036) (lf 1908841) (lf 1908841))) (node (node (lf 10671480971) (lf 783720897659125804) (lf 10671480971) (lf 10671480971)) (node (lf 91277957943849737030778894) (lf 7084306415907579953182) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886871749) (lf 9002749773083725561864) (lf 130305886871749) (lf 130305886871749)) (lf 1958063)) (node (node (lf 87421443301523) (lf 8264825971336519286800) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407757334) (lf 8264952085320225423400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415303) (lf 108861583835156) (lf 135804250415303) (lf 135804250415303)) (lf 3195139))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 1351843) (lf 8264843990133075312664) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 7379517383576880857140) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 8707610890496253411364) (lf 1892515) (lf 1892515))) (node (node (lf 24740152582155) (lf 9663963152) (lf 24740152582155) (lf 24740152582155)) (node (lf 128105521160357) (lf 8264898035527627112476) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259987013) (lf 8265060189303468556360) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789159081) (lf 7969885260326791331908) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 79724123619464) (lf 13087653934) (lf 79724123619464) (lf 79724123619464)) (node (lf 3691405331) (lf 783713202218582046) (lf 3691405331) (lf 3691405331)) (node (lf 15973564614) (lf 7969876220142187741192) (lf 15973564614) (lf 15973564614)) (lf 16577880243)) (node (node (lf 6715326495144419672198) (lf 6346391609265000529936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 8265042157312772997160) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603545) (lf 130851950936086) (lf 48934106603545) (lf 48934106603545)) (lf 3358987))) (node (node (node (lf 11208351879) (lf 3424597) (lf 11208351879) (lf 11208351879)) (node (lf 99517145063557) (lf 8264916047727113371672) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564831) (lf 109963242962996) (lf 1564831) (lf 1564831)) (node (lf 6778560549) (lf 127554489745446) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743109) (lf 774708756574732316) (lf 95117487743109) (lf 95117487743109)) (node (lf 15772000427) (lf 7527082315773431414812) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 131955086458956) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722662957) (lf 9003074076237361938520) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 29139004497941) (lf 12886237248) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 8264961087021922041886) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1513262256455483408) (lf 90169349013516) (lf 1513262256455483408) (lf 1513262256455483408)) (lf 135805995245751)) (node (node (lf 48932092846089) (lf 7527028265980833103888) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339638497305) (lf 7379508371979579588652) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709622509769) (lf 118758262374436) (lf 123709622509769) (lf 123709622509769)) (lf 3375389)))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 1597573) (lf 1597573)) (node (lf 972878684850651272) (lf 7084369458605781860368) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845361676440) (lf 11543412780) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510321749) (lf 107764488110136) (lf 6510321749) (lf 6510321749))) (node (node (lf 92919001325703) (lf 3162467) (lf 92919001325703) (lf 92919001325703)) (node (lf 127005875364007) (lf 7896107267041817853976) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 109963377180726) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 129755660517446) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603750407) (lf 10940039198) (lf 25840603750407) (lf 25840603750407)) (node (lf 1062952877763674252) (lf 8855355975473992138780) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1925323) (lf 1114120) (lf 1925323) (lf 1925323)) (lf 16175194347)) (node (node (lf 810733704834072708) (lf 15033720928) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857884217955877012) (lf 8855401012569777553438) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 91269397528596) (lf 65426915254343) (lf 65426915254343)) (lf 2023663))) (node (node (node (lf 1409392645) (lf 3506487) (lf 1409392645) (lf 1409392645)) (node (lf 1288081172555022350) (lf 918813494458548240) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362575925) (lf 900815588623450158) (lf 4362575925) (lf 4362575925)) (node (lf 15101305049) (lf 134153707094086) (lf 15101305049) (lf 15101305049))) (node (node (lf 7379454317793297612932) (lf 3252619) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57728185999369) (lf 7084261378811794538524) (lf 57728185999369) (lf 57728185999369)) (node (lf 98531217821732469624815622) (lf 7896125303430559924288) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258153) (lf 9002893914660080746552) (lf 7047258153) (lf 7047258153))) (node (node (lf 11745222791) (lf 963864889196724268) (lf 11745222791) (lf 11745222791)) (node (lf 105015105872015) (lf 8855193846986918133790) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793800333) (lf 101164197019656) (lf 121509793800333) (lf 121509793800333)) (lf 7584194665)) (node (node (lf 100615985504407) (lf 6198808649475800924176) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 8264961092519480180776) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 134150351650836) (lf 118211661586583) (lf 118211661586583)) (lf 3293443))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351717) (lf 8264852997332330070040) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 8855256909476329340980) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 127554355527716) (lf 1990851) (lf 1990851))) (node (node (lf 42334217707533) (lf 734172511369134104) (lf 42334217707533) (lf 42334217707533)) (node (lf 1044936279962468516) (lf 7527046286976412385308) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 4899528713) (lf 1080973869248577608) (lf 4899528713) (lf 4899528713)) (node (lf 1049465172316979368) (lf 9076689904751377694788) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1204243) (lf 98966985932852) (lf 1204243) (lf 1204243)) (node (lf 16308936883) (lf 6715425577628246376478) (lf 16308936883) (lf 16308936883)) (node (lf 130855441318030) (lf 9076680864566774104072) (lf 130855441318030) (lf 130855441318030)) (lf 7852433461)) (node (node (lf 7896026205551489900678) (lf 7084261372214724771856) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558581) (lf 8855355982071061905448) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401673) (lf 101165136543766) (lf 5973401673) (lf 5973401673)) (lf 3408145))) (node (node (node (lf 13356032135) (lf 3359063) (lf 13356032135) (lf 13356032135)) (node (lf 125906229436549) (lf 6715425574329711493144) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702584) (lf 112162266251316) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 8707691956389057855526) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552868493) (lf 900809546141335580) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633859947400709554314) (lf 8855247889082935050268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906183) (lf 15033172052) (lf 128107668906183) (lf 128107668906183)) (lf 13429734148749317144620)) (node (node (lf 46731190509573) (lf 13423108168) (lf 46731190509573) (lf 46731190509573)) (node (lf 99517816152213) (lf 864777995511398430) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933395) (lf 118756651761676) (lf 5704933395) (lf 5704933395)) (lf 1112522164304265398)) (node (node (lf 10330573028832560971784) (lf 7084324422609508073488) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543129) (lf 8855247897879028072492) (lf 4362543129) (lf 4362543129)) (node (lf 123159866687688) (lf 101166210285606) (lf 123159866687688) (lf 123159866687688)) (lf 3490077)))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 1597575) (lf 1597575)) (node (lf 1279072875734867988) (lf 8855256889685120040976) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 516147) (lf 123156845821996) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 129754720993336) (lf 6241820701) (lf 6241820701))) (node (node (lf 92918464454789) (lf 3178857) (lf 92918464454789) (lf 92918464454789)) (node (lf 8486322021408760414342) (lf 8855355973274968883224) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907840344261) (lf 12214501430) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257863) (lf 134154915053656) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956875) (lf 819747502097350696) (lf 9731956875) (lf 9731956875)) (node (lf 25841409253391) (lf 1080949679992766492) (lf 25841409253391) (lf 25841409253391)) (node (lf 5167996997) (lf 118756383326216) (lf 5167996997) (lf 5167996997)) (lf 1974511)) (node (node (lf 47830836387863) (lf 16107044931) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508519) (lf 7084324435803647606824) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151174) (lf 108861583835156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16510730430))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 104464276177038) (lf 1008885487811330064) (lf 104464276177038) (lf 104464276177038)) (node (lf 4094074909) (lf 112161863598126) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 130856380121176) (lf 1892581) (lf 1892581))) (node (node (lf 9814001136676590682123) (lf 3449251) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 10920940896786378424328) (lf 7895918118056491204636) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 13490512007) (lf 1080969471202066496) (lf 13490512007) (lf 13490512007)) (node (lf 7047028777) (lf 9076770962947600744504) (lf 7047028777) (lf 7047028777))) (node (node (lf 9346855575561) (lf 819750800632234030) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071952929991475342) (lf 7379472335485979164702) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 990904631520952460) (lf 127552476479496) (lf 990904631520952460) (lf 990904631520952460)) (lf 16175194345)) (node (node (lf 118209782161559) (lf 6715317483540607893520) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968418983) (lf 864783493069537320) (lf 135801968418983) (lf 135801968418983)) (node (lf 972895731106496662) (lf 8707908119275567382548) (lf 972895731106496662) (lf 972895731106496662)) (lf 3514795))) (node (node (node (lf 1543626759) (lf 3342663) (lf 1543626759) (lf 1543626759)) (node (lf 88253503491431971867082756) (lf 7084306412609045069848) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575599) (lf 864790090139303988) (lf 12953575599) (lf 12953575599)) (node (lf 7852597349) (lf 9002839860469435924516) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017453136398098436) (lf 918823944382414872) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1044936279962452104) (lf 94568469331996) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5973286981) (lf 8855446071655795523656) (lf 5973286981) (lf 5973286981)) (node (lf 16040960235) (lf 8707908145663846449220) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161191059) (lf 12080144436) (lf 14161191059) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 810734799982854174) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7584096333) (lf 9076689871766028861448) (lf 7584096333) (lf 7584096333)) (lf 134706416615604)) (node (node (lf 31337759301653) (lf 8264852992934283558928) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558569) (lf 11274977320) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287332377) (lf 135249997512726) (lf 53332287332377) (lf 53332287332377)) (lf 3162391))) (node (node (node (lf 22541666230281) (lf 3539287) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526037914533249156) (lf 8264952076524132401176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575609) (lf 12080283700) (lf 12953575609) (lf 12953575609)) (node (lf 16443547845) (lf 107764488110136) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552966797) (lf 10940022812) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532865973856059428) (lf 7527136358968959959068) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502109321) (lf 131956428636256) (lf 119310502109321) (lf 119310502109321)) (lf 132507057823949)) (node (node (lf 83418980840616371656237060) (lf 13691543628) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916265447573) (lf 105563719991326) (lf 103916265447573) (lf 103916265447573)) (node (lf 1089988771729391762) (lf 7231952416195958210572) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7986815065)) (node (node (lf 101715094462601) (lf 8855211853688846254096) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974297) (lf 864785692092792876) (lf 101717107974297) (lf 101717107974297)) (node (lf 123159866572952) (lf 130853024677926) (lf 123159866572952) (lf 123159866572952)) (lf 3440927))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 155653) (lf 155653)) (node (lf 119309428007061) (lf 95667175669776) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703129) (lf 109962706092076) (lf 106115288703129) (lf 106115288703129)) (node (lf 680011) (lf 1622086) (lf 680011) (lf 680011))) (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120682653817520134) (lf 8264961083723387158552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614467) (lf 7379562420672666271798) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 135252279214136) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046286980775231620) (lf 819744752982736926) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915460010125) (lf 105563585773596) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044945627757707400) (lf 7305577260705321746440) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1080994218402152620)) (node (node (lf 99516339658901) (lf 1335380) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915996881045) (lf 109961766567966) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632900) (lf 1163278) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852466233))) (node (node (node (lf 1597587) (lf 3391797) (lf 1597587) (lf 1597587)) (node (lf 103364630315148) (lf 8265006115321614434320) (lf 103364630315148) (lf 103364630315148)) (node (lf 1548467) (lf 7379517380278345973806) (lf 1548467) (lf 1548467)) (node (lf 123160135041180) (lf 118760409858116) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 92919001391241) (lf 3260781) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112241189) (lf 10201235480) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 131953610063926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 135255500439656) (lf 16577781959) (lf 16577781959))) (node (node (lf 10671497359) (lf 11275624488) (lf 10671497359) (lf 10671497359)) (node (lf 11142328842320922066958) (lf 131951865233436) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7315496973) (lf 90169080578056) (lf 7315496973) (lf 7315496973)) (lf 1958119)) (node (node (lf 47832447049751) (lf 6715299469142098378768) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 95668786282536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748167) (lf 134150351650836) (lf 119311441748167) (lf 119311441748167)) (lf 16107962560))) (node (node (node (lf 13221568645) (lf 3506497) (lf 13221568645) (lf 13221568645)) (node (lf 319523) (lf 6641530511643681980440) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 123156980039726) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 134156257230956) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 128105521160359) (lf 7084306414808068325404) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 123158187999296) (lf 1646665) (lf 1646665)) (node (lf 132506789388489) (lf 8781713129760258621496) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 79724190736521) (lf 963865988708352046) (lf 79724190736521) (lf 79724190736521)) (node (lf 3691421747) (lf 94568603549726) (lf 3691421747) (lf 3691421747)) (node (lf 13624729743) (lf 8707691939896383438856) (lf 13624729743) (lf 13624729743)) (lf 16443662547)) (node (node (lf 118208171532423) (lf 8855139796094808195088) (lf 118208171532423) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 7527172394363048755240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 118757322850326) (lf 53332287348821) (lf 53332287348821)) (lf 3227913))) (node (node (node (lf 11208302727) (lf 3293521) (lf 11208302727) (lf 11208302727)) (node (lf 99517413531813) (lf 92369177608216) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564855) (lf 7527172400960118521908) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 101166210285606) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093899) (lf 13087473688) (lf 112710479093899) (lf 112710479093899)) (node (lf 7181033515) (lf 6715425576528734748700) (lf 7181033515) (lf 7181033515)) (node (lf 7047159881) (lf 13690896460) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 8707908156658962727000) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 12214362166) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 7084369466302363254814) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583899665) (lf 9003056017858387312648) (lf 7583899665) (lf 7583899665)) (lf 7986667575)) (node (node (lf 31337759285257) (lf 6641584550441164013584) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542185) (lf 123156577386536) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287234073) (lf 91270471270436) (lf 53332287234073) (lf 53332287234073)) (lf 3473689)))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 1138821) (lf 1138821)) (node (lf 972878684850667668) (lf 810727103401459728) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845495992472) (lf 963864884029325356) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728715) (lf 1949806) (lf 1728715) (lf 1728715))) (node (node (lf 84122371432583) (lf 3490145) (lf 84122371432583) (lf 84122371432583)) (node (lf 100616656707719) (lf 105563317338136) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 105565330604086) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 130855037943876) (lf 7449927751) (lf 7449927751))) (node (node (lf 17043571204103) (lf 89620801552414) (lf 17043571204103) (lf 17043571204103)) (node (lf 846771849111306380) (lf 109961632350236) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679563) (lf 7305586267904576503816) (lf 1679563) (lf 1679563)) (lf 1957999)) (node (node (lf 702645114753925252) (lf 14362001475) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9002857885867424759972) (lf 1080950779504394270) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400518164) (lf 101164599672846) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1693418338862694456))) (node (node (node (lf 1409359877) (lf 3359031) (lf 1409359877) (lf 1409359877)) (node (lf 990895282651824268) (lf 900799095949033488) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1466539) (lf 8265006131814288850990) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 118760544075846) (lf 1843297) (lf 1843297))) (node (node (lf 6198790635083801870468) (lf 3309935) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833158153) (lf 123155503644696) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504451858498) (lf 8855337980866691924032) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7584161895) (lf 7305793459875714990136) (lf 7584161895) (lf 7584161895))) (node (node (lf 11745222795) (lf 810742501865848876) (lf 11745222795) (lf 11745222795)) (node (lf 96218744414351) (lf 7379454321087469649950) (lf 96218744414351) (lf 96218744414351)) (node (lf 112713566560397) (lf 91268592222216) (lf 112713566560397) (lf 112713566560397)) (lf 1974385)) (node (node (lf 100615582834835) (lf 8855121781696298680336) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957927) (lf 8855247895680004816936) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 118757188632596) (lf 119311441649815) (lf 119311441649815)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 3195205) (lf 11074183301) (lf 11074183301)) (node (lf 1368227) (lf 8855139800492854706200) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 7527091336166825705524) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 9002758795676143108132) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888523) (lf 10939924496) (lf 24740957888523) (lf 24740957888523)) (node (lf 128104447385737) (lf 8855193845887406506012) (lf 128104447385737) (lf 128104447385737)) (node (lf 40136939708425) (lf 8855355999663247949896) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461640) (lf 8560181070686570725444) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731948684) (lf 864790095440904244) (lf 9731948684) (lf 9731948684)) (node (lf 7717969971) (lf 8264925058224903012382) (lf 7717969971) (lf 7717969971)) (node (lf 13557612686) (lf 8560172030501967134728) (lf 13557612686) (lf 13557612686)) (lf 16309182643)) (node (node (lf 7895918115861830975622) (lf 6420178585559972954128) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 8855337967672552390696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 134150485868566) (lf 53332287348809) (lf 53332287348809)) (lf 3178765))) (node (node (node (lf 13355835527) (lf 3473749) (lf 13355835527) (lf 13355835527)) (node (lf 125906229469349) (lf 94568200896536) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 918833285667848244) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 129753513033766) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787525) (lf 783715955829489692) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745452171) (lf 810733700471226396) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125765) (lf 1008923970718318676) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722466349) (lf 9076897081329353392216) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46731190542357) (lf 12885450816) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740197) (lf 8855256897381701435422) (lf 101716973740197) (lf 101716973740197)) (node (lf 1513271052548505616) (lf 1146892) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 16577781975)) (node (node (lf 10330573011789929414664) (lf 92368640737296) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825639465) (lf 7527082324569524437036) (lf 3825639465) (lf 3825639465)) (node (lf 123709622509721) (lf 127554355527716) (lf 123709622509721) (lf 123709622509721)) (lf 3391773)))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 1138823) (lf 1138823)) (node (lf 1286173) (lf 7527091316375616405520) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 8265105209906579554348) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 108863999754296) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187370119) (lf 3195235) (lf 110511187370119) (lf 110511187370119)) (node (lf 6715398561535624495238) (lf 8265042148516679974936) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681079912863791333380) (lf 8265060179407863906358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 130855172161606) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961448974183116652550) (lf 10603749406) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8707709974640019669132) (lf 112160655638556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 101164197019656) (lf 1663115) (lf 1663115)) (lf 132507192090799)) (node (node (lf 810733705035423876) (lf 15033172035) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9002857885867424645268) (lf 117658348077086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 1212436) (lf 48934106488855) (lf 48934106488855)) (lf 2023615))) (node (node (node (lf 2483134469) (lf 3522871) (lf 2483134469) (lf 2483134469)) (node (lf 1288081174635470870) (lf 8855355968876922372112) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4362575917) (lf 8265042160611307880494) (lf 4362575917) (lf 4362575917)) (node (lf 15101296856) (lf 135253218738246) (lf 15101296856) (lf 15101296856))) (node (node (lf 7379454317793767399558) (lf 3375481) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10920724715757726105608) (lf 7379409283991684235292) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12027736550504384708614) (lf 112163071557696) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584161865) (lf 7969885253729721565240) (lf 7584161865) (lf 7584161865))) (node (node (lf 11745353871) (lf 11544059948) (lf 11745353871) (lf 11745353871)) (node (lf 131403384938639) (lf 92369580261406) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 107761266884616) (lf 130305886822541) (lf 130305886822541)) (lf 1657386792662171752)) (node (node (lf 118208171548823) (lf 6346382602065745772560) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 8855256902879259574312) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 8707691946493453205524) (lf 135804116164759) (lf 135804116164759)) (lf 3350935))) (node (node (node (lf 1543577607) (lf 3162439) (lf 1543577607) (lf 1543577607)) (node (lf 29140078370853) (lf 86871619387416) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228309023) (lf 100067638165556) (lf 4228309023) (lf 4228309023)) (node (lf 1990819) (lf 129753378816036) (lf 1990819) (lf 1990819))) (node (node (lf 24740957888517) (lf 774708756306296856) (lf 24740957888517) (lf 24740957888517)) (node (lf 1044928033423917192) (lf 774704903452196892) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57730333745223) (lf 13422461000) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110232232) (lf 8560262135479863541828) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1543675923) (lf 963869282075574307) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 7084360459103108497438) (lf 12282388627) (lf 12282388627)) (node (lf 6510190665) (lf 8560181037701221892104) (lf 6510190665) (lf 6510190665)) (lf 16443654372)) (node (node (lf 7896026205551422750854) (lf 7526983229984559317008) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772813353) (lf 112161460944936) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973401625) (lf 108861718052886) (lf 5973401625) (lf 5973401625)) (lf 3457297))) (node (node (node (lf 1122313) (lf 3408215) (lf 1122313) (lf 1122313)) (node (lf 6641602578041397330052) (lf 7084360455804573614104) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223028284) (lf 963869282075836468) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443613413) (lf 7969876236634862157862) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 918823944650850332) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 98966515908636) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 16107044948) (lf 119310502125705) (lf 119310502125705)) (lf 132507057873101)) (node (node (lf 46732801187861) (lf 13422362691) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573477) (lf 7896071241543333707806) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 127552744914956) (lf 16309215443) (lf 16309215443)) (lf 7986913385)) (node (node (lf 84122774184073) (lf 7379472327789397770256) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825541145) (lf 98967589650476) (lf 3825541145) (lf 3825541145)) (node (lf 123159866687640) (lf 118758396592166) (lf 123159866687640) (lf 123159866687640)) (lf 3522845)))) (node (node (node (node (lf 1204363) (lf 3506477) (lf 1204363) (lf 1204363)) (node (lf 1279072875734867980) (lf 100065222246416) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 516139) (lf 131952938975276) (lf 516139) (lf 516139)) (node (lf 6241755165) (lf 130854232637496) (lf 6241755165) (lf 6241755165))) (node (node (lf 110510650499205) (lf 3211625) (lf 110510650499205) (lf 110510650499205)) (node (lf 8486322024707295297670) (lf 112160387203096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713432342661) (lf 8265105215404137693238) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 135254426697816) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365063) (lf 900812295390167080) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049810471) (lf 10469670940) (lf 61026049810471) (lf 61026049810471)) (node (lf 7315497035) (lf 127552476479496) (lf 7315497035) (lf 7315497035)) (lf 16175194287)) (node (node (lf 47832447000599) (lf 16107724912) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508503) (lf 7527046293573482151976) (lf 65424767508503) (lf 65424767508503)) (node (lf 103366625961301253300994070) (lf 118757188632596) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1974497))) (node (node (node (lf 4630814725) (lf 3375425) (lf 4630814725) (lf 4630814725)) (node (lf 10671538318) (lf 9664364560) (lf 10671538318) (lf 10671538318)) (node (lf 4094009373) (lf 1008901980485746734) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 134154915053656) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 3506553) (lf 9597722763) (lf 9597722763)) (node (lf 101716168335525) (lf 8264852999531353325596) (lf 101716168335525) (lf 101716168335525)) (node (lf 118210990497927) (lf 12885590080) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807456308923179341512744) (lf 8707908139066776682552) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140973581) (lf 864786796906020910) (lf 1140973581) (lf 1140973581)) (node (lf 1071961176664260750) (lf 7527046288075924013086) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062962225558880396) (lf 129751499767816) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16175177961)) (node (node (lf 100615985488019) (lf 7084252365015470014480) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 7896071247040891846696) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108004270019068054) (lf 9003074038853966594068) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3547567))) (node (node (node (lf 2617434119) (lf 3457357) (lf 2617434119) (lf 2617434119)) (node (lf 88255274414894044227608610) (lf 7379454317788934766616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575583) (lf 7896071253637961613364) (lf 12953575583) (lf 12953575583)) (node (lf 7047258181) (lf 9002983975657512042532) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720907) (lf 89620398899224) (lf 86321394720907) (lf 86321394720907)) (node (lf 1400875) (lf 7084333436405832597532) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 123158724870216) (lf 7047028805) (lf 7047028805)) (node (lf 15906726091) (lf 9003074065242245660740) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013723795) (lf 13087703092) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 7896017198347805163550) (lf 1482805) (lf 1482805)) (node (lf 6510190609) (lf 8560262102494514708488) (lf 6510190609) (lf 6510190609)) (lf 16443539636)) (node (node (lf 48929945346069) (lf 8855148803294062952464) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558553) (lf 8265105207707556298792) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385289) (lf 9002839852772854530070) (lf 5973385289) (lf 5973385289)) (lf 3277079))) (node (node (node (lf 40133852274697) (lf 3359067) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 98966247473176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559225) (lf 8265105214304626065460) (lf 12953559225) (lf 12953559225)) (node (lf 16443547813) (lf 118759604551736) (lf 16443547813) (lf 16443547813))) (node (node (lf 6346382602072256233604) (lf 10469531676) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068532865973856059404) (lf 864776895999770652) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595131529) (lf 76974940848136) (lf 128106595131529) (lf 128106595131529)) (lf 132507057823917)) (node (node (lf 86321931657363) (lf 13690830915) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859493557) (lf 900806792530427934) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327403610181) (lf 8707691942095406694412) (lf 64327403610181) (lf 64327403610181)) (lf 7986815033)) (node (node (lf 119307280507017) (lf 94567664025616) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288719529) (lf 8855301941074556616748) (lf 106115288719529) (lf 106115288719529)) (node (lf 778333) (lf 134151559610406) (lf 778333) (lf 778333)) (lf 3473695))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 90119) (lf 90119)) (node (lf 119309428007049) (lf 6715425569931664982032) (lf 119309428007049) (lf 119309428007049)) (node (lf 101716973658265) (lf 918828887621337132) (lf 101716973658265) (lf 101716973658265)) (node (lf 1558297154291384394) (lf 1769560) (lf 1558297154291384394) (lf 1558297154291384394))) (node (node (lf 79791760605869319544422404) (lf 3375457) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 100617059377319) (lf 100065759117336) (lf 100617059377319) (lf 100617059377319)) (node (lf 680003) (lf 7527136373262611120182) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 118760409858116) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046286980976582788) (lf 864780749256523806) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130304812884133) (lf 7527172387765978988572) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044953874296258696) (lf 82472499068936) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1080994218401956012)) (node (node (lf 99516071190661) (lf 688195) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859460773) (lf 112160789856286) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762089264516544363790356) (lf 101164599672846) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7047159865))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 120956816359564) (lf 8855301925681393827856) (lf 120956816359564) (lf 120956816359564)) (node (lf 1548459) (lf 7527091332868290822190) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 127556503011396) (lf 6510338135) (lf 6510338135))) (node (node (lf 110511187435657) (lf 3211631) (lf 110511187435657) (lf 110511187435657)) (node (lf 31338833174537) (lf 8265105198911463276568) (lf 31338833174537) (lf 31338833174537)) (node (lf 1026930679425286276) (lf 7527172407557188288576) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 134156257230956) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745239183) (lf 11274838056) (lf 11745239183) (lf 11745239183)) (node (lf 11142328850567594852366) (lf 6641584558137745408030) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 7305649318299359805448) (lf 59928551661581) (lf 59928551661581)) (lf 16040911023)) (node (node (lf 84023517438318590189256710) (lf 7526956208386795044880) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855638) (lf 7084360464600666636328) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 101165002326036) (lf 135804250415315) (lf 135804250415315)) (lf 3162371))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (node (lf 352291) (lf 7379400274593406222360) (lf 352291) (lf 352291)) (node (lf 12685058205) (lf 131953073193006) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 135255768875116) (lf 1990887) (lf 1990887))) (node (node (lf 909820592747806859) (lf 3383707) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 128104447402121) (lf 7527028272577902870556) (lf 128104447402121) (lf 128104447402121)) (node (lf 4899528773) (lf 131954281152576) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388457) (lf 9003074058645175894072) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 79724123619464) (lf 11678277678) (lf 79724123619464) (lf 79724123619464)) (node (lf 3557187603) (lf 7084333437505344225310) (lf 3557187603) (lf 3557187603)) (node (lf 16040681615) (lf 9002839845076273135624) (lf 16040681615) (lf 16040681615)) (lf 16443662515)) (node (node (lf 118209782210711) (lf 85771570872336) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 900812290088566824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 127553416003606) (lf 48934106603593) (lf 48934106603593)) (lf 3293449))) (node (node (node (lf 13355786375) (lf 3375445) (lf 13355786375) (lf 13355786375)) (node (lf 95119098552453) (lf 6641602569237720039448) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 900818887158333492) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 107763280150566) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835723) (lf 734173611149213724) (lf 112711552835723) (lf 112711552835723)) (node (lf 11745468587) (lf 7084360458003596869660) (lf 11745468587) (lf 11745468587)) (node (lf 5973286921) (lf 117661435084876) (lf 5973286921) (lf 5973286921)) (node (lf 62129722712109) (lf 9003056061838852423768) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 29139004465171) (lf 13087719478) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337380) (lf 7379517371482252951582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7584096273) (lf 78074720927756) (lf 7584096273) (lf 7584096273)) (lf 16577880279)) (node (node (lf 48929945329673) (lf 7084306408210998558736) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953542169) (lf 131952670539816) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288921) (lf 1343524) (lf 6510288921) (lf 6510288921)) (lf 3490073)))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 7969822186296669536392) (lf 8855247882485865283600) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 833265998702641304) (lf 1008900880974118956) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14765670602) (lf 1998964) (lf 14765670602) (lf 14765670602))) (node (node (lf 92918464454791) (lf 3514795) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005875314855) (lf 7527172385566955733016) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728707) (lf 7896107283534492270646) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 118760544075846) (lf 7449927719) (lf 7449927719))) (node (node (lf 25840603766799) (lf 963859941058854942) (lf 25840603766799) (lf 25840603766799)) (node (lf 1062952877763674276) (lf 918820091528314908) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772262603) (lf 90169080578056) (lf 15772262603) (lf 15772262603)) (lf 1648379043718709350)) (node (node (lf 810733705035423890) (lf 14362894422) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9002857885867424759956) (lf 10603888670) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 134149948997646) (lf 1761367) (lf 1761367)) (lf 1693418338057388088))) (node (node (node (lf 2483101701) (lf 3408183) (lf 2483101701) (lf 2483101701)) (node (lf 1302559) (lf 8855337954478412857360) (lf 1302559) (lf 1302559)) (node (lf 104466222563498) (lf 105564793733166) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510321753) (lf 127556637229126) (lf 6510321753) (lf 6510321753))) (node (node (lf 7379382255801213173892) (lf 3457393) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999397) (lf 131951596797976) (lf 57728185999397) (lf 57728185999397)) (node (lf 12027664485213765386246) (lf 109964048269376) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274537) (lf 7969876246530466807864) (lf 7047274537) (lf 7047274537))) (node (node (lf 96217938911367) (lf 864785697394393132) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384971431) (lf 7527028273677414498334) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871693) (lf 8707610875103090622472) (lf 130305886871693) (lf 130305886871693)) (lf 7584211053)) (node (node (lf 118207768879251) (lf 83572547584016) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957911) (lf 98967321215016) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 127553281785876) (lf 135804250415255) (lf 135804250415255)) (lf 3227907))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 1400995) (lf 85772107743256) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 819754093865517108) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 101166076067876) (lf 1925315) (lf 1925315))) (node (node (lf 24740957921293) (lf 9664225296) (lf 24740957921293) (lf 24740957921293)) (node (lf 128105521160329) (lf 92369446043676) (lf 128105521160329) (lf 128105521160329)) (node (lf 5973286983) (lf 112163608428616) (lf 5973286983) (lf 5973286983)) (node (lf 1080992019110461608) (lf 8707755023276515573828) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731948680) (lf 900818886352863267) (lf 9731948680) (lf 9731948680)) (node (lf 12282405043) (lf 8855220868584682405918) (lf 12282405043) (lf 12282405043)) (node (lf 15973564558) (lf 8707745983091911983112) (lf 15973564558) (lf 15973564558)) (lf 1108019665060905138)) (node (node (lf 7896026205551489900690) (lf 6641539514444890226704) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 109962437656616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 135249997512726) (lf 6510288983) (lf 6510288983)) (lf 3244301))) (node (node (node (lf 11208417415) (lf 3490133) (lf 11208417415) (lf 11208417415)) (node (lf 99517413499013) (lf 8264925054926368129048) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 7896125296833490157620) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 134151559610406) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293082253) (lf 810737553593761820) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772016811) (lf 7896017197248293535772) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 1080981565829988436) (lf 128106595147973) (lf 128106595147973)) (node (lf 59930162339885) (lf 9076897090125446414440) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 46732801155093) (lf 13087801408) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740181) (lf 100066161770526) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 101164465455116) (lf 1728595) (lf 1728595)) (lf 16577781943)) (node (node (lf 10330573028832560988180) (lf 6641602564839673528336) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639449) (lf 810742496564248620) (lf 3825639449) (lf 3825639449)) (node (lf 119311441666201) (lf 134151425392676) (lf 119311441666201) (lf 119311441666201)) (lf 3440925)))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 1204359) (lf 1204359)) (node (lf 1279055281468375052) (lf 819734302656217104) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 499763) (lf 8855401020266358947884) (lf 499763) (lf 499763)) (node (lf 6510321693) (lf 118759604551736) (lf 6510321693) (lf 6510321693))) (node (node (lf 110512261111943) (lf 3228003) (lf 110512261111943) (lf 110512261111943)) (node (lf 8486322024707362447522) (lf 8855337958876459368472) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115941660810297348) (lf 112162400469046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 127557845188696) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 13087522846) (lf 87420906365067) (lf 87420906365067)) (node (lf 1062952877763625100) (lf 963856087936303132) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772246155) (lf 107761266884616) (lf 15772246155) (lf 15772246155)) (lf 16175194343)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 123155906297886) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 101165002326036) (lf 65426915254295) (lf 65426915254295)) (lf 1958079))) (node (node (node (lf 4630618117) (lf 3359035) (lf 4630618117) (lf 4630618117)) (node (lf 1288081174635470862) (lf 112159850332176) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4362575901) (lf 109962840309806) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 127557845188696) (lf 843877) (lf 843877))) (node (node (lf 7379454317793767399556) (lf 3408249) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10920940896786378440740) (lf 7526983236581629083676) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14430052551) (lf 963875879145603136) (lf 14430052551) (lf 14430052551)) (node (lf 7584161833) (lf 8560262128882793775160) (lf 7584161833) (lf 7584161833))) (node (node (lf 6420178585566483398790) (lf 11543273516) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 855780147877691534) (lf 6420241643651337650206) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306960629901) (lf 108860778528776) (lf 130306960629901) (lf 130306960629901)) (lf 132507192107241)) (node (node (lf 100615582834823) (lf 6420169578360718196752) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669463) (lf 100066832859176) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 9002893894868871446548) (lf 135804116066455) (lf 135804116066455)) (lf 3449251))) (node (node (node (lf 2617319431) (lf 3211591) (lf 2617319431) (lf 2617319431)) (node (lf 24741763391493) (lf 6641584554839210524696) (lf 24741763391493) (lf 24741763391493)) (node (lf 4228243487) (lf 7379562419573154644020) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 134151425392676) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217805837) (lf 810737553325326360) (lf 42334217805837) (lf 42334217805837)) (node (lf 8560118005452542083208) (lf 8264916049926136627228) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964745) (lf 8265105225299742343240) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992018976014504) (lf 9002983993249698086980) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10134659219) (lf 12080021539) (lf 10134659219) (lf 10134659219)) (node (lf 16308953267) (lf 7379508364282998194206) (lf 16308953267) (lf 16308953267)) (node (lf 7583932489) (lf 8707754990291166740488) (lf 7583932489) (lf 7583932489)) (lf 134706416615604)) (node (node (lf 1253401) (lf 711647911599128592) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 1008898681950863400) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287332425) (lf 118757322850326) (lf 53332287332425) (lf 53332287332425)) (lf 3195157))) (node (node (node (lf 13745036271623) (lf 3424599) (lf 13745036271623) (lf 13745036271623)) (node (lf 8412526040113757855906) (lf 7379508360984463310872) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223028280) (lf 1008905279020630068) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676933) (lf 8707908129171172032550) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093893) (lf 89620667334684) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926403915789) (lf 8264961085922410414108) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 123159664394326) (lf 128106595147913) (lf 128106595147913)) (lf 132507057873069)) (node (node (lf 83418980840616371656237074) (lf 13423370312) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 134702322573461) (lf 8265006123018195828766) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 129751768203276) (lf 14430134419) (lf 14430134419)) (lf 7986913369)) (node (node (lf 101715094462613) (lf 7527046280379342618640) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 100067101294636) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311374549144) (lf 127554489745446) (lf 119311374549144) (lf 119311374549144)) (lf 3359007)))) (node (node (node (node (lf 1335435) (lf 3359023) (lf 1335435) (lf 1335435)) (node (lf 10478164998020038557708) (lf 7527136352371890192400) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 417835) (lf 7084360467899201519662) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 134152767569976) (lf 15101305037) (lf 15101305037))) (node (node (lf 92919001325701) (lf 3309929) (lf 92919001325701) (lf 92919001325701)) (node (lf 1384489) (lf 963853888913047576) (lf 1384489) (lf 1384489)) (node (lf 125907571875973) (lf 8855401025763917086774) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577847527) (lf 129757942218856) (lf 16577847527) (lf 16577847527))) (node (node (lf 96216999387271) (lf 918826693899681832) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049777679) (lf 8855401011470265925660) (lf 61026049777679) (lf 61026049777679)) (node (lf 5167996941) (lf 129751499767816) (lf 5167996941) (lf 5167996941)) (lf 16175194287)) (node (node (lf 30238650327059) (lf 5756068777307456864272) (lf 30238650327059) (lf 30238650327059)) (node (lf 30239992635415) (lf 94569274638376) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 127553281785876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1974465))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 12751986838) (lf 117657408552976) (lf 12751986838) (lf 12751986838)) (node (lf 12953559221) (lf 1080959575597416494) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 135254426697816) (lf 1990885) (lf 1990885))) (node (node (lf 11476770955) (lf 3539321) (lf 11476770955) (lf 11476770955)) (node (lf 92919941079177) (lf 8855148809891132719132) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503909063) (lf 8265105220901695832128) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404873) (lf 8781695115361749106744) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1140973577) (lf 900815593925050414) (lf 1140973577) (lf 1140973577)) (node (lf 1071961176664227982) (lf 774706002963824670) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062970472097464460) (lf 130851011411976) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 132507124990184)) (node (node (lf 118208171532435) (lf 7379400270195359711248) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642742935) (lf 8265006128515753967656) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004270018969750) (lf 1228822) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3383707))) (node (node (node (lf 4765048839) (lf 3178833) (lf 4765048839) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 7895963151853741735960) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581247) (lf 8265006135112823734324) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 8707908128071660404772) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743115) (lf 83568521404440) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154485291) (lf 8264925057125391384604) (lf 3154485291) (lf 3154485291)) (node (lf 4899512329) (lf 131954818023496) (lf 4899512329) (lf 4899512329)) (node (lf 15906726059) (lf 8560262136579375169606) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161207443) (lf 864791194952532022) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 8264952079822667284510) (lf 31339638464533) (lf 31339638464533)) (node (lf 7583932433) (lf 8707836055084459556872) (lf 7583932433) (lf 7583932433)) (lf 2023543)) (node (node (lf 31337759301641) (lf 86871082516496) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543159) (lf 8855401018067335692328) (lf 4362543159) (lf 4362543159)) (node (lf 48933972287513) (lf 9002893895968383074326) (lf 48933972287513) (lf 48933972287513)) (lf 3375385))) (node (node (node (lf 40134926016521) (lf 3391835) (lf 40134926016521) (lf 40134926016521)) (node (lf 1368103) (lf 7084369463003828371480) (lf 1368103) (lf 1368103)) (node (lf 106115624304824) (lf 117659824472116) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 127555697705016) (lf 15369543845) (lf 15369543845))) (node (node (lf 7526974222789667537028) (lf 13087506460) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 7896071240443822080028) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906121) (lf 7969624018563054534664) (lf 128107668906121) (lf 128107668906121)) (lf 132507057627309)) (node (node (lf 99516071190675) (lf 13691805772) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 7896107270340352737310) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 8560262104693537964044) (lf 48933972254741) (lf 48933972254741)) (lf 7986683961)) (node (node (lf 119309428007063) (lf 6715398548333900709904) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719513) (lf 105564659515436) (lf 106115288719513) (lf 106115288719513)) (node (lf 761939) (lf 135251071254566) (lf 761939) (lf 761939)) (lf 3490079))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828746454143238280) (lf 7084360451406527102992) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288604825) (lf 8855355984270085161004) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810643) (lf 1900648) (lf 1810643) (lf 1810643))) (node (node (lf 79791760605869320014209030) (lf 3408225) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 96218610196615) (lf 864774696976515096) (lf 96218610196615) (lf 96218610196615)) (node (lf 1614019) (lf 8265006136212335362102) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 127556503011396) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 900809546275553310) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 900805693018800156) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296242312) (lf 82472499068936) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1067481769849749676)) (node (node (lf 99516339626117) (lf 1597524) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322458773) (lf 963857187447930910) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 129751902421006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1693418338862825560))) (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 120958896808084) (lf 105562780467216) (lf 120958896808084) (lf 120958896808084)) (node (lf 1564851) (lf 8264961095818015064110) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 129755526299716) (lf 6510338079) (lf 6510338079))) (node (node (lf 110512261177481) (lf 3244399) (lf 110512261177481) (lf 110512261177481)) (node (lf 57728185999399) (lf 117657945423896) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026932878448541828) (lf 900825484228100160) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 134156391448686) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911371) (lf 783720904101576748) (lf 96217938911371) (lf 96217938911371)) (node (lf 11142328850567594819598) (lf 6715371534432717832222) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939107644646129676) (lf 8707601867903835865096) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16040911023)) (node (node (lf 84023517546404981246148614) (lf 684626313834856464) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104703966975552176150) (lf 810740297540993064) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748119) (lf 107762072190996) (lf 119311441748119) (lf 119311441748119)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 417827) (lf 702645110390882328) (lf 417827) (lf 417827)) (node (lf 12684992669) (lf 7084369478396991160372) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 91270471270436) (lf 1892547) (lf 1892547))) (node (node (lf 1155085) (lf 79170474631184) (lf 1155085) (lf 1155085)) (node (lf 101716168319113) (lf 756690504942682140) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964805) (lf 918844280784126024) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108474212521) (lf 9076897063737167347768) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 79724123619464) (lf 11677491246) (lf 79724123619464) (lf 79724123619464)) (node (lf 7717953587) (lf 7527055295275178770462) (lf 7717953587) (lf 7717953587)) (node (lf 16040648847) (lf 7305793433487435923464) (lf 16040648847) (lf 16040648847)) (lf 16577880275)) (node (node (lf 118209782145159) (lf 6198817656675055681552) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 7896107275837910876200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401685) (lf 129752439291926) (lf 5973401685) (lf 5973401685)) (lf 3326217))) (node (node (node (lf 10134610055) (lf 3391829) (lf 10134610055) (lf 10134610055)) (node (lf 125905692598437) (lf 7895981166252251250712) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564847) (lf 8265042163909842763828) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 118758396592166) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321394720901) (lf 756694358065217564) (lf 86321394720901) (lf 86321394720901)) (node (lf 11611234443) (lf 7379508363183486566428) (lf 11611234443) (lf 11611234443)) (node (lf 7047028745) (lf 123158993305676) (lf 7047028745) (lf 7047028745)) (node (lf 59930564993069) (lf 9076843038133824847960) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 46731190509587) (lf 918839888039215168) (lf 46731190509587) (lf 46731190509587)) (node (lf 93091568025198314593337364) (lf 7527091324072197799966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1513271053890715720) (lf 81373255860236) (lf 1513271053890715720) (lf 1513271053890715720)) (lf 16577880247)) (node (node (lf 48932092846101) (lf 7379454313390888255504) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543157) (lf 7084360466799689891884) (lf 4362543157) (lf 4362543157)) (node (lf 5973286937) (lf 101166076067876) (lf 5973286937) (lf 5973286937)) (lf 3522841)))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1335429) (lf 1335429)) (node (lf 972878684850667656) (lf 98965710602256) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864792845495894168) (lf 1080958476085788716) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810525) (lf 2015350) (lf 1810525) (lf 1810525))) (node (node (lf 110510650499207) (lf 3539297) (lf 110510650499207) (lf 110510650499207)) (node (lf 100617059360903) (lf 900803493995544600) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 8265042165009354391606) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 127556637229126) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603750411) (lf 10603487262) (lf 25840603750411) (lf 25840603750411)) (node (lf 1062944631225090188) (lf 7896125283639350624284) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 91268592222216) (lf 13758980235) (lf 13758980235)) (lf 16175194347)) (node (node (lf 810731505810817156) (lf 15033172003) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 8265105202209998159902) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106587159) (lf 82473304375316) (lf 48934106587159) (lf 48934106587159)) (lf 1693417238545760312))) (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 1288063580368977934) (lf 109960827043856) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1548349) (lf 7527172397661583638574) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348696) (lf 129755660517446) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 7379454313395251101828) (lf 3482023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112224777) (lf 6641539521041959993372) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736542807803314182) (lf 918839882737614912) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584161893) (lf 8707746009480191049784) (lf 7584161893) (lf 7584161893))) (node (node (lf 10671480967) (lf 918828892922937388) (lf 10671480967) (lf 10671480967)) (node (lf 131403384971407) (lf 8264898036627138740254) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629957) (lf 9002758780282980319240) (lf 130306960629957) (lf 130306960629957)) (lf 7584211049)) (node (node (lf 87421443301511) (lf 5829873768000938803216) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091751) (lf 7084369471799921393704) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164807) (lf 129752305074196) (lf 135804116164807) (lf 135804116164807)) (lf 3260675))) (node (node (node (lf 13221798021) (lf 3260741) (lf 13221798021) (lf 13221798021)) (node (lf 1466531) (lf 711652309645639704) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 8264961099116549947444) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 118758262374436) (lf 1925283) (lf 1925283))) (node (node (lf 42333143965709) (lf 13087408144) (lf 42333143965709) (lf 42333143965709)) (node (lf 828755251310133384) (lf 6641602571436743295004) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7047028807) (lf 1008916274136907848) (lf 7047028807) (lf 7047028807)) (node (lf 8855486620552901755048) (lf 9002902928456405270596) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731932296) (lf 918833290969448500) (lf 9731932296) (lf 9731932296)) (node (lf 12148170899) (lf 95668115193886) (lf 12148170899) (lf 12148170899)) (node (lf 15973531790) (lf 9002893888271801679880) (lf 15973531790) (lf 15973531790)) (lf 2007157)) (node (node (lf 7896026202252887867526) (lf 6715326490739862650896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 8265060171711282511912) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 91269531746326) (lf 53332287348761) (lf 53332287348761)) (lf 3244303))) (node (node (node (lf 13355901063) (lf 3539285) (lf 13355901063) (lf 13355901063)) (node (lf 125906229502117) (lf 95667712540696) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 8855355988668131672116) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 135251071254566) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479126669) (lf 864780749122306076) (lf 112710479126669) (lf 112710479126669)) (node (lf 15771984011) (lf 8264952078723155656732) (lf 15771984011) (lf 15771984011)) (node (lf 110514274869385) (lf 14362001492) (lf 110514274869385) (lf 110514274869385)) (lf 13429734148749317144652)) (node (node (lf 29139004465157) (lf 109962102210632) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025331) (lf 7527136360068471586846) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839167571) (lf 107761535320076) (lf 5839167571) (lf 5839167571)) (lf 16577650871)) (node (node (lf 10330573028832560988168) (lf 6715389541134645952528) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543145) (lf 7896017206044386557996) (lf 4362543145) (lf 4362543145)) (node (lf 123709622395033) (lf 1359910) (lf 123709622395033) (lf 123709622395033)) (lf 3473693)))) (node (node (node (node (lf 1335431) (lf 3440941) (lf 1335431) (lf 1335431)) (node (lf 1279072873654419468) (lf 8264961079325340647440) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 499755) (lf 117659287601196) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 127555697705016) (lf 6241820749) (lf 6241820749))) (node (node (lf 84122371432581) (lf 3309923) (lf 84122371432581) (lf 84122371432581)) (node (lf 8486285992611741450374) (lf 109961363914776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115943859833552900) (lf 1080963973643927606) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 130856380121176) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387275) (lf 774711505823563816) (lf 96216999387275) (lf 96216999387275)) (node (lf 1433647) (lf 1008892084881096732) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 108860778528776) (lf 1679437) (lf 1679437)) (lf 132507192058031)) (node (node (lf 30238650343447) (lf 16107462768) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772698647) (lf 131951999451166) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 107762072190996) (lf 65426780905495) (lf 65426780905495)) (lf 16577847487))) (node (node (node (lf 2483200005) (lf 3391803) (lf 2483200005) (lf 2483200005)) (node (lf 10551960982613777367054) (lf 963849490866536464) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4094074925) (lf 918829987132964910) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 129756868477016) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 3424633) (lf 1006739467) (lf 1006739467)) (node (lf 10920940896786378440712) (lf 711654508668895260) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15503794375) (lf 1008911876090396736) (lf 15503794375) (lf 15503794375)) (node (lf 62129453998121) (lf 9002983986652628320312) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1187857) (lf 810743601377476654) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260774) (lf 6641602572536254922782) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1062970472097464516) (lf 118756383326216) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16175194349)) (node (node (lf 118207768879239) (lf 6641530507245635469328) (lf 118207768879239) (lf 118207768879239)) (node (lf 100617327796375) (lf 7527136365566029725736) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108004270019068102) (lf 9002983966861419020308) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3482023))) (node (node (node (lf 4764803079) (lf 3293511) (lf 4764803079) (lf 4764803079)) (node (lf 55528088969221) (lf 6715371531134182948888) (lf 55528088969221) (lf 55528088969221)) (node (lf 12953575607) (lf 7527136372163099492404) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 8707691955289546227748) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 819744752580083736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1044936279962468488) (lf 8855211860285916020764) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259986953) (lf 117661166649416) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 9076770969544670511172) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013707411) (lf 12080930868) (lf 12013707411) (lf 12013707411)) (node (lf 16308920467) (lf 7527082316872943042590) (lf 16308920467) (lf 16308920467)) (node (lf 5167980561) (lf 9002902895471056437256) (lf 5167980561) (lf 5167980561)) (lf 16443654324)) (node (node (lf 13745439023113) (lf 7895918111459421437968) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655861) (lf 1080956277062533160) (lf 3825655861) (lf 3825655861)) (node (lf 6510288981) (lf 130851950936086) (lf 6510288981) (lf 6510288981)) (lf 3277077))) (node (node (node (lf 22541129293829) (lf 3490135) (lf 22541129293829) (lf 22541129293829)) (node (lf 8412490009117514285188) (lf 7896017195049270280216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223011896) (lf 1080962874132299828) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906676901) (lf 9003056034351061729318) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 963859940924637212) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068316684945203691532) (lf 100066027552796) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668906181) (lf 131955757547606) (lf 128107668906181) (lf 128107668906181)) (lf 130307900154029)) (node (node (lf 83418980840614172431630340) (lf 112155823800387) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 8855301933377975222302) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309182611) (lf 134149814779916) (lf 16309182611) (lf 16309182611)) (lf 7986913337)) (node (node (lf 119307280507029) (lf 774698306382430224) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107974313) (lf 7527136367765052981292) (lf 101717107974313) (lf 101717107974313)) (node (lf 1008925627905540248) (lf 129753513033766) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3408159)))) (node (node (node (node (lf 1597579) (lf 3408175) (lf 1597579) (lf 1597579)) (node (lf 103914386137229) (lf 864770298930003984) (lf 103914386137229) (lf 103914386137229)) (node (lf 1414164371881738282) (lf 98967723868206) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101304989) (lf 135252279214136) (lf 15101304989) (lf 15101304989))) (node (node (lf 110511187370117) (lf 3342697) (lf 110511187370117) (lf 110511187370117)) (node (lf 31338833174565) (lf 1008889885857841176) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026932878649893058) (lf 117659958689846) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040911047) (lf 130857453863016) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956871) (lf 92369916166184) (lf 9731956871) (lf 9731956871)) (node (lf 11142112669538808283150) (lf 117658213859356) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7315497029) (lf 130851011411976) (lf 7315497029) (lf 7315497029)) (lf 1958123)) (node (node (lf 47830836371475) (lf 6420151563962208682000) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633159703) (lf 8264925063722461151272) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511405016791359471638) (lf 129752305074196) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1843393))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (node (lf 12751986830) (lf 123154966773776) (lf 12751986830) (lf 12751986830)) (node (lf 12953559213) (lf 11677630510) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 134155988795496) (lf 1876163) (lf 1876163))) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 128104447402149) (lf 86871887822876) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430036103) (lf 8855401031261475225664) (lf 14430036103) (lf 14430036103)) (node (lf 132506789404841) (lf 9003056044246666379320) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1140957193) (lf 918829992434565166) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959233624260750) (lf 8264916051025648255006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472097415308) (lf 134149546344456) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1990771)) (node (node (lf 118209782145171) (lf 7526974222785304559632) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 8855301938875533361192) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108003719927611542) (lf 101165136543766) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178761))) (node (node (node (lf 9597689991) (lf 3211601) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414891845003001860) (lf 8264898033328603856920) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 8855301945472603127860) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 9003056033251550101540) (lf 7852630117) (lf 7852630117))) (node (node (lf 112709673787531) (lf 10939990040) (lf 112709673787531) (lf 112709673787531)) (node (lf 3020251147) (lf 8855220867485170778140) (lf 3020251147) (lf 3020251147)) (node (lf 48933166948361) (lf 1008918473160163404) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943787) (lf 9002983994349209714758) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161436819) (lf 878307492667850806) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864357) (lf 8855247890182446678046) (lf 64325255864357) (lf 64325255864357)) (node (lf 7584096329) (lf 9002983960264349253640) (lf 7584096329) (lf 7584096329)) (lf 7986896951)) (node (node (lf 48929945346057) (lf 6346436645261274316816) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825655849) (lf 117659019165736) (lf 3825655849) (lf 3825655849)) (node (lf 5973385241) (lf 8707908120375079010326) (lf 5973385241) (lf 5973385241)) (lf 3408153))) (node (node (node (lf 40134926082057) (lf 3440987) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239724216359) (lf 7527091320773662916632) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 123157382692916) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 129754720993336) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7527046280383705464964) (lf 774708756708950046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 8265006121918684200988) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296258756) (lf 81372987424776) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 130307497500845)) (node (node (lf 99516339626131) (lf 117653516222531) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025317) (lf 8265042151815214858270) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610133) (lf 82472901722126) (lf 64327403610133) (lf 64327403610133)) (lf 7852597337)) (node (node (lf 101715094446217) (lf 7527055287578597376016) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107875993) (lf 7527172396562072010796) (lf 101717107875993) (lf 101717107875993)) (node (lf 761931) (lf 1507384) (lf 761931) (lf 761931)) (lf 3522847))))))
set_option maxRecDepth 524288 in
private def p35740 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19b4368503188ba3d22817c1cf039a003409180ac8f9f22c43e7502d8b561302815c00d00120722454c00903951f6e45487da87270b3427e80b2871f0e4c211838ea05312d42db4f6580e23d92813cc61204b10c42198bf283a300f4055801301fd07360e880150399379e8128de71bd60aac70b4de7855e0ac46f350259a36344c1568d0ca04709240238272a043113c3138fb0a03f0fcc1f78a728eb7142c2a547578eb618f43ab47098036038c78c47058e1218ec3824819915e206280ec7511975406e2a78549018604d280cc2dd0649405e33e827aa02b02ec07d50138e8219e43aa5011884208fa807c129004940360dd815b0722102a14dc46108ca0a6a805c45f078540260aa81ca913f20e444f425d848200cc17a825ca00f116c781823d200b05540c75003817604d2800c0bb01fd3cc6798860c9fff092c7fec6a505353fee30e86329ff311647bb4ff78c663fd630485489fe7121c30e84a6905f22e44174ff1890e19e42534fef861a0c5417380fc9ee711947b94fad817603f2751cfad1d453fb612682e700493f463478057095e3f440434fd380ae3f4a0c4cf03080e06227f5c45908f93fa608f814c9dd7005c32a4ec78d2612be24084ae893f121c24f4eb99d8e1e043bf8eb89d8f3b1c3c28eea9fcf121c02184a69fcb0d342164fe38eee1dd475a4fe1809a062a7efc24b0d4219527eec15d0b4e15e27edc05f1f693f66507875114753f5e12486549007200c7eac8c10f81218e44188629fa7120425780831fa3214c45f87be90d322e44344fcf890e13e47e2c04309493eee32a87470c19390631587a284c319cc39b87011f7609823a2c4f70d9514b634a86cc86df1d143a942618ce61cdc380852d0f2a1e441b7870305e63f14126842505ca0bfc28582609ae7113423748b7886a11c23dac78b0d071ed445b44ab8d6a09fc73442618a7218743d1875b0ea611f41fa835b07023c0c7a48645052a1b342f985f90b1a130c25a8260892711fc24942618956364c7008de51c1e35ac701803108fe196c120868304c112ae6b98e2d1bea37ac7128e410902090c34880330cd2098613084ab10023f3645f88529f97379470382a31bdd3f1e35a8e069f8b14b43ca86730e6e1c043818fc71f89001600280d69f93090412e4fc78ce60c14216874506e61d527e2c30b087e3e3c3d14fb980c202b2296c6730e6e1c0429685351f713ef62df85f486df1e5439b86730e061c047de852d0a6a0c0418486330c1a10b43d1874308fa0dbc3aa4fbd8f2a1e4433987370e023ef43228f8d0c3a1e8c3ad8f030d9a3f027e1c47f0cb6136c24940d981b21f344024fc19c0a381c7dfc7791c1d3ef633987529f7719cc294852f1f731d4c7dbc7430c193ed617280c1026904160aa818a8203040400581049e2311847884fb19f6218ba7d9c453032e08ca7d8c4731f5f222c4468842832716740c6c8750ff102d60c6800d032502ce05a800901651eae02684a08f53001c3d587a88fc322e43f04ea39d2a39f43be8ea29f5b3eb473d8e9b8ef63a6a7d6c7850ef23a0a7d5c4670f313ea6337849e9f4f092c1d882c305313e962d484c09f47030419581349f4319b43664f9f8d461d041da87709f3b0d341e24f9b809a063a7ccc01b03953e5e0aa81ce9f2b19d429784a68fab23043ea4f938cfa013c2514f919182200a405c7410ee11ece3d9880a9f1f18747c6c50b0a713e2e13280249ef3006c0e947f59ef21fd27c4c32b08593e1e14d86a10d4a1e627c2c6a505313e0e125829a9f03056c0e44f7f82aa07227bec61f1df53dee394813306753de646288849eef0b9419d4f75880e3d327b9c133047d3dc612586a705353dbe3ce8cc28f9b22c43e64f6d99ce1e6c6744f6b909e1f5e45487d6914322c44504f698e821d4a414c61d0a711eee3dd88289ecf23044254f658d4e0a62438c8c510e13d8e3f58886902b230c40a4877911a21da43ac7b510e93d8643b888d10613d7e310844104513bf63108efc9ebb209445c87ec9eb7212c460889a9eb31b643814f5785ca0cda7aac6970d953d4e17286ff04ce0c327a8c66d0eaa191436546d58daa1dfc3c08e148dab385c3c18e348da71b4c31c86d49e9f387471d87851c7d22b603c8d108f6f1edc4564f4d887e11f27a5c40708f93d262018f009e8f10ac19f4f4581ea08a27a1c24d049e10b27a0c2e506213cfe083833e9e7b1dd43b98e349e7708241b6820e9e73112c78a4f37907a1fae46187ea9e6b098c221830a9e6710cc6014f3182ba08f2797c83d1047230c4114f2d891612343064f2b8b8e15bc2c34f298ade1672793c0f704da0c4a792c34d1e413c8e21a8b0a9e430b94221842c9e3f15b43064f1d888a3c6e0c182268f7b1ef4438859c9e3308a41128445031d308e226844b18453c5e13f8dee9e2b0d0c1d24f1387fe083a788c1b104793c3e33c84a4912304346c148458f7621123d3c7a7112218da410c8af10412076462881c9e1b05540124f0b889e11cc784c2351e0f20ec782c8c50fe91ff644687fc9e071004780c43d08f93bfe221830c9dfb03e477dc44704513be622687f1886a11cc066884304361ee63dc87f08fa31fac46187d088ef192c321823d036606c43b8447588ee104c23a4ef78c2a10d410c4ef58c4e113c1194ef381520842778c3db089611d2777c5110a91) (ReplayFast.packedGroup 6 0x4fc7e9510f8a1a1b82886c34d078d442e27886d0a2131a9c14b510780c602c2882c7cb01ad440e0fd8fb8a06f13f402082cb206d44064348836a1ff19ec13c50fd88863d0287dc1ad02c143e603081f9016143de3388276a1eb21443d9825ea13f1a5484f50f380820c3a878c69b0ce243be044829704f23c9413b50ed8cfa09e2875c67d04ed43a602184a0a1cf01840fc80aaa1cb010413950e380ca13d405750e1808613ec05750df8306111486ec621044d14fe3d184790f3114ee29d86090a7d436e3538125052d436637e873ca1af0ccc3508f82a11305548449008a1ab0ccc4614f5b804a06ec09a4c8d9eb63232869c5770e920582868c3fd08f9217e180885d8dba02f22b5c0350a4215aa31ac62f0f5e221a2b5c56b10be21747b38fcd0c69433e0aa8f9aa19b0d341c450cb8d4a0a5a864c2ed0ca9431e305854ca18b058401250c38c861c02860c6df017b02f41784a5d8b9a297285fc45b047d42f634a866b0e6a1b3251bc5cd0bae28da84dd09b0ad542ee33586cca173118c21650b7907e11d285ac7eb1ded42ce33a84a6875b0eb40e750b18f22153a44cc4af0e5e2262540c1e10736165454050af9f9a3b1a856c7470ee13f0e30e8536991b00d47e144958cca12523d6c7ad16fa065c64647ad833606645b241138f5a044a855c66f094542a63378fcea14f1a5c36850a58882089a141c3970505428e05f80fca1430d3c0b0509f8e721b2a84ec35302c13ce679c8e4c8f9f188411247ad8f9e1eb284dc8611099426633a90729fc7010c0328fe2a12f019444650958cde412a849c461047140be28780c48c6b18d424946cf8cd61cd4367500d80c222e27adcf5b0cb52a462e685e51521196e32d86ba8d3f1a7c2604fe3898218e48254fc38a423f0a7c3c60b0a953dbe06d80249163055445890089e9f187c1124f458e721b4a79cce51054e391a462d0870c65230e3508296917f11a411f48b9839622c60e78461047d22be33586ca912f1a9c260488d8d3213023ecc1db0fb1222e0aa900c9107019c81742618db20982440c24b1f0d1b5636a8f4e89630174258487f8ee63f8a3a2c66f0e8921f63cd8f6e84b718847a242418482096a12cc24104b1097e120825e892f11fc24b484787a23ce2259c481096520ce42388328fff211c3ff47f3908e1fca3f3c8470fcd21ee446888a90db223443647e5911a1f923d8c8830f61215e441885690b722bc42d4811915e20423e9c8af0fa5209645c88248f5f230c3d7441f9186107a3e4c8c50f9102e646280b8905723144154861916221823d2c8bf0f4918de44b86368c0b2204302483790fe18123e4c87b0c091ebe43e8604883f20dc20f40b98f9202e2003c7af000d1eb63d680068f4b1e9400347b18f62001a81ec673207942463258702a02f187c3194393840a0e4a1e5c48907950a6e125829a9fbb092480b425d8cc60972246c48d1fb93b1e02e8ec68f57121c3d5508f88b23d327cac4871f293ea62438fa89f4701a47d142f1849a0bc214bc24b052d0a56125829484f7092413d4279849209e213ac24904e909de12482768527092c14944a1890e1282253c487094d130624484c086b3093c1ac4579891a15e2139c24904e5128e24384a29f0b01b47c2505b8d46416a42cc06d10b13dc60388f709f27121c7c9508d885610a41e2508b83520092844c11500493e7e1608f64862b16d47cf430f861e109418a50878c121532842c71d0e79420e0b1820aa1030c24216507f89e612242d483caa0fb1b64380507b8c12152a429c67510a53c9622f8f24a0f3018c160889ea0ef143c29e5075875610b2839c50b0a7941c636c8eee9f0b092c1e08f849133226435d506f8c1616fa836c24b07661a9414a506b8a161522384c6210e11227e125889ea0d3221c433c8c310cd419e79b846ca0cb0564306449588fe12527fec06d04960f047fe50638ce63da27b2c24b1ec9418609580249ecb0ec47b25043817e183244fc6a520851f1e3e3889f0d75417e3948faaa0bb1874453505783fe415a406c06f1019416e244806f0b6a1302453c50b0c19225631b88950e1a22c4453502d83fa40b282cc20120af00fc05844a5890e01242524835918a20d420f505588860e421b0c3610b0205da31ac635095d12b624084aca0a7080401f80ac901f1174781428380ba203c141505184963d92827c1f3016120e601f80aa901f20e4407504d8cda1ce4296504b890e1292824c66d208f1a5c36647d9807215f40a98495034e212445f87d8a08b182c2db4853890e0124429502d8b5a3e961da81cc86f30de41b6842c9183142c2a648938cde1b32406c699091213c481644b189020e7c2588283101a215a429c533094514ae298852b0c1902160428852877f122434b84f11f490ee61dc83bf08590a6646088930c6d02261258298810f1a64276866f0da1000604380010111410e1d982989f2f07d47cb503ba0761c02820c12502993f563f587f69f4f151c0a6484b9faa212a141c2430d260a0a42cc69b1f4d20e641c88591d8d1efe234823c810b22fc3df8084901b220c406503f8b4e183244ccfcd113140f6381903b8c961d4a7e2c48909de3f1281cc5f9096a17ca787c4871e1d12c6347859709611f1644187c4a06f07ec03080b087971a8c03284c087930f2421383caa06b00f40a19000a067)) (q (ReplayFast.packedGroup 6 0x10e42f2862f1ec648fa958c28520154abe219846ca55b186491252818c364a02955c465026608e2954c5490c1a4a9e35185af0981426684c8538a33f111c8cf52a5a54219541a88f20a2e70b94233871b1e420d3c8b952a381da477a950c2890e2e3d5a94fc8850c5d4a7623481230f32474c11d529b832e3bd294cc6250c2a18ba94bc3f108e9424e0e290928327064c11952958c5206641195293820e08d2948c123047d4a3e2e18f28a293117c8a4528d836211841e1528b8856108c131830ca2e70cdc19d80bb22e545a6221916907154a260348ffea4ff49fc2a65287809a46a2942c62104514a0e88f853aa503033c10d4ca78bae329a93fd00300d6152293ec047060e09ea93dc5290a5e18321d4c2bb113d0e9e1d48419074d0a6e14d823ca4f30134253527780c205540f981cea07719cc81d527586c6097a44cc05d113149ce03381d2a4e3019c09a50f58cd200ec24a4eeb815a02bc10282d0892b12541b190f480330064775503d8e0203dc38149a18e7640f24cec99d134205ac4db499d82e605b44ce526f8cea012429984a6a4d3011c93449df8cd6277a936c76f079949ae33a849ea4d319dc1838276a4ab07e492a90e6895f132c2574ac58d321b324d8cac513612e6e346872f09b60a8c6464ac5973603345625267886a185481051219e0e11c2884c07122111976273865d055e4482932c81910814446268911093d312242a449df8e761b324d8c9b113d203544ef5263880a0b3a930c69b0d99497e34d82c30d99227632186ca8d0b015c342465b913a196a7efc6d91fbd4976136830aa4b71a642a45259a136124a425c4931096020a92bc857115549561d8902aa4a7189c913525189121542927c44f08e1493627784ed05a5492e05382d2a493066411851358d4e01c489a524781aa086a922c6f30df21952921c471248320bc41f523f8c2a45b291ec1bd0386009291dc2eb067548e623081c5047948de23081b1047148d60d9823ca46711840e08238a4631854912522f8c2a4894916cf630c5d48ae07a822aa453182c2dd5227846a1fd63fa862ea0df41bc2a852258876033410d5223850a0ce2910c11f097e153a90fc28b07914876383873ca43744742a552198ade17242c3481787ce205a90bc183071d485621991c8a427028c0a752118c0614642c2520f897e154219ec72906730cf42148338a3bf11148ef520d824a482e38e833aa413028c16c5207851615e43a383c8a40b0a141e451e78ede479a624c3e707ba3122846c285211a0cda901c67104f545ee1f3917aa403187c78e51ff81de08928cec343233947f63528294a3f7435c0a651f98aea05828fbc4591e9547d625f875aa3e7181c2dd51f180d20a4a8f7c2dd0dd6035417d51ed84fe0c828f5d0510a9d47a682d88970789479e0dc83c6a3cb1eec3c751e3886e094c1f58368a3c3144c06251df8306088a8eec67704ed476e3a38578a3b3175c547513f8e9244fa8ebc06d0525475633b8274903709fc18f47b98eba1e3210ec81b0f7208728e9d05b0a9d47460778f5ea39f175c2c351c985ba0bea412c50b0a6d205e3a88433239220f4237841b08320bec1b38825102d472640a88232391473638e81250a99472e2b785c70b39472617d841d06cd1eee3dd88bca38f1d8c1d251b18a2646c23d8c28f201518de3d88636a38b1d9c3b691c38df61bd432a50d188ae43428e0c8b30f1946fe1fd847ca37b098c1a78388a30b111c076822302f6060404580a31fda46128d9c0e9236546ee17281250e52119c19d51b987c611ba75ac6b51d6946de1318388a36b1a6c36551b381ba00928d8c119018946be13182cea35b0d341c651ab8eae3ada8d4c6752095469e4158763108d46963dd886ea34703c40a751a18d6a1e328cfc61f1efa089c02280e102f600928cec4530c52068c3b18237074a466e41787f8a3330a547b887230a9d465e3508294a32b187c11351938e36119c19b80690675215614c8854a313111c8c451918e3a0cda8c7c2a11cd146363f9886ea317211445e51898c3e455a8c3c5d7160d4616076822306220c2c0c091838cee09e28c0c4070122083a8bfc183071945f6131838aa2f71d443c55179897a19528bbc27f074545d62f58632a2e701a401251718c7a453a8b7c3810ead456e232915aa2db05a410c516b872245a6215830ca2cf10a41864ed78922171476b516588b20cea8b1c61f214945860cd83a4a2bf10dc30b80d522bb05cc10e515b824208fa8acc69b0529455e0768228a2ab0c2c8a9c2e90e0145463398755229f192c380514d88ae0fd4780514b809609ca8a4c2850669451e3388274a28b187c114514383e640228a0c671008209da84bc4f5212d0886022819104421832786c0671e1944fe0ab8358a1af01a486b513d888e064289dc047029d12562c08494a1ab01a486a513980de12d40e75137808e09da401c80304bd44d633e804f21dd44ce03683b1011144c602484a0a25f13ac250512d8cfa013c253512b88ae3d22894c56f0c091f1e41e84708d0b1a1426b802d0cba1f1a893c2f108591b7e36f82f0a24b05642bc512385763d92890c0290d0204fc39787c78f8e020a88fc67d009e412a88ec5a30c19446e17e842c91331a0444c50f1857e43c288cc5430c19445e43087c2a22b19b436551138cd2124a888c68b0052) (q (ReplayFast.packedGroup 6 0x3db49d7821a8d63228c1e781d526021ac456a883b107a1fac40a93010dde3282358c8a3080a0f3c23a883b107a1fac590843525022074980872b026e3db4650898f1326310c5f186fd27664edc5ca810d26fa0c9c3ae870b0a16466493f85490d624ef6043853aa69b228c1a68b21269a10d48f3871b19ea4aac5ca844f0c5211cc41d883d1e0a1fac11a9281020e2304673534d964210d41a6934d0363310c60c91e7089a0b7467a847310763c1440e938303622e529a6cb21086a0d3462191e7089a33d4239883b1e0a4e0c5ca871926994ebe2fd939f172a4ebc11a53bb830a0e229dcc82b1642310c5ca8435063647b6086932695ab11b4957843515a9228e9cd8ca0900f10d494046ef903a1cac1ad8b21086a4a046218c1905ba4ab406682f7042a0bec3318835006e0d240bb87d71146201c377825f0dae47b29dbcbe304fe310a9dac0c70c32086a9d9c4690e322f8c5908c430f324a043ae8ce7275e4df29d8c70b0eba4b929d7c10711814eb638c927e856f09fc15b53ab973e0434597417985ca1c748c9846702f2417a9d4c05f00ce08229d3c1fd047905e644f8f5682eb12d42a7400382f2000c0ba53a58e364daa9cfc71d273d4e8e17b8251071d4e861f78474a73f04cc460539d849e4caa9cdc3dd1bfd3dde3948f768363118494681b104fa0c7c0838238a733183c78e539785d210b2993cf05103a4c9c41a508b835e422a9cac05f015d4e4e807823ea64b03e4992534d8886118c1a692e503623d0c3b6876704764d34131917d071205f40c2900f0c7e1d4a9c8c04701fd4e3e11d900f825e403a9bec82b103a09fc1ec937ca5532304285812f25510c6e20e831b07454e3622a8234a0c304c4830538b869e3c82096c5ed041d049e0968126a71309b40c2838ea1a711141a7817f071a434c3a9522b830e48aa6c5cd8b23e2398a9c3c71b1eed4c5e1a68445030645fc1c4867b262d4e162f6820ca707043422a92d8a69b4a340d8934d052d46668f89198a70309fc6f8537f90321fba9bed177083a0c7a649caf52502324a9bdd003001240029bcd1c326ba19529bbc75307150c4e22186fb04de0c4a9bac44308c60d340c1917f0712098c13787530c8a1d9c1e283c726e701b414b53718ea60e329b7c81d0fd14db60bf818700494dae285862126321522877d21121dd4da63a9838ea6cf3c1c117536587e20f74541536388560cda9b0cf3708e54aae0d892aaa6bf113c1f8912125294b7e36492dea6bb1b0c39e535b8d864b829acc3ef07e2297a9abc44d089e2d2a9aad23d04794d4e1f88a6ca6a305fc2bc534f9ffa22049a6c06904754d2e4408069047d4d262318798a68f15e44535345833607b29a1c62120e54d0613f83d91cc54cfe215842521914cf655281a314a14cee21584250715049e0938024a67305f401252518916494299bc23d1e62073a99ad31d085610949984c9b9506326c0cc8b68a6670d443a6533187160e340258276a65f07b4996c7e510853dde23381331eed43f628886e0a1df0b942218f57067643f4186824b017601a4131826d21de3c84323932b869e0092994c4431e423d0c1a88654a64f0c7c1ce822ea64b188411553238e9e0e42970c76d25c14c860bf8024a63f182c2a4531d866e4c2c19d450d8a1a143c178531b8d461dc298ccfab0c1a1a8c3a385af0ee14c5e7d5931588ce1db43b390c8a627012428351c5844e471411450c99e8643242165311868210ac1d1827d067d4c3e0239014a6031134980530d84fa0e9a985c0690111471602280fe9bfb3cdc23a4df9912a360a6fbc71908c647143cc4895977a30ac64391f11e2d1ac66fc8df51bfa37dc36b86810d621d7c44a4dfb9bea37f43b98dfaa613098c16953079ad604ec6c1530580d20b4a981cfb520063cd2980c44b184d4bfe09f8d6aa5fb119c7bb52c386a210b2455c1a3045d218e31e86390ee1215e96183908acf130c7058e091bde1b5c346870d1156215c4318ec70ace380c28f84ed1c014bee2168f4305d219524f4c48b13d14be60368880a5ef09bc18743a98886119c38d82e51eae464c18683a90f314bd602484a6a5e7006c0e752f180be08ea977cd111bde4bb60318292a5d7107419052e981820bc2973c36b08594b962348798a5c71c9432a52e18ece195296fc28501520b5a96ec2e9221d4b6e1da823ca5b318a411a52d7889e08d296ac44701f20c42969c107047d4b460868197045d4b3e230842ca38f06548e352cd83464b2e3148232a52f211494b52c98c1614da963d0eb04ee010428352c58972153a961c42b06254b06192881d10751c4638887150ca94afe2228226a57b02a495dc26305b14846221826f0e2f0b9418647138e261c5c32a5185a54646122b5c4c50ad522662678898892b199c24a45ff8bfe48428e7c611239d323626d8c8c8e13002c38450998a164262947c625251d49d63339274a4ab0b0492a44af80ae12ba8f3c46323cd49263149248a2ff11148bf516d887245b28bec44322f91a161578684a1b701c486d43ad82b60eb2548c5e115214ae621d9246a2af187483951138076444a8a1c06122853ae622391568ef73ae43b9877b0ef23ada93ec67724f949e633c9278a1d7013c87551418596450244bc071112d3f760278fdca56f116c91a52478c36491a95ac61b08e23cdc92352b38c2a) (ReplayFast.packedGroup 6 0x3129d5c4b70a9d4bc68e190fd0ca9309e2859352973f15bc0c94b698e52417c352931c96970d341e14a6d8e820e42456c06125e109065368241115a017c6c193ab021a3c5c5b44a6d80c2019c5cf4241984e29b41208b4a915b22b452f8bb104822cba5cfcb9f115a4eac6c148ad9e2e22b454153c7847a019c11f53c58886061c0798222a78702ac9db803f0445446e88d8222a77337bc6c1831d1c152e7e5cf88ad14d94ede01e80aaa70b403c11c537d8ace01840e453758a5a1b349b2c6970f314d667da900306214d4e25a8548a65310ac1855315807a02b2988c753072137d602f80af1bc7002c09a4d0f8af21832686cd0d05560a946f14d0d9a1e0a7c68642b185620a9c1528d1a856337d41588d0ea5431a5c3b8863d0d990dc61b8842ca4ab20ac3f441b1847a06c411f517380c2073a0bcc179198645cc201840107ea2aac5f1807924aa1164950525582f2330c8b9840315560fd46509315172a065c2008be300f204dc9888d1124aa36f2988d311263f1ca47ab5315a6220b940bc8cc322e6100c2008be3155601e42218137262a3444790806301560dac98bc03d06154c5698882e502660cd2988c179198645cc201840107ea4bbe5f18aab00f24a8625992eea2e745cc0bc914d198547b60338fb4a2e745cc8f68b9502f2330c84792a0a5a309bc8b452a199422f8c62184b3021a362e1ef8d8aa42300340e751ed82f2330c221845b08f9471e03190caa2ff018c044517382f2203c66150ef80f6336a857c3f11bfd05e623581790f452276335889d0e0141be81590e691431bec9084179932a264445082e502f241bc79a80f322e541be03b9359114201dc792840f1bfd3ca62e48f2895eb07141e348a5832e0e92450c07715560fc4621844d08ea20ec41f8f050fc2228445283f71bfd22961318aab0d5a11a49a58c93114a2bd2649c07300f60b4c3648cda95eb11a40f788a3832a08f2450c07715562f8c03c83f108ea20fc34187e1088622841a68463085a0ba445188a58bbe33c2451c463069a26544c8844303e2058c38c87990eba4b843c5826f264522865558c4307e211d441d8f05089a12cc20786ad1146398a405c4630ede1d82402c06d20dd1bc607c93428ddb3e1c2dc43a9a3fa3dc4149806d0b7909060cb8dbc82f3090437687a3026e0b94233871b075205e4950833b0dfa1bec37a8f35265200447d646ed848201dc79293651bfd1b9e234934a8d5b2aac6218b9525a232822b3c34f02aa0e22259d3b719410966215839084831e8c09b807708861b9c41d883d1e0a20743f586ed04c609649ab871909660fdc1208429061a1bf43568aab18864b445ca424187ee0f3c70582631bca0a7439582f306b61e643ae85671c121b5c3318241100a22843784567a6ae1bf49dc86ac89674d5c6ff936508c6229212cc2631bca0a7422182f306b611a411e823f00ce159c1fb934b1bde1c649728e0b0d1a2bd418a83811c06364c02e803704b220047e690af0966130c2c6888310161afc1694af59bca38344458667039e09042c688011f9a16d4701805d0965159e234823f020e08f4033872b1bfe4d949a9834d089a10b41c482db063e1c6413e82cf05a200fc39d856701591bb603b86e726b21bb49ab8dff081e118c38c88a58f321dbc4524ad58ede1e62452c83b1e0a2aac67a929517291bb603b86ed081e1ea6230823d076a1d8638c87988ddb01dc9ac8dfe8dcf11d41f88aaa8d6320ec23a46ad95ea10d464946378de6443a1a5c263061d0d269568cf085db1c947d542e1818e0344115862119cd06c60d4900e82131bf418740778d6201dc084834d088a117c216818307f20e248bf867b132a4c541e2832d262d042603b86b107f20d349ba8c19086606c203bc6b100ee04243d1425585da43f2085c60b0b7104260c184451942263c4c984670e36112c1ee8475107620f441f8f051056205434182e1183210cc7b98b9520be4e943ae8ce701a21d84083810b02124c4421682db05f60bdc37386ed04a20e241c884050e9e2f8c3c482550d5a0a8c1d18349069618da3b0c22f032a068c2ab8cf519b617b43afc4b505c74c7c2dc42e18e36119c4ca89911e4243bc7ab835123861a9482f42b385ba0c7a14cc6b30f1d095e21487988343144438f86e080ef1e8c03b86b0833b499490a407d896a140203bcc4319420f74980844508ea20ec4158077183210cc16e91ed172a1c6403e8469047e1e64216812908ee0bc203ec341084e48d411e91c719e901de65083dd188611d44208811107620747828993131e1cac98093c300fa10149db8be315aa2e54086822f063e0c9c9be819d03420b8c17087610ebe1c3445287a9053201dc12b82b295ab101456a407d988632840c184450712094413193b717c60acc039807d19b64f145ca810d270608bc67a819527094f164518deea78720ac7828c43132a26441a0842706a24f0c5ca938319ea1c643cc875d0ed645dc8e1928b17c54f0e1a7842723be08fc079900ea7834d8494053bf819a35aa9d9c26907114ebe134838ea69f119c39283370d4a4b92606c1630432085430c80cd18194d363ae905e95ab3c5c451c469232e4d3c97246b18d621e8a377c10d1e151ac635883f926991ac645186b1080a05e438d83cf0e562c8423a84351942306441d883d0896033495a8f050fd6)))) (q (q (ReplayFast.packedGroup 6 0x4c7e172931ea59b114c966531f96d24c7aa10c7eb043143b602790eca337068c31483a5233608caa0fd41f189e0f8c643541f87a60f6462e541d9eba0d9aa0dc00d002a02aaa0cc311061a011c87f5417803a003c07e4d2b9a56385aa0ac0450721504e02380450711484609e8d109ef711947bd5137a26e484407f53f388660bea36dc6db0aa14eee004818aa5df0e34025838aa26f004c00480fe9e0309a49dd40b98d7a12dc281407781723dcc03b4ccf888a333a0bcc75327d101de0bc8c19172a3c04661807708662aac89b87a3089e0fc4236883b1e0a4a549f951379e02330c03b8aab172a113c0bc8c19086602e465083db032e11b441d8f05105608bc083905f0e521d741d3827d06713c068a68f00a0df4bbc02083889e032e546508f0108061004555906f17c53c0605c84591e01444e2619112999f060c89b91de95272a4c2f385df199d2a4e54f85db1525504681580aca0df04dc0cb80791b7a41bc6884fb9a0563ee29b5c72926d5503e32286cca81b17f42ce540b8266502628587290a99501e225846ca80b19c4336838ea80712d4376540182fe47e25c7c19b032e2e3a8f5d1eb0671190e32586430ee120ce41988bca7cf1a943b850ef8f2243ba9b2c2eb23c14c06126824b066d1ba683086e8a5df0e2433d8276a5c7095432a50ef865a0f1244dc72125c5199e3339014912b19ac36687278c861c0a387c1c1037600921c0c38100da0cd2374c33924760a3c0124667808a011c1c743818e4e0cea1b6c6a1011107463b98e06817305e405c813703a20fdc1fc834d08c64d94688836d1886111421693c30026018c02f82f10e3e4ee21b6c13726021ba212fc5f91c09074687787a301721c3c22281d10446061c1be838121de22541ad92ef1ad638346f2829d0cce00cc621825f1f22226c38c8e0b06da1aee09f8d1086db0a74395813705820b346f7836d1c0e1a3402f86bb098602b2877c1d102f202e421e879d1ad61c3c1118f5f06fa1c146f28e0905ea3062387c17903a21ba63878d6a848309047fa42e1a7d649fc14ac6090a2647120e8c1d10f4605e43748d11052a074444a8c4327ce2aac17090eea7cf04dc9f5937b1b0604345ca46e98172074444a92ef05821ba43d1836d18851ba601e829503a2225409b805f20060b84056436d8e324ee214ac17903a2225462187a3026e04043748d83202a0034004900308d2142c38c8549047a1e64120c5b5039d074622e80b90802100c21e81791e8650040e8825b0c42038c113817f06da10b4178864d0c86009414a93930481074605c8401080605e409b81d127cd500605c8401080605e409b930127cf4d9468846df81821b7a9b2d3e715554c069db803d002603ea44ac0b900ee101444a4c938bbe33aa0cec19d10f90b8605c81791832310c16e8cc308660f3c980846d107a20541708aab081e1b9c6499364a27308ec2a7888b2271324e64987a285c31114128837d05c20bda9b2c179198602e41e78c19086611b441f87e1107a205462187a30d924d9490a86e327ff1c6439e536582f2306422282e102c64d9467848ad915a02b2915c621088a48aa954d2a925c94ff628593fb8e3215328b0c76322c14fe62ba860ca76711140c393b2a7273cb49c9487d886611ca05cc87d0f4602e422e844508f94fde3fc93f58fc207b2990c4450c42437c12d8709264142be31d875290fb1e74857887ca7e7202c67a5321a6424afa9f8c74f02c648628bcc54d0a9e14448bc51378cf644dc1c44a81950238129f7c00b235119ee1c4867b07194fb63828e08a7d71c64285927ea7d311140c3838f008e088a967c34d259d2e7e31485c9173d4cc61c5867726614f9e03c8be2a7cb0b4416c80631f051436286842ca7bb4dfc17d40b981722c829d7c185275d02e605c846b215f01dc8578aaaa7b3019c0e453a385ba0bda969c05f0155303602490148173330c05c843d18864f7421d82dd25a630341a0834d1942114441a4c0d819a10ec0bc87e9102630349d152d3819a10ec0bc838b071a09449ec8c0c8d5b11cc79b8e50817302e43568aab215e330a57ad003001240524c7c469047a200638c850b25ca416c2a446e9820e043445f8b948d5b01dc6614603869a2bd21a4c619069115c628f9112869305ac2ef858a81732c84621879d0d5a40c49ee8aab19f24b4c1a48993131e0b743a7835b19e2033421d861902d64ab42ef87ef0fda1f4c40c886902820bec17b8587005a01e403a86e904be180c2b8880101721e92969c45b25a54f8e1f981ee8d5b40c4621845d172a4f7459082dd08aa04341a48f05103a1ab4117831f032a09f45a553e1864a1cb417d53df8ec615bc2e381a30b390d263f48348a7bb05e460c53db84fa0b3a9ecd37f05ed362e13f8d8aa79f0ab4734512781861444893470f9832033459046378e1e18da158c2b11a2637c41548e16a6cb177c0f8518f8d2a4d923dac7b5107d3c5e3b1856f032718a40c94e518c324f3a6fcd00300123eb244acc87177a30ac44a8df91e2e04341498b751c8f06bc11d4d239a4639448c78d389a47348c15482af1c8d4f5e3c4857f0f194f5625a85b8a7a7226470953d18c3210d49e7c16b043134ae1518df08e4f1c9c04483348f6306d43d8437388560dcc1864d239a460a8c69553cd82d648629e5c4a7225a012418553c981c2) (ReplayFast.packedGroup 6 0xfdc54e863f0c764ba437481610c0e4afa54ec277262109c60c3827127f6182495f427180221c6423187990eda1d9c2228f4304e2470c13680f3061d09c62228187245609c481a8222950f175c5434a678b9a299a456c62725ad09c6222871908c61e641a681870ece00443b68179115a4324138839120c619b484248ad8012002c09a80e7029d222e313844f244d1546305855082f305e445f47a99a6234dc0f18daa84830e343a0937082f305e412087a9111611a438c92e5088a3d0c4568a9d13d2403a54ec445069e05fc88d8566915b22b44f49400915b218c86994af201d222e234871925ca11147a18e7b08d23ddc9a5871925ca5294222879d081e098c445823b153a0b4c456913920c61cf254ec6c923a5222e131844508d23d0c38c92e50f3a2a74169918f0e7652e44f4928b0e8e403c0bf87411116058254ec44508d23d0c38c92e5059a27a439e900f20c60d3ca5847a9848205e422284691e861c64972834d0ece52d4216812f0f524dc40bf89e91fd91b762eb8a9c84834f140bccf7302f211142348f430e324b94120834d085a1b74a5a92db296552d638c9251296952ce09492e90c9a18ec807870f21a552c60bf83908dbb1114234834d085a1c6497287671e221d74a52800b29660bc41e786dd296211d441f86830e7a1aa42f2878ca96352c44d654bd8c4a3ec2a58d22b297d4fa6354873c84831c649728469048248ac28586211182530c9a992a8848305e422284691e861c649728241079e36949f48e7ba96208f26d2c3f107ba2a12120c469048208fa698ce7b1a6207946d24241a94a090480094bd1bfd530e2228f430c864ba4961842d0ee20d3c323900ea98352fc4d654bda3be111409484691e861c6497294bd13d248f4a00d00f069e5002a5cc44508d23d0c38c89e9201e05fca5c54bf8ab62a6aa5ec12f088a3d0c32192e9258610b43b8834f075a191c9c254bb886627ea120c2411bfd4fa6222923523be4fa4431836f282509062348241047952e638c86c50e7619543a9851104b21b82a5bc6c91f5111de2b0855b199909060c3800d025e04a438c92e5294a11148e28223206a0124023824108d24d2c38c92e5088a48d423b840503fa4ba49618771231e02e47e58e05178f17342f08bc6a96b08ec38785130a9952ce222818726e319ec9b854ad8c4a1662979c01325e505e6a59844508d23d0c38c92e5294a1e7445f8f73047a4f1ca39812912da52b47ad834d0ece0ed40c3867b02f2517aa56c445238a52b42da8ff4a9671c649728469088a3c447b992351e3611dc45f92e925861dc43518ff4a96306cc0d894af8ca2191c3b854ad888a073c89b817f044505e6326863b02f23d6a18cc455063152ae95c8f3710f952a6051814ca94f118494854a5824622fa923c0d50dd6491aa51c4552529012e188804b2305475687591d5204614ea3efc1ed0fba1f7c41587eb074a1054728541d8ea25072a50c5d303324fdc94a549f88b64a4218ccf05105620d411783190741326e811914b04452e3e5c78c9a914b114c4525461a8c231faa4ec5f10da93e8e7d183b8a7b30fec2008358803351ac00c86549bc7017c6f180ac87770eec2165273803e49ca99ec01f27b12e3e5c7933ca83f507c5d88ba907a22ef2a4dc0f3293306041115489876a102a1ddc3bb2911490e2259242a92f348c185803d1f5952560fc823ca927506c8b95491808202aaa47c5ed27a9007e00d80150269006600c801f026952362a384fea9170b4416780a90d9552260ad92eaa90f1014134809d059d4bae3a48358a337114c8cd515d887218648ae517784fe0f7c9759176a5db0a4c976806d040d51fe310818128fd50be0d5942ea64b111c992548580da3e02a41c45b04792c5e0b48b16a903094c6f242df88620d9a064c2df01920beaa3fc0f50449134e69b8d3909a634d2723d00f1c8e00927ddc6a31f7551f62b784910b0551ee0b69218914b1fe441788a4a8f30b7421b841ea5ab1bf496a48a586860f5445253e58c7219dc9f2547787aa0d9aa3acce718321bac67c54739e86188412d94718a163cc49c943a38686112ca03924107455176132945ca8df072c0ae860ca8db05cc6d1524387a2490aa0ec439283a508aa35c01d002e04d2a34c7630b8e1e2a997d32f08e9519e3c892dd25c151963ed81a6a8c70f541d253458ba64d127aecf5d22d951863a88cf0a8bf195497087230f31517607b830aa8b7108c18854598e9615d41ac545787a2501aa1ad457286a3172a2bc3e707ae321aa2ac3550789514e1a18364a8a315dc3a6544f86ae10b2a26c01b001a03f2971c01b01f9226e1248025085a0d5c44d92e2a89710d423951bf88ae46faa24c4b50a094f0621a93c0962f05b458b544784ca027416c54458492092c168541d82e65072a21c0b502d63652a20c03d01f93d2e22d8f4aa87f0d4c1e3543d8ede417aa1dc3e7255d2b562318ad4a87305cc3a88366a86f171c8bd543587ba313a923d1c926fe491a877c28522920ce421590eea6c720ec95752b18462065490292b10f224d8aa19c44f10f94fd69fa87eca8630f9c238542f86a64ac236fc44b255d0cbe19786de864f19dc193542d861a50ae02394298ce209e2193c04104f10c8e193841b0645509e33686cd0c8a1d52a12c671061d490e9218846a84710e430c81730431)) (q (ReplayFast.packedGroup 6 0x3a6e39e84ff0cea1c1a4d8c6c90d864b846f78e051ad637fc1248a370ab626c474bc29f1bc92d167d884730c4a20f43f58cef182e2c7c9568a3c9277043449d4a2b8c262e124ebce151d3638d24e7c79925864c6a4afc56119991ed63da847492bb11143eacf4302f34cac21640038e32000c2228179210e3c6a378c3390de2101482846f188ce417c4e7833a8c7728dc25a831d8bae17845154295863a3a5a0bcc71900060a540bc436f8c8a18e43a94295a4a215342a786090a264afc14a936d0bca237a14ac4b9097e2a42138c249049e1f520bcc719000618ac4eb854e8007000c0bc825f8dfa1bc20bcc17900060dbc222879d0e32097c543863b194e3c6c25a8ff484bf05e4001836f278a2df408382710f3a097c9298453138e11244ae895f271641820bcc00306de09c40bc8f330b822d140c191df27520a548014b459e66000c9e2871913d22d14233938b260241825a2c5c100060dbc9e2827102f21c6499e8b4500be01ac2a4860b0b722a4428285010d86129a5a2c17900060dbc138933d0b824f142228fb526b2400c9818b4506161cec11480ab225a181c28385bb1521293e2f285d7149d3cce001836f16fa041c445825e86df4f14222871901da047c08c89e9044605fc9b68fed04920c2a12fc00304e205e4222825f23be3c6c30493ad052b119c98f8f211142098c1b7425f80064f1438c825f08ce4e2c98089e920c1097e001827102f21e7438c81070c563ccc207825f0ab60a52799c2631c0a40e42fc901b0d92017c9824b45a8d61c644f4900320360c4c5a24b478bae2e325a2c4450e321e4c35192c325e10dbe1b78405242d2cb6131834b1e6a1cec214888105a5273e2158240938f271c92949cb84c6498a4e3c88b08aa114c61042959396273c6c589c684bf2d1c5b38d8b1659000e1388179088a1e7438c825f084e11242338793052a000c510c0ef25091f56329864126ed1a2612486530c824c42015cd3709ba3a12001cb7d13d2046408f8137020e1114109872b06b628840ea818323be3c6c81a80e70c0e18242a48f710d12364c6f78d110056139402a80810f821f542eb80028d1318ac929868894ff101410882d7101a081a344ce0f1c16364c6f78e051a221a24015865b094217c470085ab09ba058448380248cb7015426184f109d602047038e010f8a0aa432d4a2193d2046408f8107088a29fc5438a2126da092432986410c9e24443a987070c4e0e2c39e8235079e103c78286c91e65288651092be94ff2df44f4862b24a624449b692bf0c1215244ebd0391c090a5612f846702f2007c14a90df245618849f58f18852b097c3c984670892041c1388179088a1e7438c862b16fa0a549bd91df04524cf43038549207216ec53f9253274a275c5a24a7f950e29fc6d284749e6720ec23884331e65288630486070b82299c9a985bb144206541178f05107611cc43e8f339e66178c5354a678bca29fc43e8a66a96b1b24169912d0a0d489e9299226a74b27248e2c55b1675275e21991c51f6218944eb5391944208bc782883b08e621f4a5d855b1811489e4ee91c58ab62e125a2cc8b244e2d1253fc83b1e0a0b84313823485c317345c9425f84e2111438c8f430f32097c2228125023e04644f494b326da4afc11186070c12039c8648549004a416c850425f8e321e642228f4304e2097c32292c30eca52cc06093a502620a54a5a84c10a91097e1388179088a1c6412f93a50c420b84114425f84be170438c879904e2111414a90c90a92416c53f818323be082405d803d01fd29fe38c8445052a09c43cc90c904be041c0bc879d150e22b41f889ad0ab60f7453f425f8e321e642228f4304e2097c9d28131025647143289390a38b1c64138879904be4e9409591c4a98732147e5888b166552fe74a8d3709ae3a328e2c445238a18242a486a30ee252e62d48e04a96b11148e28609219227a49c8c3510e824db41c893910445097e38c879904e205e422294b3296a111438c862b05c2477c12f49ff8a4227faa5ac71921920b843048228a967111432592e9258522b623a883b1e0a22b45104c85a966494c2298a110ab63212a59c9d10ab62dba543c5e5150d52c6313844f295f448411a540188aa494a9fdcb2907be2d8a913c45124a62de28e9c44d10fa2d0a617c5610ab630ba653c5e1194d43269a9931b0a9139ee2ad8bc29963175c4fb4b7d8c2618446714a218bc22e0a326c6270c4a2df42ed8b868c771734510855b196109c63268e7b0e3249442318799219209c42228f430c7605fc0128719101618ac2f9854f0972446a31dce7b0e32494423187990eda1d9c2228f43069a10b412083f707660ce431d939723864b841379139872219b439e4e7b8a264fea31dc2f10c762a72326c44508c60d3421680c10e321e6486482710eda1d9c7a1880b02f239ec0bf90d30c9a3c949cb913901da053a89cc62b0be6006437d873d0d86446e5488e04a1a71c6402f89e9004939ee2228463069a10b406087190f321d9c7a182411cf60ed479290d304464afc304927ea1a71c64076811f13d208ac012860702c143261a6844503060fe4120464d84e21c6423187990ece11147a1834d085a39ec0bf864d13d21ba2326c71908c61e643b38445069a10b47a182711cf605fc06082f10c9a00940358eee9cf70d342228241076a) (q (ReplayFast.packedGroup 6 0x4b6c0fa43138df24d720fac34d0ea6199c09786f3248a498c010800f04964a340c5412f8e7a14ec364808681731c644f480030c56188c09781f5088602e418985491dde182c289868b0dd23eac93885be8dd3110c38c87930ed61d947a191c32456299c1378df9061d1a2e38c800313d218ac31186e9025e07d422180b906261524289879d020e17c43458fab0f3204d4939844900be38146538a9117fe0f3c107468b8e32000c4f4862b0c461ba409781f5088602e418985490a263bbc3c988631e861a2c431862b0be24a2409a92731c0a017c51b8a91041e08244e5837d214e3f2c2b08e7a86271c640358313097a49447d5946b26b244642b991c2862701ac26086a322323eac00f8c84817307d4221812f0e3227a40018c2f0a923bbc28983130f2602e47a1876b0eca470c9ae922a8627110c7d587991bf204d4214831300be4f2c188873b0a0502e638c8c2f1dde07d4221812f0dd227a43c988631e8602e4345d2a5263d02e643187190a92144c2619289026a002402f84a70a0602e439d87710e7e1d043454c2f83ea110c001812f0c561ba4311806b096a12dc7da847708ce1e4c88c93591e361cec3a181d19c1e07447064bff968e189c11a86b19e0a1ac223bc4b508861c644e741f58f3a000c097862b0c46041c38c810103ea3eac23b8bff0a92406c305806700be16fc2f891391c0a083c65383cf11592ffe00f862b0c462df42a1806b2232321488e8e05194e18ec2b0855b185e2c1477c8bfe990b1304322857888ef1c647d584770a92406c30580670b7e321431e86391e35321638c8fab2036017c004879908922df408384a70a02170491344778e3212d425b8f1b0c7a192c383873d09e2425c7028d6b1a2204fc51b41f580061e74097862b0dd2188c083871913d21e4c74d92510a923bbc30584770ed61d94915864103ea4a2498586c504d61cf48318c850bf21014596838e990b16e47028195194e2d1c227939083eb1c644f4812f0f261e7400181070dd23a6c315862324a23bbc23b876b0eca48ac2a4860b16fa321439e90630cee07d42dc85c10bf2530c20282d083eb019c0fa82d305a21014a084c858e3227a409787930f3a000c08386e91d3618ac311810124a23bbc23b876b0eca48ac2a4860b16fa1cec36286710cda07d42dc85c1190a222c6b58e091bca0bd49d241f580ce406c19b842b084a4cec1c881f5081d11de31585f11c0a11dc51b525180d61a8c2d784c09d371e4c001812f0c561ba4311871913d23a6c25a876b0eca3bbc91586570d861cf483186770cea140c44c90790f0122667e58def1c16380c44c8e06a457195498080189d37130c32188630e0e1cf436486bd26161dc439f87470e8244643454b2d82fa0614830412f8c56000c311871913d211a49728e9b08863d0c097876b0eca16bc8e18eef0e7a1954441c67110ab19b47f7830f061a011412c412f88d23a6c2218f4310aa1ba4099934b0e324b9431580030c4627a432188631b4a04bc0d8826d030a521c9158863093e525485380510e7a0c0444149e7869e26c2441c62b0be2220ca4b8bc69107220ca5f949713cd220ea5f94971cf504be221812f025204cc38c92e508d21e7411e8883039e00341a7815501fa0904596840e9d37215423486e902661c64097812913d23a6c91a9250a4c719543a98249071d16be2d79118a4a318ac2fc8e050bca530274dc46926964b9432188630e0e1cf48c786d10ee2194c1a887472272521c012908b136305f40b048558e324b9423486e913d2000c315885508863d0c4d884b50ed61d947779378936311a42218f430e324b9431189e90f3a190c43189b11b4a3a6c9d381b124573da49c44e9b88d2110c7a1871913d206c4136809f0a0a140439d8049061d36962a18fba9363218c09786230be608f499b81cf0a8600341a78155094e090427f8501059a103a42ac71925ca11a4374879d10aa12d49a98eef0c1626c40d985ed0b7126c611e85ad1d361b242078e051bfe3694543485580061ba4099871925ca18ac311864310c61c1c39e86bd0ee21d1c88c92e50c86218c383873d0d7a1dc43a0873f098611a49a5868b9c1237bc7068e0b1c0612043458ec704861b5c32f88548dd318ac00186230e3227a440584630f321d9c3b689b10dd2299c6fc946b1e36470c39e830f069619c48534a6785ca228498092f08dd326c4315871908c61e643b6880b13d2299c2f8922b02624c042608eef25c2494483186770dd14946980862b0be21cf4338866d0dd3381454883f9071e05f40c286e8a45748ac90b83f9227148ae260901aa42f019c0348b4aa27318ac2f8911a94cf1e7400189b10e32118c3cc876d0ece202c3158623020e27a478d813102563ccc39d90630c56299c2f983f90f0338346ff87811c0d299e980834d1c0a299c1fc92df2662109419b83c1041e082c04f933894cf2a1c527844f14cd3cce38c846326021e644f4873d04aa4d6a78dc719003e15e430691190a22406c00c805f0d861cf433a850293631c6423187990eda1d9c1a689e9000626c40808fad282e110c9cb804504da470c89c92e093631c6423187990eda1d9c1a689e91362110c9cb8f4323864b84a12873c936304cc38c84630f321d9c405862b0006188c4f4823d1e223ff41da81bb0be615e430691190a22446c31585f31362) (ReplayFast.packedGroup 6 0x1af67028e091bde37947008d1109b2147c1508bc28d1b1cec00c811f024a1c6439584c30d7a0a5c40184779c12382c7018def0dae1a3423b8ec693ff4fec1f783dd164d15ae7118df31c5635c402ec05d0ad526c6231876728a9200e00c8125023e1af414b84c30e76046431580030c461c644f4813706b6021c27884f5029e26c4040ce091c0a37bc7008d111bca1794330803b00aa0204150880293631b0c35e87190492011c012911921ee15dc17e92f090ab1c643c98747219215e41fc81ab16951d060c280508e1b0b4c1fb88808dbb26c4828463b886a10cc56c4477a4ae1c321c3c44d29550afe2f286dc850f04ec09e8cfa80331c6400c854d0a22000c460854f070e0afc82f92fd0672488c1438101260e18ec23b873d0e0e52e44314477877e381215fc387057e000c38c801911821534289854f13d211dc39e88550e82505ca208df71ee20b4a3a0c7190e7a110c2a789e90c564c1c185863b049a37dc7b8874090ab1c6439e854d0a22153c460862b02021c1c98386750c761d047b888551363202c44b48558a9e12d451b82d909e638123a0c2d11c0a101481c4477870e0afc0018719003218ac460854d0a22153c4f4873b0d321b24362847710aa110c1a5928b1fde0c34a0b80450e81215608093070c76381223bc719207217c4202880b097e16a47b88799059e109c210905307110e1e15f80030e320064460854f0a9a144c23b9109070e26c44ff84430e761a6442a86d093631c6400180191182153c15f8477070e44242a685130a2227a49d589b113ff3f2c4f59307288227869088d829363110c39d86c31fde0c3c186800f008a10ac3a0c4290caa0e443a0879888ef1c642a7846720be0ce48f5828f06760ecc343933b20c63cca1c3c101260e44244ff93b9010e3f2c4f042bf80061c6400c862b11821534288860b0a9e27a4124847704c609ac0808707260e1cf431d86990d920afc8a08e050caa17e42f88a7f06a216a41c3874c88ef092438c80190a9a14442a789e908ee417c19c91eb051e1a1c97086771e6511de38c8019118244b412480030c561534289860b0a9e27a488489ff04de09b407e93070c76381481c84770be212fc8bc85ab004a0d444d844778e32000c460854f221227fc137854d0a2609b407e8a570e7a0bfc12489e91bee144439593ab097213cc23b8655004a109c3c9945106fe296a3fac6270fea08ca52dc2b10c6d295e34c86d109e238124ffc101260e35ac9dc89ff1c0127962278f08915b4b843cc489b880a062a36ec5cd0db90dde1bb92e690af0d3485c46e990c63da2348c8ad194d19764458475108621ec5c986250c5d074652b83dd14b104ce2f285e114b504be6f48d711c46197471a40b988860124026885680331c644f480b90a16152403581330032110c86c86fd1f6a1a649ac8311061a119c450812b01ee226a00cc1330e3202e4285854900d627a4395812f053a006434381d10e7a1bcc37c89e51f564fac09a8f710016412c31bce0f1bde38046b58e070d22323224ace351c4632346b841d18e32142c2a4806b13d21cec36281d113ca3eac9f58135001607d20e8c7190c6e09541778134803304bc09987190172142c2a4806b0e564d4c25b83130d921cf437984951f561e649f5801f026a006423181d300161ba47ca8fb703a11ba67b886e905ae02a42798e0f1b7a2a046ff44958a16152425b93530c5627a43c990632456194c3a38da524f614d424a8781146f101416085f30a0d125624a86e98c5610142f986e90a0d197671c8b9b1be5125616b84f30da904be00181330e3202e4285854900d627a4395812f0cba1cf437986f90d0e41444f28fab27d604d49f7849493cb01ac3c986a324561d9426046878e32202c23184c10eda1e6232ec7190a161524035873b111a1a643688087101619c4336853b15ea4054233931d008a196e2158425072104be3ce800302661c6405c850b0a9201ac3959353096e0c4c097873b0de6196c7d5879927d6007c14b8463092a074c6f78e0b1ad6381c6de84ef21d6016c688865d1bc9196e2858549096e01ac4f4879320c648ac32983510e8e1d9c6d2927b261614d424a931d266a109420781d5165a0e44963827720fe009c6f78e0b1ad63444346813f0cb5125609a800b04ee199a097c7190a16152425b9353025e2bd480a846720be3ccc98e8047008a1dc4215842514d904ce38c80b90a16152423492e5026616d411e41f58e761b14825853a82671c6405c850b0a924b94351846900d627a43ce84c1062604cc22190d90dfa3d0c364812f28ce03dc3b889cf201e0d443a082fd22d20e440be840e82671c6405c850b0a9201ac97286a309820c4c099846913d2000c3ce872b0c5607d49a586430ee24ba432987470e82273c6d2842f0c1e125439d927b0a6a1a1c4f285f320fe4e9c16b49e58a0e1b54374c2c70ccd1a1e21786a30ee21d0403584c10c561a1c2e085f320fe4e9c15886e90e7f4bfc68846e993ca27842268b448d0f141c963823d24ee524c0fc838e8ccf37bc7008fcb1ad6381c3438c8c892b130c083873d025e1b242788087212e031c80a80450cce009c02383cf092a28dc3458475107a21043f587d3043605046f78de505422b32345c5cd0bae32d224ace671d3234dc7428dab1c9e0a8424a41f586264b9435184690ece))))) (q (q (q (ReplayFast.packedGroup 6 0xac26486dd814e0532348c5d719dd15ae2e68b1e8993006426480a500560532264c62b0e320064015854f207212d425c80030f3a053427a873d09923eac3cc868d08c6103c0a589d724d217947e58a5c89931c642a789e90a9a144c25a814d09ea1cf404d87930296040c2218a810602273a23bc045267105e63438f708217521c4e5810280571a4401580190232047c31580030c461c644f4810b0f32109c21081790bf217c432684051e021524138860b14b600920bcc71902161a4400c802b02f2028c23b85490c1616dc88d44778006006408c871902161e640bc802b0146026423b86910c56188c88c8575223511de210842721a6062c34441798e32042c3cc84630d220064015829d023e049409189e9026e000c31581790a923bbc30585b708ee1cec93584c9080a4f9416c82630e0d132654881cd1c56388c71a8dc31c7a346426487ad1fa111de395873d296e1afc7c1847682f3046408f81250c4644647b881790e760b4c13482630db905e62148421084e1cf487e86bf0d8a22342ba85730caa003c344889b04e1042e34880190056047c092871913d218ac3c9810b0bf217c40518405101616a43b5876511023bbc16b82cf0d8a3f5a085c7930d2200640158119023e049409181070c56000c311871913d21e74085873b20c604cc2a48eef0c1605e42b580a30e1a0b0436a470d9c0a0b446538a91149e0f3c1fb85b90c4e113c11a8f7f1f023c141c8883b085e11c22b5c70d05b1042e3158623026e1c64395873d296e1b147b488030146050c16582c5059a0264928856b071e152454881050215200e38c873d296e047c092862b0c461cac401885d024a047c440847690bb047c09948038d8a3da435f871913d20d341fb86870ece45f42a48eef24c6449c97083830daf092c1674691803200ac08c812500061c6431580a70d921cf434886d7080a0b6495e82690dbb040c0a746d7a072053c36b85028d231b24a5a85070a0a3dc489683f705b11a368cc90cb2691195e2608c850c8a18e40068159153919362a18c2e84b3110c12c814f01d20c043ea4259812e09620bcc2490cee05e438341338d0e16c202ec44322d500ae38c801913d2000c3ce862b0d1a1cf402e802b0a923bbc3058657026617e42f8820503f608042df90630eca1dac1c7867724c504ce00c865702861c643ce80030d1a01740158eef0e7a49ac08f81250e5604cc21084430f321c1c86586770ccd04ce00c865702861c643ce80030d1a017401585490c161cf49358119023e04944f4872b0c9a1a448cc81370ad63f2c099809704b21e4c2db8bc684b31e647a187d520c62d1412c4691869a118c54091268c9b00640a187190a92182c777926b0232047c0928123020e27a409b879d0e56092433b8707150205e48cc84490f2615ac2db8ca70c9a200c9d08bc68caf017400c87190d1a1cf40928123020e2df43ce862b029e49a432b85c10be2202c8cc89c71f962cca32bc0190e321a3439e814f24d21e74001805d00563bbc08f81250d22108422187990e0e432c32b88988d23006438c868d0e7a053c934879d000601740158eef024a1a4442e870710ae195c8cc88988d23006438c868d0e7a053c934879d0006017401585490c1649ac08c811f024a048c08389e901d20c0454091991f961f5422487930b6e295c8d989211236246448e8691123d00ae38c873d24d6046408f8123020e18ac31189e90e56150c36e8687223216c43cc842708421124617802b028638146538b470c4e08d4782883b0cce09240208b45004a15d42bb9371079e11c421a8f230b962c7a015c62b0c461c6439e8543185e047c34385b10f32108408c81250246053c9348bff005530be88e85f097ff108421386fb0ce6505408145b1a2321a8c2d790ac80571b747e5862b0c4644640158645097a1d4c642834f02b20e42015cb7d020e1a1c595862b0c461c6439e91190dba49ac4f484c10b623cec491802a9657103c0998e15138e27fa0bcc44305fe09b40bc4a8188c63d0c6fb46918ec63b5a015cb7d098215cc8e1875326620f3c34889c71d2a399c69b802b0d7b0aa4595405d80321c64346873d024a048c0838b7d026e1e7435e80a50286026c54090b30e5618ac27f85c10be6202c8cc840f138e27fc6f88d6d1c2601747084a81896a13cc533c2bf1c091af6315800300321a3438c873d024a188c5be814f24d21b5c2818507221244647e586bc8daf19d497a46bd896a006409291090a86048c08387190c56170481c88550f3211249298b328d1b006408c811f024a048c38c89e9026e000c3ce872b0e761a347d486bd0a92182c5338a8102861b5c32286490c72463c3a98b451787109c21083908daf18ac14b86d10c822d14a0286d70ad608142fc4b9b8c7652c25a2c03f267202c2540c7191f521af43958a810d3611da540c719023e3ea435e81250e560a5c23b4a6d869e0e4223bc4771c0213746884a67820e19c4368918f0d2e1084214844914ce050c188914094cf0924315814f008e009452b85f90be2296e0d685be94af16dc7028ca70c9a2a440be8211079e200c51bc4710bc23c8a401c83b1e0a08d417046d79c06133423b46bd8e323ea408f862b0c4627a42a186dd0d32223436886410ce219b436b911d0d791b5e08c811f24a244643cc8575084e1084012803f0721) (ReplayFast.packedGroup 6 0x38b266cccd917c21acc5e44cd98d6a1ae466c4c8381e244b262ac56f22024862624cc4919060f5c62a4fef82aa07dc0e74fbb89123eea7ebca410dd628d27e8c44104453ede34a86a105a53d6e0b593f51ca13cee2268473082e0c92456c45f11593cce1ee94069e37065c7d983d527ed3b5e030803f209d350e077853a9a5b017c0564bcf8abe15545e74ccba6c23bda519cd33098e34d2516cccb145a154c5194ccb8ac2156c6654d279dae349c6a1829f1a593b5e76b82ab054a392276bce57054239c2554caa11552175454a4a298abe15945144ec7802a4eea5cec6eb17393a6e22d93549cf7065c22987f49ccf3f541194e658d6a0f7c3c748bb90ee22ea727c7230a9138f621894309c7318942e6862e84eb09cc13a80090c720222709c62927bd37ce1ff92de965710d459548ab88a622aa6d5c3ff285d369620293ae806f00dc93a4d718cda497a6adc439247d352609593648e430d5ca2842558e420952686c067211133ee0338f5a8fb311fc3ec4ca780de47a2587cb0f0b862c3254ec43515393296091814c991b19b49684a5b8b56296a5e3cbc7020530be6a484db1ab52ffe76a84dd1abd0a5614a8e66978f006c0c54b9b8876086a595c43b17f91d0613687409653004c0048102953b419c10d42d182fa0b42548cd331cca0a9473c4a8d821a5002540c44f252929fe0369008916f113c45b4a67821a4e3252ec7390a9d296e03784c094af004c00480fa8dc330fc2e18c4085df0bbc3704a478172128251bc65505d24bc24ffc6390981275e21d82188a4b149470049cf884e10841c549c79f5e11d24b7c01b001a03fa490c159031521561248854923f44b4281491d8c2a2c2a48dc55b0ac22c1248ccd111c0e0aa46f7489ba6da089a44cc44304da4e241b98388910310d410d4855849a0c323bfc77f1c0d0b462ba82d0900715842ad85d7198d1eb67c9849f0f5619e41c746f98cda19c41c546f38ab6158466385d915191bc63088cba8daf3c1c43e40b9809e02e21b9c44306e51af621d92b48d1b185430889c08d130d3c34446618a3e198492c468986a2343a343c445273a0e341c5824926d91a067fe85b68ccf06543fa465d88aa1fd232bc44b1f61193612486d68c6f178466b45e381d60092264c34d092b118c1e142d1869e43ea0fac6150c262c4a0bcc0690d1904be3098a348217002c00481348103156c652402ba5ca11a482d823c8033110c97d400380061e7438c862b003227a4015850b118247342a481070246047c08c808102f2042c09780eb01e2050c16885f903ea1cf416985350492381488c80250aea2a420fac73b0d8a223482585370c0e07d2168c40514fe0b3c124847683eb031c12c862b03ea0b3c1248025099217e47028ca7149e18ec313844f046a1fdc3f5821b05a2178c2ea8a4685a3179452241f58c560f3c20285f905a23812097c01902160a7438c802b1182047c28591cd0a9202040bc80030246041c4f4879d0e5618ac0a79213013217e40fa873d21b21bcc37c91a9025e511424a8a91097a19543b28636892b38d424a86811c7104be31585f9079e0b1c09782d1994e2e6c527413390ce160a085c0190e3200ac460811f0a1615240408687239a05e400182590232048c08389e90f3a1cac099814302161cec37e86f91f8a14e430382d1012e200c33342d18c5617e459580b100823f2a099c0190e3200ac460811f0a1615240408687239a05e400182590232048c08389e90f3a18ac0a780eb01e2197439e85350266193488c8799084e108432b857505a21eb4012465d8c561cec34c80870da2223487b85370c82181c01284c90bf22cac20785b19a1a37fa264c34f08ee43ea189c5730eca16ea168c9c71d2a399c69b84e70d79042e9de873c8103006438c802b1182046408f850b0a9247344f4862b0102029c364814f0e7a03ac29985072072101416b94451ee211dc01281ab040d020638c802b118200642858549096a436c0018259023e048c08391cd0f3a0b4405284c901020c4c2e084f102150c4e108820f02fa074a040c4c90e3200640158313026e142c2a488c1096a436c16880a5029e03c407582770232047c4f4835b01021cec29a85330b62141c88c87990406109c2108689153a15dc012408189861cf427880870101132638c801900560c4c09b850b0a92230426184b521b60b44052814f01e203ac13b835b08c61e647b483f910aa2d2c1c781f7223214d4298808085a318ac81c8a6684b318543088b1a8217271c15889ff0cba2ca2015c719003227a4001879d0c5600ac2a6854f0a26132494e8259021617e40a6814b011a02643438103088646ec1318f710de21cf41688301079e1f5422487931c0a329c5488a4f2452189c0ca82331e0a20ec51b46f184c6110c39d86c5059a425c945917d26fa3da4914410b8e321534289854f13d2028c0a4810b049601c423b868702f2119c90684250de121762108798900701941248277168a009431c834f21f613023d6c5e10bae25ba12cc71900321324015854d0a26182c2a789e900061e743d680650d0e217439e8881012e200c221814b24d20964213889904e22d141c4489983f2415c34490c4910302c401e814a90bb019439d86990da21904338866d168a0e3c02e840f1007025c081814a8f5b00ac0a680188e1b17848c344c98032)) (q (ReplayFast.packedGroup 6 0x37ba473c917019a239a9fbc34328c54fbe04e8265059d4fae38d87989faf3f5c4fd53e58026002407e53df896a1d6a78ac1a307ae1d8c2298f149e2f171c78b53cfa24208ca9e5c34d07f20e329dec61b019e2a7294bd297111d4eee394833aa75f06642e787f4a757048c11d53a988ca048411c539d88d251c29c8c88f108a21f29c7c66d1ed14e362eb931a9ff31ca47fc538988b23c0a9c2c5cf0c5d4dde220861f228a4ddc113537d8c4a4c6a9bdc76b0eca19529bcc5cf25314ddea41932b217d4db63138a66a6cb116ca395219a43239bc94a51e185ca038409591e0a6c3177c1f88f5aa6b71ca497e5355a93e2daa9a5c1f1265a11c299fcf051de94ce611f800504794cde2279335a7ee08ca7e6cfcd04311ab621a86aca663419c728505b8c3205cc82d4b9f83322e7a737c8690ff1373e391871f0ca90c1617f830508590e6e34b87490ca90e5e1cd83971cdd0e666ec83991b9d212e04f80930049015601784dd00aa212a995c0bb008a0012990c23f084208a298fcdfd24491b3e34a86ce8fa305043e8821aa6371844317531388d23cc2982c49b01ea14e2981c1ab036a178a786c5110e3e1532002c0051e1922b600288ac9d37001474d489b800a226a343c0050d0d00660028018946f001451b5301800a4e72596c00516591f5600287d492bb00144ae4477800a11da5a2c00516894bfe002936c8e1f00143874e47800a391a845c00521154bee002945ea5eb00149c752f1800a4c828bcc00522f11c460028710a5cf00149c241b1800a06c2830c00520c1403e002900e824f001409352e1800a4cfa96fc00525c137de0028df6a33f00148cf51c3800a470a389c0050e2548f6002923ca48b001492251b3800a46ca8c2c005230934360028d0c99f7001467d4fed800a3fb232ac0050ca900960028024a5b713742b850cf889a2084420846e9467139451941f783ee433a968d0cb078e0a4a963cc7117e61bac64052bd8cd61c0295ac04320954aa633592a8a2ff1a6c162917ea5531cec38152a588021d5a94ed47910794a2e0ac8f310842089a944c50b0e523eac9b588c10a921db43b7813109814a1e30f80ef24be25b2942c61f202e40fc11e5277889e10d430a9275a6c2086a939c3e5145949c60b58216a4c71c64954525f8a16496629e92871f193e2e0028311061a02ec7c54f6f885610941c445e3800a037c2f14ba7800a039c7b74a599b7e344c0eb8d9494ab2e9c52c83e714a92e9e1f683f117492b1e5638ba68a4b14946b54fdf800a19dc7ef48a9801a22a292bce270b02390a8dbc183236d494630a84351f61491e22787f4a47f165c71551b9886246e291bc0d51add48ae21a8f32a4530fe48865227824248da911c83b249d42d685a8886a42310c41f28470a41710c492751ff820e4ee28f4c8851c713ce622b8f38a39b0fd47ce519b88ba1e628c3c4591ead45ce076830aa2d710ec7284f3987ea4432695cf391a560a7c9e751698b9a48ba4bec125067123f621e897d11f944e62f2862ea14f110486849e98b9a494a002c00513d1351e26784e71a8d3cb6230823c9337080411340058e3200122ffc56f02d617fc3e4499587fa423a4bec4271e9125d613c830c800b429c4ca800512fa15644cd40238a42147c6ba40058046429c4ca8f2d1336157c0028974a14f429c01150d38ec64a3a328c407090d191e0788f8e8c7f02940a644898876491a243c44108f9008e32889950c8e18fc24484870046140427f86cd014e434a893c44f289528b65408f07249d28a651685591451446e233920a9f5f3ebc23850fd889a11ca87dc16d1e3543de0cd8f5aa1df18643a88f2a9c9b094c72650eb8d521e3a85cc7511b45416ea118fcda31a161a2eec5dd00fe07c2739c18f044538ce1f384749c3f1884077822a931b462c3c7498788d248d24b6c62123fd25961f78e1692b70d0c1eb8763233525260528210922b0d341fa8457078523f61c882030715238e1608088919f38ec70a835f1bd121360ca8ef48f9b09fc73946518f9a42e43284023804625d23e6c7cd0c6618744cd88cf0aba25f23e6c6510c8e18fc24484870d961b3405385008ca3008c4ba8489090e13fa141c57f1b85008e01184cd090e0a0c2448e2085071364011c48700460a0a256c9cf1e05122e23190ee850712247154023898a3a12008ce231c56132c68c4005930e18744ca905b0ca218fc3a9899b0022245444387eb0009004631088fd0c3a17044c685f30ade189494c8885110e223c40e88710fd62114a11895b131a130c244848b0eb61524083870b0e52252479d896d080611743c8832304fa3e744b2827f0ec638cc2ce82831c3d001631088fd0a2e130c307848900460044243858d0bda062c471816b1ca236646cb8da3042e10ec332803509261594424884d1f9a1f3400284ac922b1704307862f0c4e245482d94a521a7266c2b288cea193146c3e450c588ca08fa85cc73913d142b61a68443236d416e244848b20b5429e3188f2ca1131fb44348584a0eb148c713505b8e32152224bc581092d414e01e9312875f0ebc83a4ac782da05a45634ba7974e2b040b58a54a09f018c82b501583f245ca6e6d0151c6a133c715457f8afe37042ca8e328aff164c2c88dcc8af715fc6cb857b1b4515fe2bf857d1c511e167028e070f0a37fa80ac4e3099a) (q (ReplayFast.packedGroup 6 0x243630d8a9c92170f441a182de827710d4227862708e604ec784490988ce10b2383c24b049a1c1a483c4351995241621986ee9207185477c48ff88724a02475c5e90c650d76481835c91cb1acc1cc48df821a23623e3c33712d11d6621a861b04311d4e19b89908e0f119c8c845cb8b964a621dac9570042003c0c888f921ce1904329875928da260a19bc00f00421c1c0c58337076a439c32086530ea6368a19bc707066e237c1e787c691af0fc41ee88d691bf190400780210ca609240c593688f8f23e446f87c7089e112c48888eb12c11f1e47689828e0f260c32086530ea60cdc48288f90f8e0fe447283cf0bd610d430c8471107a1fac10c81630e0e3fec47f48e5889248d447247c7879e260c21a8957284650743f584190f8d24163cd86410c92092c124948b0d9a34ac4914903819a033c4974707849e092482a4337931223e419b89830b8e255c87389830ade416a19bc337088616a4488844f131223e421a824d0e0e237c5408f051076215c23683db12c11c1e2d48911131218a42278271079e0fe448193ce866f1e6c47c89330e0e241446f8989086a4d7c488864f0c821c0c19b80c722ad0cdea52800f003a0cda383c43512f24ae406a94ab0fde106c40c82fb0f361c1a482c64f0c821e6c3818ffb0c3a190400785ef20962092481c1a312c124060b1942091ff24cc35e897891cf271c71c42f591ce35d417a8d6a866b112c22688e5066a24e247ac5d30ec61e2a479c1a31e2d23a621a88e891db10d499848eb88c2092c12781c524d923a6313861508e22a7441d80c71e0a08d4083814891cb113c225890291b7174c1af43358496093423283348d77176498d464d8c921904125800f002e092405686cb05a516a62348f42876b0ed435d88da876b0ed4326895087330e64238439f8b52153a1ccd18b0f190e5e4728397073237421cbc39f072e398a472ce83072e376246ac2531ca9215622e885491a31c1c49948558c82194c7a1843d0fb31d548738e0c8f9f192432086cc8e0f265c37589788daf395473682a11a7d0cd609083348d7723540b988d08c9b05a447a4011946600422e2c64f0c823bf4223870110a916ce2e490f6876b05ac0b688ec86bf18a40cc933686bb23a406888f2843f15b42c24139826e003c00b801d02721aec1ae874f043e1a1c19bc0fb1ad5087e4ab864d06ba1d3c35d83b5027204dc0078021049200741ad833701520d7c07d80ff0b8a1c1c467821f0842063c36b421f8496093c1e283c31e8616cc3a7821f0a5615ec4c147078496003c010824f031e1b5c21083c50b5a0f0a2e2c137049204e435d835d06be007400780ff0a1603ec31080210ca6343a1afcd6906be35b219bc137002e1aec125824f0c9a003c056928d06ba1f3c88181b9066e09243a788cf026e51ac38387d9021a241c48685c512151f6649e89430b8a25023e7c64d026e003c00b80ad04921aec1ae824b049e4a3409b900b28d61c1c3a88941021a242a383cd8506be3602326c3b50d76193236bc00f003a03ec86e80fe86bb0d7432086530ea50d7600e800f0d76005c09b81391aee03ec34390e11c3a1b5c1ae845f28d6362438383e712762412383c901021a24da1aec01d001e005c34382491bda3874126824f085a087c6d1835d12ad1b5e00e800f002e1a1c87082491bda3874125824d049e1184946842d043e368c1ae894b07e2235235dc3b50c82194c1fb87551c1a0ed41fb90e6876b248c1da84959d2e37fa1dac923026e0e5402d41398fb2248c19b86bb019a034406380210ca6093c09c893f11d6188428587070c1a0ffc8f385788273031c24a83370d7603340688137076a22fc09c83ff1b06043436b4139917e118c063824b002e008412783c5078636143b78139021a072c68988e50f9e24221dacdff08c6005c00e8135047a190412483b525ca1c647ac88e691ef06646bf433788be092c1268729066d23c694488ef8bde3fea46cc9e508e9234e2198f0a8daf239438389088d7712543ec89170d760fdc1ff83fb1256234c49684310dae3dcc47f92231e0a2a04a1e89308daf12543ec89170d760fec496846307ee24ac21883ff11a6249c226846d107e1f8436b92391262174c11e8195027e07ba36bc927026e23fca3588908d7737fc24ac933092a1b5c35d824d049e236421648e79c120bd617a8de491b3033406880c711b24d0c47c4707801e008438348d991e623642228441129e0f944b346bb892a193c32086bb0e0604dc0078017015602b41e786c928891c1e3108f188daf04dc09d846108be51ac6c14495879e092c383849509921f6447380cd0496093c94688e5049206540dc88f70c521b5c1c481f30c991b5e066843d11de113c36b8232892b1f6438388e7019a092447693fb015223c424a81f3037207ec47b85d11bd20d746cd4495879e092c1278494a823064410353fb8fb21c1c47383cf0c991c1e1e780c723be1c1c873c9570ea2260a3e7c24b049e18843e7822903e610841e14707818e477c32086530eb2193c125824f049237b417a8e430e0e18843e78229084204fc1e181f31a411f6674b87d8a1c3115c2208f428fb304dc1ca8dff00b7092c6f782491bca092c7e5829d001e005c1508d1121ce0e4c05780ab21c643846de8e05098607fc7018e0100b6164c6c986690fb13a5e12582491d2e) (ReplayFast.packedGroup 6 0x3a5c723891290ef21dc4214f8b9f1623ea723d4a51c8d3e2e4c28f8b11c1402e0cd893a9f77187c2238f7d11ae089a723c8cd1c8e3eec7fd897a9f7715747b1c79b1331391e2e085ef1ec6391c4704faf8ea2416a723ce47130a3e2e23f84850c3205ac84493d09ec717bc2e08e471d2e244c47d861f0f7e2614470819507e211d441f87e103da058c0b692bf12b13d1e1a683f923cd149625a85b905c61bb42b985750e725234292849d066d3d0e30393d49e2f18644c24e9ba31a394274bce9b130a3a5c2e3898a9d2f3a5c3198f098c12181c780d3530f2240a274fc76f0b793a6e74d898b1d2e120474f4ef1820e3c2a76bc0a5028d3a7e25a8e2a9d3718a474d8e97130a11fc2428481090638ac71187af106e13b443988691c6a16643b985829d37183c3198e978bde23842f4898b0b8218a46fb88790ffe2a04723c79f12d537de24284810332166a2c5c43d1fc916262c485fd0b15373e13386c505b1362e17e83769ad701dc51f4d1385ca108c1a9830d1e82011c00e495f92be339a686d0651f3533ee228881a991b45b492a93f6974f12a43ad4b4588be4232596c44701da3d02583c3dd07c20f5c5394a8f9c3a36541c78581223e384253ac06b1119008e6c58022948b05ec3e34981808613ec84a418b808a4b8c0c549798c9a08f24b8c50b0c420cdc4b4d28b0c1925162209364927b332c87c4939884e3d1a36dc6db127229140b98a8e927305a40b68b068db72b9c53a816b18c91b6636c86da92471d34303860b0a7a44b247cc143276d0af615e8c8c801f003c68948d7801e4caa425c00f1095234600793029197003c6e748ad801e4dea44dc00f2739215600793388fb3003c9bb47cf801e3e2a3e3c00f174d178e00785e2800b003c0024713801e22b2388c00f1d351c3e007889a8e0f003c49e4703801e2cb223bc00f08ed19560078b448ca7003c97f464f801e3eea326c00f0e1d19260078e468c83003c84545f7801e24e22e2c00f25e916a600792f08ae3003c8bc4525801e1c4224ac00f25cd06c600781b0876b003c9c9435d801e418219bc00f201d049e0078126866b003c96f4277801e37da138c00f238509760078712849f003c91e424d801e4912125c00f23650926007919e8273003c686405b801e33ea012c00f0ca900760078024802f0c1413b400f802e0074007839500b6092c00b829d0c92277c12486410da2130c3e78739026e379409c8e091c1613ec2b88e0081b31cb43988e9e801f007442a800f002e0a74207400f801e007624a8016801f005c14e824b0c92277c12780d90492093477f800f003a097407d86410da204e427d853b1c1235ac2fb852506ba27d212ec0170c92190406c829d04961b44052824f07f221541e7814f018e23e44b4833713020cd454e424f81b21904329824f049211140c193108497005c12582491f95036642a896901b204e600b824b049237946f782a11a2103662358017053a10241ca805b002e0a7432486410496092405286d11f9500ce279907a802f005ca528017076a215401980d904e216a422288cb0272102c46b8dfe81b3111c2d4403390aa25a2010c6c92495005e320864f049a0ed4124892304e2171433480170f361c0c01080ef0f8d00861da8271002e187c00780211e31005e12683b50492248c13885c50cd2193c32080330e064aa400b403384e2248c1da8e09049a09242e28669006603bc326801711a100ce70482491bca248c1da82710b8a04dc1098d6b0bee00cc12e852301b1193612682490b8a19a4320800f01de234436484a31c02147c4bc45f784920bd200bd445049a09242e2866910aa193c320800f002e00742fb840b088a25745108795243917de2e2824904960b4c0538649002e093c231864d079a1dbc2fb84c11b9a25c2326c0170042202c0e545c58e0e187c32786410042194c3cd864d0b8a1c0c70488d111d64d1a3e3c8d11c111c1e3e3870728d6092c38c93b912891f1e42a87a284e3190449183b50ca609c43ec47538c3e45d21dac85512d21f1c1da80030ea51f1e3e387a29d0710d430a85cd2979398e3b18e0e9bdb17947d84d6f888a28824c0c6150c322602011c0231add3766077862102464c826e8c0ef2685362e01190749b130fac80f4d859de2065c9b34d838886215a6c0c5ef0c6509c622282709aff099c38b4d7783c2077468c4d6d84da4c021dfc3bd076e10b2089c3bf0eee383a05bc059016e044a6adc35323f1344e01f8ed7004a05642dd4d0f80e243c22b8c51f0ae21cb484d437f86fe43fa665c00d0012073a646c041220d0eae1d883ab02c12f2e6ad8f6326f12da6876853a948f0f9c48b4a37886a20ec41e8f050fd63bd40ed8218874710c41d14a338c424c12479c45311e527962189272932f1864938499182e643ba24bc039092d0e6e127839a9313119c9f5498388ae47324b3c2c1209d258621492e092af1bdc96e4951853a362a4a7c451264d252e228917687470f441d14943a5e644da4a0c46716d10676226819c9133061444c493fa4d6291a44dc445113524f63888a36927710c4921493988c64bea49bc3e122c124ce1f093448637114418d49318cd63232497c4051e0124b61aa874c925715842b28bca924f0b9496a49179f5e18ba084c0f102112446210929084e310141384669888e45ca02ac66900a9)))) (q (q (ReplayFast.packedGroup 6 0x3d2a919c60d0e9615e2911c3dd1ae5487616e810d089a0f444a79362a3cb11a40d891cd888e526a49ac9351ebd470e31090a5233f05ec8c8c50b20be476c30651738e5225048c350f78d6a0fac3c74f259faa48c2476c5b1056219c49ba46878306082a099c18101e63f42095cf2522ee2a9c8b98cc1232204cc87b8b9307e2113c285905f0e5215243ae88c100d61a8c083812b0982361464f88ed0a160fc423a883f0d0628cc67785df22f61e343da8c7d0d6a1d3c34383f717bd43de7b981329f37508c67741339882467c2268aa707e223b40998b93233e310451e810d08ea20ec40e8aa71b0a327c8c8850b1e4a18743068c41147a04cc5c9810d233e113487b870b21e20c9460b82db01f24c946c18f8f02b23e6a87bc8c112fe43da099d19f188246440998f2491db2c7c4768cee826711345538133163e46ce21a8473107a1fac9e88ceea33f45cc6605191947a3394792879b0aba33da6c2c44f1b0945e64928b1f117e1efc7dd8c1701a2067437591778f3633da8b9c79f1e49458630e850b263241aa389c61d0e5242644ab8712a26f058400e413388d2142c30e8969220628cc1da40b7826602da003c133000d1e9609987a48f4f04cc3d35107a2ae46a47c7421f8a162094306848f043d440e2fa8ffaa1ef007c2bc4f63a2621eac7a74f2599ea3c9451e904f21ee3d8a880c513279143de6608aa707e2179423487610eba000c63e87b50ea233ba878c44d05ba4b0495750ef889a21f2876c7571c75439e7b98c40a1bf184467750dd8c2a2c7a792ccf5209e28f486f8b9319821e8c2278627154e238460b82e52236041c11a8f051076484486e8c7d08e20f6c7928c9e91c3113c313887d0ab620ec4708ce4a1c3041c9fe50df947a2e4c6608c410c4e113c9b68f05107621f460b86ef21bb10d458f90c59dfa42862ad8ce4827704ec93b504fa09e33d284dcf631479403e15f900ea0eb1794917504f947a1e747b1500f8be638127c5c2411e71122e142848b020e4ac27b1c56519ed3c5e2f28e7a9d2f13cc2a74e1f8d6a478c1f591e49a273ce453f8982824f431411e81a9024d25e62308979017608fa4ccc2711a25261622b83fb090d22964528fb292b352ac37580d52572106c9bf93f2922720ec470cf0525264ff246ecc9b1bc912163e39498826704cc78b88e1090904ce78b8485026611a446e44859e2e261448984850aca2564001899892273a5c099c13312252446231876f0f91120e3b78f38826704cc78b86150906244478b49938cde232a46ed23511b9121609984851f5d262e21a81a30c524f3a4bfc4630ece1e624bdc44f153925de2b9933292d71dbc4c44925889a4f02099c9250266264a4b1c6210a164f7c519860d0232047c2ba801c928f142c9ef860d146615d419b409d813a36ac048801c82672444099493581c603d400e49118bae261246ec5e511b923ee0248ff091c317342eb897e91bb175c46e4133924a04cc4c944818ede238456a4133826618444c241338266120c48987bf11f6120c48984811c5612d401548fb890216ac70148e18a8216fa099c1331315233600187a2906f4f1419b460388d21dbc30147c98f321c643d1463593121e8a241c4850906189c31a46578aea06f40bf90a088ff058c70f413391f604cc23f8925119a25ec2ad89928b0706ac0da87c688ff20dc23f8583030205ec4898115117d160e489865701ce036c2c146579222088a2c1c641275511fe0998f1708fe1844309897688ff3c5c314929f0c52121424187c882672494099896d08fe264a08ac11b022a007223fc62502c623844c24133906e3c5c31281331226261486f86111dfa256449a84371e22258c23f865712d511fea3f845b036104ce78b862508fe12142408985119a18447b18963128e160c3ae8959295a11140c193cb026621ca7b1c485090243722c1c61108fe121424089470eba52b443988670ea2160a4a3c6110c4a18bc4428f0526da417c4a34f17924a264a470c47f090a120c308906082671d3c0994837906e2382723c11b246520de4c28837124a121424089931226189498d888510e2166c6fbc1950f7d25ce13f83a6925305b44944837924a121424186291bee21d441b8611132524963cf892512d524a63a88588924b403c4bd89250b823fea492c92512e63d8c7238563250e2332492c925032a12142408ffb12523e2c2f589131316113c314909b04652a3e8c786ca925325cc7b194a50ac62332015c8bf0a8e00aa492c929090a249447d89851f5e2562492c92912e63d8c359879b1c8e3e2c54783cf07ba0fbc23f848112c624941a684c923ce0a3444b8e2b1c421d147164a8f8f7e24a47c589731ec61acc723847f090a23ec4898985086a3c5c2278399249e20f43f588670432160c0b1874f151e3fec82783f90ec6258a494c7bf12e6187477e8913089e24d4219892912b2437c22292bf11c228840b183f120ea2332494cefd126a10cc7b189730d661efc489844f07ce24a43c78751130924a677e8e47117a21146b992af251224a286ec1a3259a426e0c6859aa11b0124787508b8d3e1d6a844d47f08d206c2807d00f1ec527fe250849f001227fa83ac07b26954186880858492e7391c4b9504f8bd6262a7bec61f088e3df4070822701e6407e2348854a01f391c2aa89729d2f11a494888cc9c8f) (q (ReplayFast.packedGroup 6 0x142c38c880b27fa152425e84bf1f6a263c9d6853b1377447c187498f92ae262423388ad263a1b1486c431d9c82097c18e86f38e32309a18ece41131e097a171c62b2145097e72086f304be44042e082e30639097e12f86f31c82202c38c875703ea26ec25a854f020e0b8c2e085ed0816200c70e855b170a222c80e42e38e324d4c289860b096a3bbc2a7902905c61d943b588ad00ce09c43619085026926ee4058757137602042b08c229377202c38c82e51312119c3b2876b263a1c1c13882670d8a4bea379ce410c56202c38c825f0c4607d445f846925ca04a43ae87650ed61c1c2d78c490de60c749738a2f137620f431792dd0aa618047ec89bf20b62822624c6c3047a16b4127849d09fd1bce720880b130e1bca611cc491e46308c238883d0fd64bfa379c62b0bf21bcc60e52ff999a2c2c47f8c68a5f70c3c898867e8db702d46cd85610db54bd6313862ea5e3113471e52e78fd6271451d92e1a846283a96fc541223926ee4438889111e1fac341884525ba4b7c4dd9423140d4b7e96f94232456281296fd17b136d4b7650f89c124562852960c3371afd49b62b99276a4bf142c2a490991195482e0dc8e9ea14717e405a831d133a366a6bfd26d01ca00724d3d0a30a9526764ce89c1134e05a45054c218a0a140433784a692130b944844b57889e38f212fcc21130e097c2238e411afe1c645ab8003220349d44ee8627220218ba5abc5c116ae0c72880c88f108a289c2278e3d141d264e25a935300fa264c2824a7194e24c92623c6c90f221cf2610c25f1c82202c00187571006102c7ec8e1c928f18844a34c1d8816200c70a4b078e323fd2538c62101f2497a24ac35723f1070e0e18494900729c4623425f888e097c2e092d51dfa2c1c4c38d7f0e32200c5abc4b522012c1e12f85d712bf1794551425f888e257c12f8e411afe3bf45be8b071016000c5ab8627111618bc086888f108a482a5abc55b07ce2d5a583cb7d1016000c5838c1d0c5e156c3138b6e983b2214782936d16f12c1e61083d7183929c65838a70838f071c0df801c84bf257c96092d504be271c5be862f0ab6189c5c252d59dfa4a7a960d2b10eae4074706529f8aca156c6744eff84c63bfa538c3f107ce29c24afc4690c561f24720825f253e1c643b587650e0e18ac2ad935d12bd4ac631588cca55343549444c47960e29f41f68c46a03b4074630529f8dea1bec456873725c92ebe1f08baea52717944d2528d8bae28ea945c5d70bca269a944c34d079949de37f86f7004949b6936801ca4eb184451d527385ca0c2a92ac0e124a949c688c85b8a4db3fb4817525581e6093a040c5610101492e30480c48e9b15cc3a65245a23216fa2a8c5510b71490e2189456a46b223c4228e3ca2f306dc8bc4c6f8aca31ba605c0e118153bee22386070aea3bec11380f3031d482e6148c1f07a2482a914c429278e3fb290ed19723fa466a8e7d18f13bd46de25f85bc9aff0b94233871b13122b543b2876b263a09c46bf8706a2f306b400e5173897614028a9cfed0859440680d81b705c520de185830f0cd6454a32bc657217d070e19b81c3049e3fb488046578cae20da8b0c5d71975439e22391b699270054004818e954b0afc6498aa4981b303441250c587e237f66fe93d0a1373cdc440504f8bb61d443c74a7787e20f9c53b4f2f802a1302778c43524e9335e4ab8024981703cc00e4bdf8bae302a0d3c1a70fb71f6c003494f8ea205b48e740d181a21bac17d43e980f20fa40f742df8ea205b416f48e186860f5ca0e4891a14e1d2621f91f70e270b948b943b987721d249f3412788ca473409342b7835208f2095c7130f3604ac660879f0e2504ae51e8891163e0adc60b843b19ee1c4c09588e11882253c5c9844f0e5215743f88ce50bf63bc4460494f947a04ac15b8c170e2633dc4488b1f21ce238621d90c517263be42fd86ee91231c4c3cf812b0e26187c67b88911b0223c466b855519c922466608cf702561c4c9008c7d07ce11d441d881d056e305c21b861f147a310422682dd218a37fc5c9921d021a224464f831f02160ffc13e8d8104e62f7c3698fca8e27413c67a8cc10f4628f415b8c170e263dcc4704713856e305c51e871311c323845c9471398820adc60b812b1e221efc45f8003193e06540838c7d07ba43c49d8893a856f426c3cf909b0f36330467b82b70256426c1728467129e2c7c21a8a3d0aba33947b98b93224e20f43f587291182041c78585fb1102031c3899160929f187c9008447044e31f42168cef02c60f9c3a8834108ea3cbc16f42b7998228f4095909b19ee31048bc8b1f086a43145c9810d089a3c2c89393c10bf620ec41e884119ca3c143f588110c3a08bc4408195018e455c84c86f7027e33bca118c7d056e327c231833524510ade4a783dd05b63cd45ef86b5056d45e677e855d19c943168bc8ce511de158c66b50a18872086a84dd09b0f3a33d484d8cc1218a4e1c5c98627089e0b9488d8107046a3c1441d90a128962c7a850ca3d124e4282862ccf5147a330462092351726189c8628b1f086a1bba862ca3d218a33d291ec6911f6148d691a8ce51dfa2c7c21a8cf5213631042268473107a1fac0018cef284631f291acc41147a48d44928b1ea46b4794095509ba13633d27cdc7eb1f35424631e9090a2a34544a0c4f4b887e) (ReplayFast.packedGroup 6 0x10fc01480fd13d611f448c86d3231e277c25a86cd0ce21c44337866d0dae06f477e8c270962209407b879100ba181c08285be837b19b433880290da60f3c07e92752516097c21f8fd9229a220c02e865702c62774313862f110a222478287e1037a065480d810724a6114c22a89fc837b08cc0f68455133d06260ca8482812b4bac8a940519ee21a02014c25f087e46fc171868f04be10fc9ae8479060200a412f868f05c63bf4261829d01fa11e4203840100a2042c00f933d184e12d40c490d70f220252028c25f0802101c77e823d037a0cdc07b8265093602d4028468f80524f7c17144b19dfa03f424ec99d016a1a3a171d3630052097c07e840708023bf4171402984be10fc8df802881432734a1189ae812b26747078d991b1e12c46c84029a6c6028412f843f00520b1c04a805f14c1025601487cf04be100420380a1093a406c04a825f01fa3dfc97190a50db512767dc93468053097c05080fd087e00a4514849d00d20aec530449d880e100499e9311096a11e414e843f13321b1c36092ff0b7e3fd43c88df9133a368467f8d992222359a014c02909391b6e4ce8d928d1f3f646d1402984be10fc07e829d0142101c20087cf145212d426181751f0e1e4470792d5200a1b6c4ce8cff1b32359c34780291f6d1f3e12f8407014240ac085849da03628a2050d23904be116c21f847d1a62097c22d849d04be10fc698845b047a06f49e380a10f9e099498b845b0dce28a421682d30d8e453c9ec4fb7816a267467f8fd31b31028612f845b047a06f4914842b05d210043738fb7014228a27dbc26504be116c169918f14521b1c456932a84c312d41304fb58936140a7a9d179291d2f467f6830a974319cc1c84a619f6a400c18549998a0644b416942618bda098238bc40705ad1c4e4ab82e505122b544a0428985ca3d4ca2e828923fa0d72148c28f085a0d54148899881fb097c07e845905ca10fca1e879d1ff2417c39487130eca1dac8c3908f27120aec38b927324ee10b49ec913f001a3eb4113860926a628a24cdcb610ea22e32495c3770615224e3b789828753442490583a88e2319aca1246ed885605847f642618a0a1404337852c81fb097c3ce80fd1f6e1bb412f871104c2017c21f92b7013e3f6c8019359061640c48c142619f6e1c4402f80fd04be10fc31588f901565244085803f061e0c2c22d899b08560ba423e83910ce622b4130853e8ebf15cc92f471184be10fc9a2825f08f203f47db892b0dda12d4083873f01761d7c5308919087e224c8c784f70d9a277c338830d253e309c07b88250f221c4430391ed0b7d1d7e25a92b70bda042c282807d22f21d7a530c73f0aca2f445d08a611dfa03dc2f28acb0e221854a008b30925747c491c892a9f6f1bb425a80fd1f6e17b44f0901b00c24edc983501b896a4cc26fac6070b7d1d7e27b866f0a5a1d7a449c4b50a0a01f48c788929337116c95b9239081a11f2495d10921aa01a480d46ed84be03f43768df501fa1bb40bc825f0f3a1b4c48c892a82f343540bc46ed84be10fc07e89e101664c1c01e80af00260184032875b20f61bb44cd94409beb37d495b80b2a6c7097c9aec43f26894d1e056806526614c5e132931681fb097c21f80fd268b117423e53439ede3cd299cc54b1f0e1202998c54f1f0e410a971c4b520f5356e280850500921b1c25341bf837e356a7dbc54f0a961e44822431d85ae0c7416741c382da368a07ec25f0f3a4b8c12f84070c5603f42fc8479087e070c180c09501420b1c24e90031fb60c2a0e1c25f080e18ac07e85f9096a4b8c0e1847908020fec21f873f26624cf46fc9003184e01a43c885bf0c0e4c0c18082fd104a3edc3a282d2a6631cfc203862b0bf212d423c843f047a06f424e85ad04ca012428186c10d8e4cc4186842d27b24cde325903ca663100421582e9265700943a6c7570e99070e20084071df611e41fd84b51fea08f40e1925501421cfa7fad33d262216fc85287911fe94b8e12f84070c5603f42fc8401087e4c1c4f080a109e64b8c9ef854b0a265102971cefb25ab153c83d8227200a410e3c885be81fb03f43ce825e8db740ac9f292e2893b08f40de833681fb097c203840125aa1b6c23c83fb093a03f499e8aa9896a1d7c3c885bc81fb097c20083fb087e278404a80a101fa15d47f6930281fb278405093070c564f7c311904301f9127621f90bf047a06f424e80a1058e48a412780bb0615127685f843f0e7e02ec388807d04ca03dc24e46db8c561b6c2f2856515514b5612f879d25a9070e11e81bd03850c46a168310a5c74b8c0e453278aca33a2793d2771e4d47f6a2780249a6342fc12f47a98f5234c40f481e71a011276024849d22a9430e31c90c29a0f34dc0f08d06a2ab455418748058c262a6a149cf7123e2465c14991fd10094c668d48f8ca36f400c03391b6a623007c085818ea60b0c4433b830aa607516421652ff8ae651649cb802497a315942ad8bd0a5f710e458152e7868605a4a3b4f2788863c9a96ed3f906b94b2630392c8a203112c22689fc927f1a8c34b85048cf3127c33c893e98931e4462450d98c024e32851c723119649dc97b50858bae2c6a12fd2b104bd40a62b2855b162131264ab88ac9847175c48b4afb8ede0f224c7c6150c222bea18ec6710d95097e720825f0de60c74720825f0dfa))) (q (ReplayFast.packedGroup 6 0x1e49f149d3865e274a512c45d09152876317819b110a21c48694a1388ce4e2c17284432236464c08b824b24ba1f524e9c64325c919361318443259e0b9c231834d272e09bc13683350c9a4b94954823a937f09545bc491b83c2245e315900e8e270bac4f74669869a0fdc131838927e245f232ec0ed07ee098c79a8f6f05ce194c046828b235d15462ac8a4089633e5c11e43818ab233da19ec12107024ea2196c11f0e25095622a93ae83c3095454d8a25065a095433484b107e20784014833c83cf10cc2188bea83c319748ad8255065a19a40f0812f0cba18ac3d184b107e226243b2876b03ce0cf6698833c8963112c2278b66867b11c441d8f05192a4a6c5c2432d84aa04bc65941e183c20cb412a833d137e19741f8891b20523dcc38e8ab502ea189c08388d8867b095419681e10cba07647b986150052274c59d87f1089650f45b341e1825e0cb401482550cba28745fb8af90c2a48943f588871ee60cf45b741d9886a1854313844f03c218bc48b81d90fe90cb6196862b025e1e8a196c12f0cba0cb42a8433d8c4e44e2196c9890ed61c6c4b5846705ca4c7419684b0825f095454d865d1ee609545c2833d0f3a0954674856504aa197409792931cf650f4509433d8cba2a5422c8487024a053419e907920bd2a5612a8b850bca09540fa8e7b0cba50f464a4a378dd63312134c26905b128967b9865c84ab19747b98254942310cca55841b1f71259e053814e8e27023c0a6425584aa1c4c4d582550e2619742a9855912ce2a52476c7511c851c4e12a87130ab626b2389c65d04aa154c8218a9684ab156c389825513b91c4e2ad82550052184c32e8559142223b4014861312d63c5c3894a118ab21e7452048ed8c4e27e44768a248e27189c508844f0e2527be22f8fe491db113c476471393de23b450842558cba1c4c33482551702262438d875d0aa6049419e80031fc609f45b283a316a9095612a871316f122864b587a28e27184c31391390e2619a431388851e0a3ecc87347138e26189c309865d22721c6c22786270c2622147828235020e4bf4001844f0c4e40946f647138c4e095432e896b11422214782871283cf09c459641e1886a079c51b924f0fd2078499f41e79dee10d451b81e7249d259e3948fe2925750cc56748a18c4e184c89c455188ce406a196c2e511423bfc37a88ad1311099601e80b084ab0cb4334865d08b2121c31582550802049482f8729067a1dac7f19051226617e42a842558cba0cb44b3866908b209943828487081a1d5c092905f0e520cf412a88ad1fc60aec16182c10cfe44c40a24669a87a1972132c44105ca03b449589090cd2012c7e8815704ca063a4b3c65d08b20cb424381250e3a421c0ba814d0672259c8524fe3824a05d2495c0ed1255176631385d8865b3f8c19690fb8ab22e5a196cfe3065a42d62ac8b22865b3f8c32e90b5065a184c2f28e7b21cf1564651432d8c4e184c84785e50c5e221c3f592b917e62b542418893087a0cb41df50b5a3761972847c6272565410e092871d02e92e062a98559024a1ca40ba8b809fc719747f184592037049438e923b1feb052c0a6803d02053f8e22c82e524193f6e23d842c9fa71bac5914fb9a57203549ee45d98bb243ea025c44101da19a40258fd093e7154c2ad89f28f9f334ca118c688e2b065c50d4681865e3bbc974465d8f9e19747dc9327146919763e78c3916fa1a04a4f87cf170a1f3c54d85e50f9e3ee46748e7b2802197408381950abe325438a8ccc8f9f15642ad87cf1f7229023e7c5590f9e3ee462247cf9f7215642a986130d02527c66e8aad172e179422a87ce9f731e743404fb7832a500a77dc6fb25ed37e6046814c9be31bac5354da18dd62d0a6c8c72326e5359e2f285e123b126ae2ac855b135534c62198c0883b3076485a4b059622157c58242df87e20b7a4c5c453131512160068484927b07e449e40558542015200bc677002d28de30a8a3686c300e41b0438388724b9a1b8c38306e1120630584808d0f100c3434c25888646f25a6c40521cd2b1e2e1937c9253177c494458b88ae162a530c3b7290928a621892fa9433187c6c049fd805204aa4a8c4ef1fc523e602f88f88ccb0b948a444978cca125a495d08f05ca116421f892a862f0c5c4a849db889e4f3a47ac3e111e9267e0ea8ac6933b11342258c24933311345a74995889a113c5a648ed886637b2441c615086a245a340c62b12221a023e7c7f524a60654083901a8e2b12d499c47139f66322a127c24f04791b6e2198d728d43052c0a7811f01611a3e22281870445145611f842924964c82177c51505dd1a0695884b08caf0a7447644b18816200c6ff42c79ee23e0c38a854e85230b1c33f425f9c2e386c9e98df081670b94148402984be1e7401440a181422752014c25f005202cc4ca825f00521d2405940fda6061832059c25f0052116417280fd087e3dec9ad8729287a4a2c8c3871324ea02cc24ec559146901467b880510b710c0634c85b685c71dec772402984be1e7412f845d087e11f4014825f01fa100c3ab8fd91c1906f6149910920da0ec42df40b39356286473d89da805300a4059910901fa097c90e8ad50ede1a849b990431e721d5c77d849c8167097c22e802901fa10fc94589eb08fa06f40598e0507263f2ca48805f00c2406a0dec25f08ba) (q (ReplayFast.packedGroup 6 0x422521ce3918810bc623493c70f7e332c98088bf088a52cc17893708c0702640a741c588d2424c56a86030ede071494483f721a911de78e91df01ce036c23b45258a4a39d460f491d8c2230fa292ce750a4a283a481c61515e5149673a852513fa240c8f28d89111e211423a83f114f5240e312844d0b9a494457945259cea11ac315902721fa20ec421887110f6149423489870f7e1f2409581950eba18942e6940d1c71149673a852508d6409c87e884310f618ac6c4812b0f460784379862124c5149673a846b0c56240c3d1846b204e43f4421887b0a4a2bcc2ad85610c2a3be494c8be917d61bcc09545258b8217342f0812b036614945738be9123a3be2481ce7508d618ac3d184690e321efc3e494891206246c1f885e520d640e470a49039486240c53250b38f22309a4d9c68d24a23ec421989b29e2b17340954a998aca156c54c4f078b9a494273bc56516452a563088a949ceb11ac9584e718c222a8a72fc43314d536265638c7896d303c437e8b6902110bc61d682f108590d961b2836704a2058c16c8d89042139768e88e490e0a394a72bcf071501392e78a883328d139262208c9a9ad3113c6b44d63812e07fc89b4d2f835650fa694d1b1185f453c0a349638c42258a157c75d286e33c2151c2a31a52397c1548e4a855b363c617406980d2153a153d0b30a05074e006800903a50a8e15382a3055e34ba153ce770542358a14fce57054e0ab414f8e74854f39741538e489caf3aec72b82a31ce1363e26c84e309ca352a67fce371a3a07946cf41df9b36363c0ef8cfe967f2cfc8a98b5ca453026c047801ca44f05547f05223a5a20f0a8b6c1d522d9485634c854e8b2316442cb81ec8b7f12d42df860b0ae6232c9a951fd885210ac1ff83c2a2e7022c2f69172a3df082c10380a50be147b60da81ab049547668bc85be864f028c19351c98f76413a320c0a5029d11de3208607047a08ec213811b022a11dc0b0506f840e028c83751bd8ade171c2cc51a58e3a25f28c7c117247546369fc85e28f7b17e460e46f982d207b43de89d28d2f0fd41a686f90d9a498434b8982a307049436e4f1381463c4a8afc43b23dd1ef63de87dc9f9b053c6fc85e29f6718641a690cd0716058c3a78fcc9e373ecc4528f1b0fee1dd48af516d8ba62a928afc823070534362858d0d0a71454e1298b2e9e1326448d28f0891cb174447241a782ce069a899d22324823c52888c125281120d61f3883491b70fc446d496381de142c4b192589c8f10cc72348aba266025c888418d9c260634455412d814a04b2667c3f9199d04861728120a29f047c00e513f8372523a89cc1250c7d44ce94893ab085206a40d78641049646c2888d3ab024606a40d7824b02893bc630d8ef09ad310d46b44f618ec60f7c0d18e131ec225ca784c43928713bce8ae918d1321119678488b483430ba40d0433d880a3bca090d3a9244e119409081a9035e0cf412590a4a1e70f44a2950e7850a36ac33283ff21cd43ae045801c999f0d3466750e7823a045c9f7801c86830d0499150d38be2082a6c8c4631f3a44346c88798908f20ac42350a581460512843c4330dd6485440a883d07ce35ca83cc17d030a00724bbc8ad12ed419e13184052685418617391b0a08717b4a01502987ba262a80dc56f0b8e3eba41ac3ef1751091e3c785950f110916122824710693f964c8918d22bd3f8e136801c9f73092c879814e9edf0fbc2374f17907a3c2643389909dff23ac2f48f089c8f472493286da8a4f031c2934df9823e37e26f8ca750a9936262e090ea87b311341ec846c82ff111495f817f0f8e08a26b4d42307c6419a149caab0f360a4a508c44d07a20d0c94e86da91db1d748bd47db88b204949dd41a58fb60692347c3350f3118161a683908b1f047439492c486e70dcca0c451d9b2615f470245199b122952149caab0f3e2a6c5568a8b15560a4c6b48aad153614743828a6b1be22844526851914a61a3c53d875711da2a8a28cca11149a187c2279433107621147828555152e23ac3198aa3154e185c2b78629046a181408385090a32152c2758e268a3b1474a538a528a3b2a6c5569189149a10d430d844f08e620f43f5821b0a3a148c10c8163018e21043db883b1e0a118c7238a630d6a0fbc399870b15aa1e64553875d0c520e64119858f0f5d391e8c48a4d1e2e3dba149caad1c8e0a4ca528a5285272ab45458a8508962a6c1498a6b1be2284443e8a4d1076187c78292cd154e15544758a9685272ab45458e47150a112c8c48a4d086a3bfc239883b1e0a4b345538a9b2312293430d8a8b086a2a142258473107a1fac10c81630436031c1498f6f94f63ca6a118aa285272a2c54283dd14de3c5c5318293081e4e0278bc44304c63cd41a58ba1a2aa10ac5d04effa376391e54d8d698aba26b25b2c44712110e7e394905f0c6604941cf49d396ca45b23dec5fd0f790bc64e982f09a632f1c2fe8e7a8d1f1efc72388bf03761f1c347811498ab10cc9af4a2587f62892586cc5515d205b45864c5582d205ac6354a958bca2a525e3c4530ec6064a5b3cb670fd12e060228bc696df148428e906096cf21c479445ff8fd217fc3f64b6582d24fd22ffc8690bfd2d2e28c8c549677094c6b44b2d8c4a4e12383c27712fe1f2439e876d0e221c1a55ac3f716952a5694b862e80f3) (ReplayFast.packedGroup 6 0x219c11586690d2e2ccc1f98eb4845731bc59688870fd62e341fa834d08ba246c21e858d168645ac55f862110ae143405e87e71a2502f611593710c9602f23f3c34d0ece09049a8860c8ebf173c3128c6f171a28745b6471f96f21bc412a465d87022a5402d871f0ebe2a2c32e844d0c4a17349288a4c8cbb2a2c529858d057e2a8c3088ac7151a491c44789ad0346211454284750cba0fbc531475f8ebe424c3f3825904a91f9e2e78625089a494455f475fa126263c4df471f87022a5402d871f0ebe1c7c22a8a8b1546189430885c31cbe3ec23afc455252a3c14442883b04aa2b1c37890ef18211c7e5298c6f165a223c42291d316f1161e0b184550c4a163412a81990bfa4cd40c983cf0eba443453f8f9c87034ac43ce8a9500b64ac40c4838120622e4c48d875f21ba27f407884550fce494c083814a870306241c0805b152a4ac40c48b930e3e339460b812b0ebe437422a8627163e161c348862e8e3f016c95881890e3e2e4a3afd1d102551c7e48d871f182e1d7c3f3c62b15491d7e30a86270c5e221c3f58aa722d633ba38fc12b23a22c7a38ad22d257116fe0a6814b0116178a2d2c5d70bc233422c3c8870fd62214782843b17360864063891c83134ac481881888907159467943138abe28ba0f5ce77138906260f5818925621e7454a81e108aa189c1898d6727be041c11a8f05110a4e344af431383c2474412c84550c56494c3fa8107032a23049ef84830bf2161c07883132145161e2c38aad0abe2a5a2c3c62704b218bc44387eb1cf632645fa916b15ed06269588a9500b606221bcc50b20d649fc25e824d20e50b6e3c8920e8313117401481e1087a142c0c486211ebe089c306847d06f243048cd8c270b4a359c702418983c2115412c82db1ace161c0c487f485b7142c01493df05b6041c78085c124a5161e22a8a8d0fea1c544d641eba56240c40f54349812e43aa194c5ed12920294320814d0647235c10742db8c0e1d7a0f5d2b1152a016c3ce9169172e294c19181e11126293c22e91d11e7610f45a18b8d01e205ac2af8b8327be309c083870b0e3e428c31e8765258625dc2df82db0e9e06541a4862f0c02161c432886f103a1f9c3f981eb03da394403983cf07e6104c599832904c64f6a1a4c2db02d622144438889103a1fac43387e11ca20d240f581ed0826123c03983cf07e60ca417f93db1665224e0f091d1157d0c8e5cb81e123a22afc52981e1171a45ac3f4881d0abe2e0c9ef8c27020e1c2c80c832308a209f44498b6ca2d32e5c2b289dca2a711343098433247944de2eb85e1198d44562f685531705206e16e881a9ba318846e880ef263144162eb8c10a15f02ec00e502f81e219040844fcd81463f3279dc6150c222ada698c61119e531be3088b8c98a30dbc88a4c4b81e20c3a623c4550c4e49425d5c5d719e52bd6083819520852b963fd8f05104220ec79d4ae38bae2c62130c0a504c2309a3afc50b27be12d43068af50ebd2b060788640952b200460f491d82c624724f1c34d088a060c8ef858320dd25262f689489003200481892b0923b100c21e8233046a0654083820720de022c04b842b205e4c020d3c43b1736032c10c8031034d200660f805b100229bc4f1891b169e474448e4a058f4a441248ec5e50c4e247431788870fd639ec5708c3f1852394420993af0fea062462049e38f3a01e248bc1990bca34c2400c05b185a29bc5a78627152a30fa37ec4330c22408217fc2ff05fa14ea292c61524621fac4438e3880b7149402d86fd293e30b237ecae500b601e650185651889016ea52805b0a4a01e437e80291002281c51e8f4b13c63c443df879d140a0654506859d8b9a1672400c6fd00f2016c29291e513fa2b946308f4b1e2222fc08389170c2a15946288bab06371d8c18d91e88dfb016c507807900b6149457286fd10024adc0958af30aca18948b48bf0922f2bc45718ac10b9a245a37ecae500b6149463089450df92b9602d85251df11bf62ad8c6e80f3016c507805b14f6016c81c879d1896016c292909313fa173c48d8ae526f21efc44481950fc201e45d286fd1003159462f46fd8f7e11a437e8761188e2002849cefd1235312e02d8a0f00b629ec02d8c4b207315946404c4ba072149402d84690f3a2f9c57285e5245e189462d923918b2200c62550399236251402d852518c13be63ce8c609c2b2bcc9178bf2950f34ac87282b080b7016c2348f492561245e35a891680b7529402d459d8d6a20ca02dc59d00b520ce3b183df12e620cc3c649178ec60f7c18d91c08b3b00a448b458b8c4a0afc12c862f110e219c7958aa285e30f7c8d0412f83361d8c2ce405b950e0bc44d688bf0f7e04a402d812f032a27ec4e28a1b0bca10ec1f08f5b14750bc600182f10aca2ab2178ca87000622fc3df812900b604bc73b84690aca179460d8ca319e60f84625405b887a0d341fa858b00b64bbc19792e912fe42ba097c8bf025211a49e3843d025e194c70a83f505e12a1e29289170f7e11a43158a871c0a33ee2d687c8929706544b9431b905620741ef894b063633ea73ac5d7245d385622d8486825f4d940974c4b8876228c7ad4649895241aa292d4a50a49145601f814e890b0f7462541af82464a449d58421035206bc3e384850a2a19226c4c0f124262da2532c12327f9042607886fd2506)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc2e0884703ea275c50a88c70c4e18bc44387eb140128564eb8b02940328045fc942317cd280695c858b195e05cc62b49d7908e07d42e089c70c4e113c317888f108a38f42e08627089e49440198af2938f034c4df89c113562e324e0c0d3157d26fe0198b60908f211c4c785c101a600cc4c186270c5e221c3f589bf1382508c65d49c1806631824dfc8471605260e55888c796a626ac5b848478b82211c463890584b21bf21e6c4630799231e42393fd01a617044638983253226ac5c58b870abe17b45bd48c781a62adc55e8983158e157c55c85ed1565211e2e08847089e189c06992510aa1211e0698033155e2d6479d884727fa2d7a423c847158e157c5ad85ed16a9211e443888f0fd621144408475018e0fbc8528b248dfb10c4810455180662bac56786fd155d064683281908a4b0b4c2044281a73e016a0d2c195108d034e06990890502069451d855b19c50a0606990890f7e06542348987034a04ac140879d253e154451a42818c561f243ae928f10ea222456341a5835e034e48280d3034a4adc65d41a5a94a241451d812b1636149460840d39ee62414a5281d5137e034c608805b163618541f3931e81a722fc083858d00b608b434689f71382231c50083e7089a43bc16e8a9d120e20ec06980cb02ca2074192831f0e164b9456a875d142a24ec14081a4937f3dcca52812b0c4a016c4c185cd04b218ba482c9051ee6016c4d5d4230fd6221c2eb90d91f5d241648292b71606241495b84691ee6016c31587c90eba0f9c23a883f0d0642148bd498387ce271a482d4a5006624144c1812b0c4a170c56388870fd6508c70a49839ee6016ca528f1102562b1c444868315ee11663a88458920b52940198a3d158e221c3f592e1138923361ff92048a1f469c41d445987ae51a2175c34307ae3c22170c1d316523de4081403386b611641c086250b1a016c400803305c231bc287862e80670d6c22c8381057e260c2e688cd00660d6c22c880108aa0bac1c08625057e18bc3fa888f0346211448289e3191643bc5fa490595b243bc58148cd80660d6c22c83810c4a163440089051e2a2332482c9bf0de2241493a48cd86b611644008381006618943178a8d111e289c42290ef13f500ce1ad845907021734019835b057e260c22c880108aa0bac1c0858d0c56494c3fa8107032a068c5ef818315ee10f479c8915237e4424858403386b60afc4c18459070223340194983a7320962466c58d1e2900ce1ad82bf08061164400845505d60e042c6862b24a62a343fa8107138a06540c18f1d0d0e199c01985f085d70d6c22c83810b1a016c40082eb05c24a64287c88f108a2d0c8778b7920620afa175c35b08b20e042e682eb06b61164400845515a618541c0858d057e18ac94c87f5110e06543f589d702c62f7c46642eb86b6116440083810b1a0afc28782eb069a0fe4001858d08aa18544d587f505d606545e392528a1f084c1ad8459070216344d58983110e219c40084550c2a1fd40ca9253020e2b4c31282bf0c5610f42018bdf02c6143c1758c11018e46fc7958ed700061a5c3a7949c97bf100c8f74bc788c60f1c3ae858d1356189492882131306221443881070c4a2fec5fc856f0b3212a42ac875b17ed2b4e1ad8459070218942c6805b15a60b845e3922f13b92f1e1ad845900b62d0a569c61506b611641c0858d10020afc22a8ad3069a0fe45e38bdf1e2a4a643fa8887111e06543f5884513ae43bc0b18a27087a3e2a5efcf2527052f1e30a858d13562a344fd4ad388aa18542c68a991e2a1fd40d18a1a95331854527c5cd15190bae5278c16822f10141a682851b561ec4a43801d022e0bac8a44a7f9982068c6454a4f8c5a2fd250ec405088a0d346d587130f624ecc00e46678422081c2e0866693c70fe44f149bf8c2230424d5c5cd17bd269683c867a9347175c5694983a5322b1c56947b98f72417a4afc1a313b516f682885bd011112be1a687b10e2641e2042c057010a12ba22cd2b108b23d2415f494983f61efa1b0c4971ed60d82154ce6d1a7e0aa4750428f88be0a3c94443138aca0c4a48ec625222204aa15fc2bf12351a9621d93dd1735143e30a922d042d031617581170a1e037c062411da45205340a7811d0bc516f635285bc922f04148d642bf86b602f448b82bf0fce359a48bc35b017a1ca4315900f1c0a309c2fc48938cd24f7a3f3c729184d1d7e31087090e1d19a628592dc8cbb50844434269813209a22c5c43b0c2a08622c3c6c10d8e00921c5c9ab15322692120c6530445064e30a8a4c817b2a541c0865d017a064c02d858714a611541fa834d087a163415f82590fea494c0ca8107122a3ce412081631d8e162c865874f071609ac78683348b0f0fd422b84868a1b2ab42b289ac8327064c05e8381152a016c2c38a5308aa20142c682bf0a19161e05e865d07022a5402d91d114a611542c3462da59a068c78288851c7217f43168bc68b0f163415f82590a1b1fd40d18a84832702f41c08a9500b6294c0c98f05110a08ae5638aa283274b349b689a2817b0e0432e8a9500b6246c2e7843d0b1a08ac22a819904aa17f40c9875d0a1a115c2c38f39130622a403681cb00361f541fa834d087a183c12c93250179143611582550c22245c64c422b8f3a163431585f30b9e10f43af83f518de2e5c5c68b2d110e) (ReplayFast.packedGroup 6 0x17b425a899324be038c42542ab8ac232b2143c245023a04ac563816f050e159465c4287958e287a122c11d000e18840698e41048a05c64538719101605c2122ce41110a21c4782816f023a001c310812b0c4a091445393fd0e3241ac2b68107095208d422487610eba1a2c2cc424582de034c5bc42438de238e20b7c16f023a034c121837907a6189c227828712260912143c627089e0a1c41d8f0505550f4e1bc8b3d158e04ac2b28b410ac21bcc59c4379910a3c145a18627089e0aae11a81070aca4ff460d42458c4e2d5c1224287889e38f4019856517e1090e0b7811d01a627244fb8627089e090c658931a848700cc91a89ec82df05bc313844f286620ec7828235020e18ac9fe87a282df0474003862101a600cc31588a702de1c640b3812b122205c62b9936b06f1059e0b38b8c82df034c08e916882cf2b1c447884502ce11d20b2c3d328a5047600380a1944210944b6817b28fe03bc8d88d2910963742003c0a1000e00cc065cc61016f26ac65d40a1800e2c0a02cc0a300b102060fe8e9480b30ffc6d58285023a0c74392816e800f028404080590c4e001c083844f046a3c1441d813b019600cc71e89ec814301643138007020e234a02cc0d3019601649d280d30102032c02c8101277e277202cc08101a600cc02c81650196034c02c80810c2a00cc05090ef1c662a5202cc0d300b200cc59b8081016e20f43f59423167902de06980331c662cda02cc0cb01021854069803300b20286050883c80b3016406980cb0102001c0838033016e490c82f8b6d0ede247412140a18fd6489405040b7886a18544e680cd244a21f498f87d10fde106c225881905ee2d442b082ab16aa37cc592405981a6032c040803300b202dc2ea4059806601644e640cb800e032c3138107089e08d4782883b024a05c471e8f05110a189c122c033271a2fb20b8c44f21de38f454a40cb8102034c01980cb02e22cdc4d58b3c82e3034c122817113560f9c41e86db1691091606989be848718540b88887168e18ba0b8c7eb28462e320b2cb37166a11340b2416f8eda2d12065c125000d0206003810700662704313844f046a3c1441d8e3d1255001e0b8800702de02044f8855b17ed02060b88007019605bc0808033144e03346b280810ab60a1c62b80a9013e2edc1398b3a82df4ff4003817102de27c42b28bfa82df032c003817102de189c121922f0aca158465593df1e29090e0198a071356287a0b7c00701a605c45bb856513a1032e581800781a6220c003813b0196471430a813b01a600cc98f816787ce2d82065c883000e4ff40654165920e05cc59e40cb8276034c01980b70aca2d0205bc13b0c2a4c7c1f380598aca2d7a003c8830c2a05c4019884d000e016405b89f513da090c4f9871902ea032a05bc171000e21342278883006602dc50740cb9c7228f202cc00702e201644fa855913f101660038171109a220c0198059089e02dea55890702e628c202cca0d12b22822003c171000e00cc4f68883109a113c483817313ed001e0ea8171110621340b3844f0c4e10d430a9021120e11cc0b78165107620f44608f050fd63bd411a888100b2032c3c882451c1e02dc0038595142251920b3c4350c2a00cc81081671415213644181711099220e44188c70ab62c4a463c1711389220e44188c727fa241431384330dde4ff42b2940915bd24162b28ad6918f220c06993fd0aca2af2441c0d302e226bc313844f27fa270c4d9855f0eb626f425a856a909b034c01989cd0bab26ac4ea439da84628ea0d3c3e7184505c60b880d31976175c4c78033130632ec313862f110e1fac0198b03284631820b8c9c702e2069c2ea839d108f00cc5f945d5834e17544d5926727fa113c423884d070e338a426c84d186d211e22788830e36211a441c3d10d7a338a423cc9915aa173467746fd87c639322eac1a7006631e42eb9266834f4ff40fa81a7134600cc37e8ace8aa3189c52341a7a7fa07d40d390850df9107e1e8895e834f4ff4227862700662bac20f819504663c140d3441f80662bac57488c70aa62b1c573904315d9090e2279234834f22149c64171938e211c0b881f50486107c2a881a7180e303ca1187e90fd63c144438ef5158e154c0ca8c15280630020d3c1a70ab230122a8c847138e05c40fa8243083e113c2a885d519c221361f386bc8bab090c0fa89ab083d154620f8435089e50cc4ac883d120e1fac2af81730436331c0638ed6883f00cc20f8beb0ab22fc220fc6270066231c317841f0bae31da20fd43312b2157c41d8c6b18c63c142e18ef51f6e31b2121c24315a2156456b424383ea090c37e8ae32866156441d8b0f160a3c144269402848700cc578855915d105c64e388470aa205c4121839d93563042121c9c70aa210d430a9433107a1fac10d80c70295069e2278173120d05c6441803302e22fb42e185d517de4f7c5f44171910600cc0b88c770abe31949ef85cd18e505c609b81d502cf17542e184350c2a113c313943302ce20ec41e82dd1e0a20743f58ef5046a0164460870b0642090c0d3839d083d059e21a8615089e189ca19883b107a241c78287eb02ce05c477a8235043602dc4a693df12a5220e21a8615089e189c44187f50c5e0f3c0ca88870fd6420c10c4551938e2c6c2eb8550918f113c9c8455181a624142a8484781a6)) (q (ReplayFast.packedGroup 6 0xf4c50d849d07fa1104310947f1ebe089c071816302f6007470f81b513d6481c45340d380b2034c8b441eb84c2189c1b38379135601640f54379806639d457943678066016450789ab1389098602c80d300662d8421b8abf168e0982194c00706520d9c3ce856519b90d9e2b0832886cb094c35b8dea8653016451780070f3a01642af8a4086471e74003429f8c2205cc32e42618c2205cc32e916882cb06b40dc835880b3001c3ce8058818b0c8c108405980b22eac0628033000e059420380590bae31e45ec91d10aa2086e3758ce282cb01645d580590b82001c13080a5018a11047f591d100661c140b2845d0ca239242e68cef07522f6410d8ce284c3001c06291d100b200cc89b85a50dd6175c130829f080e1544194429f80b200cc00380c523a244dc2d286eb0e0a175c2e68637088217047f5845d0ca2392436983a9053e0ca2130c5e118c9086e3758d26818b0594679800700b21704062821b02ca42141b38365080e15641308ce286cb029409683650372114c64c43678bc2334a1b2c6150c4e199c1078163032a399c2c543298bc22f12153c42506f1086e0698b8d02cb175c02c40c580b217343484059800e1e7401980d3000e016410d875708ba03148e8865116fa1c1472482a70c4e0ca43a881650bda3ba472d825317ca1bac5e9432999e615646714165800e05948538ca30ab232520b2c7510c5e0f5c443888910461a0c0b2878f17ca1acc5e642a7972e2e345c2816f0ea21bac73040c580b2001c38a80d3000e0164019875704360a9c12c80c5080e028c97a8259086e221c444882306ce1a0c22983650ea22c6c32e81630ccd0316069800700b200cc3ab821b054e0ca42f684e11c761d4458d80c519c5138602c80d3000e00cc10d8757054e0984194c2590da64bd4443836706522f6466986b91c0d0d9e3f58af728463262194c7510fd6208ca11816515990a9e5cb8abf171a0ca45b683fd0372479c0968423170646fc15343298ea205cc21b83d7068614d41b38b33104e208c20380a310da22d41948d450b121e3c2708b8284372d8463c879d19021b84579821b18a61c561fe91e708464342370d1d10d15086e22986110c4e10ec3179253110e041c3f5821b018e3b5c36dc55f18d112ee05285ed0c7e053c05d80e722f2082452291730976129c36185048cbb189c32e862e86cb0f5c1a18364854f2afc5c682a716651a2e640855918e1184e3a88ce28a6b05943dd8e6486f304948b242a782e60de20d3cb1f16360f4c57b4059800e1e740038033034e0a9c29a845d0ca21d5c72480590ae517561298e608ae733dc6798be50ea20f4c1f5825319460ff472c40598ab201622a8c2531cb914d602c80d321f50a9e02c80330ab232020d3c05901a643ec85a80c58c4e184c38a4059800e1e74003805923a20314672800723a200cc153875719c6001c8e880330ea20f4c22e8651192a0ff467481a717a50a9e8e88c70818b001c02c91d101a62e1202cc0070f3a00cc3ab8259000e034c31580c5086e059c31382a70c5e26ac44387eb0b16086c0b180c719c633bc4ad8c9907fa016461f84550cce028c05290e50be2233a153cb1b163e034c0038033018a059c3ab83d315ee0ff41538b230ea20ff405184570eae18ac5898e990be2142c7e68641001a06ac69782070f22064475385350e5a3a92153cb230ea200cc56681a787d6094c35a8e59228e3afa0b3cb8d13562afa08ecb9305d62db2062c25916c2189c579843b18fa18bc638862d110e1fac2c5821b02c6031c3ab82590c56314c1fe811d00b30ff4062864100b217c436986d4823b2a5422a87f50cce065405290d2800f059c5fe855102ce001c2ad8a26800f001c0b39160800f059c01985510eae407471d80070bda154c65640078c56059c019901d000e1d5c3d18e3b0aa2047406981a70be20a9c5bc455182ce0474659441b948a081a1bcc75107d61ae48e491e2854f330465d85cd18c20294309862b0ea215bc38c83d31916118c3e4875d06f2058c0c08f2b10ca219c43888b50b321e1c25486a9054e1cf21bcc75d0b9a10dc0528379018e160c10383b3079e0ffc8d2878b178230b445a8253102a4e8a1e9c75107ae392a1bcc5cd0c56259c1128223178210841f58b070f9212a43ae878b117652b2155c11f050f12e42a541e78ea251f20d3c6250c4e2dca0b2c43704a605920b3c28702ce047401981a7108e184c2278627220a00cc8128a46834f079c5f58c050c22069a143c167048b034c5a141678066091430981670556156c507928d050d059e122816700660aac1e98433089e189c1bc83e7249e20ec782823507c7041ca5443798c4e184c219837907c6069c5ec43e38c4e184c21983e3204223642e08553020e069ca018cd287a7184c21990210bae31e21bcc1950372276c1f183d117690aae122816701a600cc5b08b8d0eae2d1c3a891151c75091601980d3023a2e142198b7d18e2338c0d3c44f0c4e069a0b8c62502e1059e08e803302ce189c5be8245025633948a98c7d050e1b8489c8636848b04745be824502cd0a1e219844f0aa1091621985cd2041059e0698b930066034c0b3424388c61f220b8c5cd148d05be5b082531665047608e80070c42034c1438171048a05bc08e824302550a1e003811d02de0a1c51386210a16229c2b982ab27f2) (q (ReplayFast.packedGroup 6 0xc8c53d45cba3a204722e1c245127115ae4428f05259a328a2a9c69b07910ade52b9314812b111c9e391cd056e025223fc06103950896811914b04490e06285838123190ca66458cbb0bb22a2a140d1110239064e0c9855305020ca408e8b610ad62bcc3ce8c6126be236c217847e8ad70ca40ec8ef8850304741408553823a44440c985530f3a04746ec856b0e3e30b22b5c1930aa604746ec89e50abf0afc5c645538326154c5e58abf13ca1e74581455394ca047215fc6250d7618443a8906928f5064e3ce8059057e016454581930862047402c8a5321c2032a0c9c31722b628a402c8a6f151601640c984aa862f376408ec29f00b22a6c08e8316864729344d58aa2862f016414f8559155904763ce8059053e047454542bf857e29ea08ec05903c20a7c5538059057e0a7c53d8059053e0d9c08e844f086205c208ec059294a0a7c5294109925a17da040cb8d158e2e4a02cc0812272016206ec01b0ccd01660408007023a016415380dd06f211742b98f49001a04242d28c7c81bb037430a8059062e0c8c71c88870fd6047454a84550b9a494c083862d000e0204052862b0292031c44087a30abe322a18bc059023a2a5422a80dd0102185418b855318b631642eb925315ea1fd22a9c31708aa020405280dd0c5623a41ee8c470bae31f44888c4c862f115418b808101ba029430a80070b9a38e49298887020e1fac0a480c701e2220462b855918bd0c5e04080dd000e02942af8c6111d20f7462941098c5a314a02cc11d000e0164084845d1e922d82084c11d152a001c02c80dd0c2a0c5c5a983231c72221c44787eb108a042218bca95000e016418b832316c10c5e2268e8301b9047604080a501ba185408e86270aa611540a783170299157e38c827712fe068439e86c30bed154e00382a701ba029430a814f0ae6031c07490a10b4a1fac4438a428a6b029431f8317029d047604080dd000e14d41bc82a7293e15cc00685a5023a2e3229ad4a50102037430a89ab16922dc41f3844d153a031c32044ab889a05c218bc107018e08d47ea90a0831306cc1044081800e46ec04040cb8c4e113c2b540818956032c06e8081000e0c5c22e8f491eea1b4c634800708ba3dd41bc80dd135630c466e921d03110c5e18b8cad24ce17341918c6889571e7404084ab256231a2255c0dd01020c5e4d58cd2831332442558bcc819702043458b828103001c8dd800701961e7422e8f750da63d240408c810d66381a040c0dd0196001c3ce845d1eea1b4c04086150bc2189c31788870fd610fc23e89ab2142031c61f845524a6041c0a282051c0902062f08007087e117423e8f7506f21e740c483170a6a1acc2a98081166609fc90e8e688aa7327c95b8b6c8a6b1e745cb898719ed0c5e003845d1eea0de43ce855f062d020604087be862f17849aa8b9717ca1efc35c8195106506262af8c448197032c7204109800e0d6c02c853501b9032e2f080dd0c2a1a2c2a980cb06b60c8c0c483170b96221c44787eb108a0424316845524a61fd40838a7f086a22042e180c72149042606e85cb111e211444387eb0a6a001a065c0dd02121a4406541098d16042400345538006154a29ac61516f210d477b88810a6a058c06390671665154e34580070d2e042608485528d2f178406e86150c4e18bc44387eb0d223184231800701ba185431590a1018e1c64383469181ba18542f086270c5e223c42288870fd610d4445924f1102041c1f383ef018e42945d645538aa62e12345c8ab000d170e6458c290a6a2ed206ec0070b1603722b5c3e7295d037600385c30d1602940a780f103ea1e7407480dd0ae6169432e88ab0c7e041c2b58ab115b62bf422a89e88ad7041c55f856b11151a2e00385c3205e2c4c2a98b0a8ccf101483c8c24823722fc3df811b0352092c909465d85ca1c74092920d2952117c8f545c3800e390421f865d16463904003843f0b8619768c280ed044604cc31bc14502f617b6153914e8b8715640038e4106f22bdc2f685c3000e39041bc843f08ba3dd423e8b13159a03c435a827f0c821b4c3868e951cd208148f881448bdb2b842e1c0071c820de43a445a58aea3d4a2c5c0ed088e088c0bd91cd230a16261538c2e8ae71904196824a895f0fe4257412f8ba604ba2b0c29d150d154621e869686e710ac1b94535889a3dba270c43121e50e2e1c58292893b114440d448b8c324f32241c63d12ed0ee65b491d48753359c5494395a546278a1c0c11f23e90de621f90d086cf2014149432983aa0afa05ec35b01790c8e1ad8380862f0d6c40042a781ba418214fc1d512350986233848a801f4164007424588560ee2069c395062d0166090805a800f0164608832300b2306c00380590aca27ea003c0591836034c02c800723a2156460440d381a6016442382450872441414f424580b22b620f5c2a71fd5034e1228059800e1e74069848300b2034c51d40e398f2094c5ec40d386460ca406985ed0bae3812069c0d301c600cc3ab800703d6110430880590256170c546826106ce31148fb8c9b0ae50d9e2b280e284c3110454a868b0c42467c11340e380661d5c0f5832900b2001c507928d14823f6413085ed01c61c147eb8ee881c71104310947f1ebe089c071816302f600748bc8e1f230227aa130c05900663f64520928d141e034c00381eb0256) (ReplayFast.packedGroup 6 0x1c08e80350066189c2278095025627f405b896b204e200c87094ae812b00d4507813b012a113c5f98a7b1cae21f204ac11d006a246c4938af2805300d40198a9500520254813828921fa20ec782936d16c1025601a8a950052001c507829b03b100a6003803500662d4c53982590c4e3c1444286bb18b1001e01a829f000e09145b040078502001c08e8029088e02545b2429f806a00cc630429b806a0a6a140c035152a001c4fe8281089a189414f82451e0e2aba14fc035000e0a2414dcefd0ab631c2144c035141d0a0601a8033140e1bc45278b5284b300d40198a0726da2d4a12ac44307f21c4c257834d219a1ec47f141e186ba07820ecca7b16c207645794245941e04ec57941e1a0be1ca42e141719eee001a08ec0331c81032e0ac818e816f0784014800681030a7c0ea817080f3113c4cc403580f2091401a4079806a01e414f80811bb2502c0408469016e10c401a85e5053e01e431080330c5604ac31282bf114e1f242b6875d187e28ec87e8565107633cc43887190c921662040c0b7006a0a7c040891d0196157c5c940cb8862279422790df1bd9020605b8035053e01e431080cb089a38f441e884310ce21ec45380810ada27944a78cee819731044f28b4e816f00cc01a85e5016e032c5bc83ed00f20a7c0ea835b0c561d5c80e8911128e102c2fc8eb6819700d40ea80330c56244419440b7806a00cc66082bf197501e601a8079016e032c08e82458bca0a7c0ea835b02e300cc3158911183a17e437987a2823b2c7c0ec94a5172501e601a81d5006618ac1ad85e5019604ac03c84690f7e48e467d8c1c80f300cc065812b13fa00d42f281d50c560a7c1ad831b0aca01e448886f30f79032e2e58034812b119c38d8f57048a417a01ac035012a047453791bb006a025408e8a6f05ca119c0198a8b086218ac4d68565155a1c6c8c98f57223609f408380cb14a618d49a7875d07462a141e0829a823b00d404a8033151605c408e8efd064505c621889fd1ce212aa04ac1711eee05c48f2825900b200a40958095086212ac57089ab187d05c604a843100b200a4095817104aa0a2477e828114550a262188f3b0503032c083935a84ab00a409583e711cd05c6218862502e2184461f92750dde31ba0b8c43102e212ac2278b4e812b00cc04a8c2d08ce016401480b716ca111c82f8729048a3d5a04ac0330de20164014812b0b9a289c1ad8a8d16f211a405b8f11012a398c64540b7806602dc581422b917e048c4d640358bb200d418b80350066001c54583e708ea210c43d822b14de502c0f083671c722a9a115c033000e2a2c01a84310bb2113411581e106ce05c4553422b80662a2c1f38475107e1a0c234862b045604ac4a387c91546359c476422b80662a2c1f38475108621ec1154035800e294c0198a8b16ae189c421887b271a2a8a019c035050200cc01a802902cf10fc82f8729230e0914484403382ce1e7412a8033207109560198a0e83eb3cf4707416782ce3dcc01a416783ea15940fa8167053e00d42ac812b0fce0c4a0fac167006a1e7452081f502562e5c313905f287a1d744528ca283eb1e740fa8d31165907d63ce8b970332173c3128035110a22242b58f050fc228941f48be482cf0a240fa816704aa224401a428983ea001c12ac79d071507d60b38efd03e9085ea1e936a83eb1e742f041678f3a059c1c581f50f3a001c4fe8e39110a22247828683042e1594003803513fa18944ee92cd14360ff4130800713fa00d44f586b50b9a0fac3dc421783ea27f471c888714822c8c3f588ff19d1059e2868035000e02f6172843f08ba3fe482f8729230e255c1448fa3128100d601a81d5017a085c0b3805b152a0a7c8e8879d120632045b0825508aa179463e9253020e4f7c36d4167806a085c0ea80bd02ce0a7c8e881d50bed059e14f91d1293e423c0b34217806a0a7c10b89450b3a016c0ea80bd0f3a175c2fbc0b50eae2c6c0b690b88baf15944d58cf28b972f2c15f8b1a8b3b085c02d8035053e251433389c48ab30afc51d4217842e00d40ea80bd0f3a32042b28a0e842f085c01a879d005204ac5e5829f0b3a15945918c450ab22e5a2cec02902562f2c4ee8a03138a156622a932507da058ca504217806a1e742ac8565006a0a7c10b862113ba189c453856d0b3a1aec51d459d910e219c4a78a3a8ab331145cb8a4108aa04342f28d3124a5085e01a82170aca0c6e4ee908f1389085e01a879d00f3306c5918b971482189c83a4035806a527c03c85f70f3a085c77e838a842f01e401a832300b501e601a85f723ca1e7402c8079006a1e742fb80591e223d2c95b812b117e041c10b85650f7e065495b805902563c4450d859d13d5085e5918be51946185418d4035842e172c01a850d8f3a143210bc035017a175a01ac5f7006a3bf43ce929f00b200a409589dd0c5a429c50d403580b21e7403c85f7006a0164014812b0aca18ba01ac5f700b200a4095862f138a277434680590bee1a2c507840308aa2324014812b087e0bcc22e8e390c5a17344438a1b24a61fd43f58867069a041c0878111032a067c1e383c30d22058c10b8a3b0ade16142ac803514091a461a683890cf6098c19a91090db20682345c0590ccf26ac51d462f80b21e745918b97153229022fbc79d0bb2172c2f0c0070a19176600380330baf)))) (q (q (ReplayFast.packedGroup 6 0xf9c09d943721ee1e3c585875d159a1aa42f783ff05c5034e069800319ee1e6c67a40d3800600c40878cf9164230640888b950242046c45f8f1118862f8c204810701a63282088c00312b63284314844f07ce10c46c48ce70c3614d466d85d108c6113c3e4871904ee1d7439e86a90731043e01880d781ae1e6c80d8cf281af1e6c591403187d22bcc01894a516c100c65f98c7d2052314c63c817101ae00c460f40d7800631fc39590e7175a1ad47038e050bde1b4a018c6190c52113c21a8955026e11cc41d883d1e0a1fac96c823311020864083810f0222067c06380311dae1e9463487cb0aaa035a1f4c00318fe0f4e3cd8c808783092c0a7438b8e0a32cc65d80e3195a1244713436780063062177c79105de22b219fc77f1c090ca6740877d1d510c8e19182e385c61dec75f877d1dd90c8e3a7887f0ef63b9c3c18ec0863738ec7df8e3e857f34842738e3e855f06e457d42ad8006336a14cc2ad1b1e139c26e8ed28503000c62e8751196d09260018b3e844b000c41a8c5d07d62ef2034cf7100d23e0a110cbd90ea22eb20f0c1b7040201946fa8226834b1cec18841278da638fa07fc035010b187c0139175025501de3aa86fb283100d6001875728c23832013c0271ee6000c01a920100ee00d490080ff004e021450e8cce81ff000c01a9201088a009c172812713de01dc042c35b05320afa01ac035010a23c40134085806a1e6c1248035004e021407f8a0f1ec61d5c9638705034a31e492b8d9f030205ec100835d1a3a04f46c341a5a58e1c1471b81718b8e31e207fca190069038e6628bfd0dd632ca042c0850f3e00d2042c0350f3602140718431004e0f9c07f817119322e343b181a482e3009c0b78f7316d905be22c918b248503fe218862901fe107c64c40ff87ce1d442e3934d0f69038e0138c8b19760f4c7b98b78810b00d43ab80ff07ce187c0428227044233cc3a885c71c3a080c71d408581fe00d4788858d004e0f9c042875703c2187c0718b8d0ea205c4112816f1ca9038e07f80350b1a009c1f380850eae0784218861f0c520abc1128e0d01c63792110c0351e2203fc2c68027010a1d5c0f0861f228a089c063816304422e3440b8da111e22e12110c0ff006a163401383e7010a1d5c0f084310c523c2c4ed8107032a088446e8e0d01c71d44071422188be0a1446691fd0501078660887511c1903fe01a802703c22ff47888b790c3e1d5c80e8cbb01fe108c2128221044a23545e042218c52009c22f828507fe0f0c1e281950eba1e448e5833f10f2041c3ff823081ff00d465d85c7203a009c66281e117fa187c2c69145044e058c0c0817b1c3e2f0414283ff136215e411080bf11e203fa157c4250846113c890845f050a0ffc1e183c5032a1e4479f823685031e4419f4249806a009c0f0c58d010b111c12491cd121200540f04035800600d463f405b800631fa01ac0350f3a016c0138035088247dc2c691c30006110464d8be318321c14a3a94610eae175202dc027006a16340b340358006009c01a8cc30c6a3c443df875d1942065449d4035806a000c0138b951986306422783e7255e20fc34182af20bd00d600180351942256c5ca4035804e00d43d1402780b60a040139201183d009e140879f0502016c18d8f110c3e48040ea87bf117e11a43cd86e723ca06a41da90891432009c0c08705258e00ac7a78e6b1d2240d402480470d2634ec7448e530542021218dc31b0502480402d8c6116c218a408683231dfa409c7854323a40231c43cd855d19010c6e140920100b6283a144c28907490c5e0018cf08627000c03b42bf800628e214fc003196d0a6e0018c7485330a64001807713b223cc50b42998006313c4798b5c8503016c12cc00318fe09160018d6a81a3000c66140858996021202dc05b048a1f6478880d1185230b43b1843107a20696225846f107606943df42458006310c068c2810f36091402d828101a242243df88bf1f7606a40ca8f11066e06047a780c704b2328c5fa9087192903463df88bf1f7606543ec8f1119162ff4228834307ae1d8c21b82dd074a20b440a879b198a03448448cb2851320bc41f8d728503016c0018f110f7e32840ca845106860f5c3b183a519e220ac4598458848b091402d8f110f7e286c0ca82598a1e490a122c05b03b21f6451341d9800628fa09dc5d10531016e09d800300b6310a0c9c44d22424e0a02dc05b02771e6c09d405b8006016c2268431147e07645ca413b800604ec5018c45188628642b18c348277016c218813b03262e5c1f392f1107e1a0c5c687510b8e1e3c3598a191705064e0c9805b086201e40ecd3831e0a20eca18419380b62774218913314364bc441f868307ce29041ad8fd914761d5c2e390f713d605c61ff8e808277000c51f8b95010318a4377405b8102016c853813a8103000c0408cc3144e1e6c66288ef0ac632b209dc0030f3e2e546218cf1194204340c64081810204763ce80b7800602ce3cd8cc28103020404a879f0006339c2ae8cf8812b33142ae8cb28103289c02dc0030f3e28fa02ccf11143500d622391e10e3a117c0598f5680673ca45264007836a0ffc90f4003800e000c08e40078066001c01a805b2816246a019c035000e05c402d4029838e16ea003c11d000e064c02c803514f631f42f28080800f00d45b0829f0052) (ReplayFast.packedGroup 6 0x1dac17640138bd23fea005c18104762a2c6608cbb294a2de41308cb300160aac581400b8006004c0b1823b151633041478cc3197652945bc82611966185c0cc856f0b8202dc09b861f2312002c0718705091e49e42c2886b10b607dc222817f0452061c29341f7a03a07dc6f04013800608ec5458cc1198632eca528b7904c232cc05b813705562c0c0099189001604ec07187051fe2318480e816d1b75098666094a516f208ec545828f19760cec0b18cc1294a2de4314823b151606641478cbb0b820cf4581861904c10cf60018cc30c3a08ec0778d6f1a190cee31481990b8225b4581861902d60982147c28f04b909864798c8b025e104c22a8e511eb630b43f483cf07e63c141308bc0855705ac30c85c90ade18a42ff8b6f132d0a3e0018cc104762a2c0cc822d19860d4430f8cbb160617240b58d9b1b863b1c804425da94a2de211dc0a51976049e093814c838709744b0833a8303000c77f8cc2825f18a40cc85c9173e48643bb933481eb000c66180f5196615543cd8cc481eb130c0098dd08017000c661861f06a2000c6618a270c3e23ac660800b16f217bc545819901ea04bc053808f22862f040bf83f3203a1d5c2088dda81eb000c65d800b16f218a4661813b12da318480e8757196605b407a8db4825f000c6618a270c3e23ac2f781811926000c661861f1ade32cc0c38cbb0c2e11142f78013002a3c644758cc10ade002c5bc8a8b033218a48c487af10e604bc033814c830f1424155412f8ade472c097875d19160a3c231885721821e620c0c00302c6002c5bc8cc11516066465d86291986289c30f817f201240743ab8ddd029e03bc65980f58c2e2d2a009c00d001203d46568013144e1f1c04d814e8027002c5bc8013198204dc0138a8b11520604616810b021a23da0c0c0031986004c3cd800d0c3e464404a40f5802633040058181144e009c0c380f50aae32ca0c3c003151601ec5bc8cc1033222a46618f4f0006330c026803f1f1e342465d84911965060600181870986004c004800d19861f1c7a781810be9061e00190171985004e0018cc30c3e18cc0018cc30026061c09d40138006330c65d85e90bd62a2c630901d0eae05b40018cc30c3e368c656804d007e01140098d4f09223e34659401389ba38a2005c0031986405c30f833d00de002c0e18013044e1084223929112de0ed2009c0031986070c4bc833d203e004c00d8fef0b89070e30f93211e9e4514094842110a9002e0018cbb067a3304661861f00160024387901d0eae070c9908f4f024600fc39f8a268387000c661861f001600243878c6101ce011401381c3151501be80b90890bea4224285861f146625c411d90110eb601bc458822684b725a490d842104b60cda19ec0031986187c31988bf08d21efc94285ad0a8a1e62178c7630b8e472c45d82f0824f000c661814f018e047c091812516f230b4093833d1b0217bc4778c610c0e03141b28003198628645818c6108123bcc89f8cc086cb000c6618a19160617bc0638d5b096a3bcc66041278006048c5bc8125185a115408f8cc3029e02ec083812706ca480483c84051606031410385eb032a3304314818d016e08dc6458cc50fee23448f688151966457c5fe43658006048c5bc811f1986031c0838c6106ca17ac660818d1de6322c58183ff0b06106a1b2c003195a330c7fd91310eae40742ed8bfe824f0d945e08cad0eae407435c80b7024d0d960018bc1195a0494661814f020e0d942f58cc10d72063405b8c8b0da60fe41588d392212134474743658006047c05d9079178232b40928c2d19863fec0628209196644c41fc84911916475c2ed87cc867b000c05d9079198617bc1b2833d17810d960018cc30bde03141fc8c8b1ec23bfc6604351800618cc66140d58006330c30e912d0c3e2c0c65984c3094244c47d4926b00860c3c5fe80d51afa139c67e42e38cd641f2152ce6b1a760a9473f427780ca13020d3c443080a511c44c892f0d7e0d441384091826e03fc0138405169a060c095834f23be47340708c0b22f20244103419f912e051e2a1911c8277187c95f411b80620342088c00318fe2f8c5b483b90dfa3062018c11b0062529458f8c7d1726113c088943a8237034c087c00300b6035c80d8cf081af000c59040d3a94a00c4069811b07ce043c0a388ef01ae2e0c4cd8b8d08ca04ea06bc3e70e560bcc314901b11b2334c08394a901ae2f620a3d01b12b2338a087c03101a6046c3ab8abf089e50ec0d38b1b107e1a0c087411b95e6046c30e88ef0c662d84395844f0c5221f463c8c69107620f430c86b31e0a1fac5cd92d7018e041c0a380a3040a2eb436989648237256463840d7a3aa1b4c1b240d381ae0f4a018c0d3006252941f38b1f172622dc088cf9b1079034e069872b0f4652940698031023604420b8c57f247e383a08dc3e7023605c45a18b8d13220bac784886f16da106442290e723722cca0b8c72b07ce18a481488b72036326441d8c1121ce3c145ec92d70d6a041c703814d02430294369411b80f2046c5a78b8d1e2e4bc208dc3e7086218a481488b72036326441d88411822118c78287b725ae041c08d863f19a5046e35988e50eba1e6438587330aaa1b8c67180f122ad0446069803115b22afc22787571636069c08788bd108a4bc48dc8ae121ce2b32087c7510b8e)) (q (ReplayFast.packedGroup 6 0x50a2188c6fb060e0e6c36b82d306a10c3603b814d023e0f040a780ed02fa0c3410441bd80ee05f4153814f029a03a4076811f003a0b442d28575037a0c348fc86ed08460c9c1b9831104f10c9e20387a2861b15d4101862324e10aae2ba91f90dda108c18641bd80ee053c07482a7029a047c00e85a5024a05f48618307037a0ffc7c188af05a506f603b814d024a053c42f8309060e03a4153811f003a16942ba82d102fa06f436991510bba0a8c1a84077854e0294045809701460d2482b820505a215d48fc86ed0b72108c1ab84bd00ee1b4c2fb8e0684f317dc0c3c5dd1d4101de138831127fd003e1538349012e45e42ba80a3011609e400791f9037e1bb4211842706ae11f403b85dd0555003e1538349012e45e40be91850c4609e432e86210aea022c051800f0402055c2dc81870c1a150439e938f0bba06960d28421087e0c9a0d2c1a5085211f4193c3c30557178470e41878df6061a13cc0a3054e0d24369809722f209e410091f9037e17dc3ab85dd0846109c75f847d0bad09e6153809722f20d242ba80a30b7209e48288379122109e60be80a3054e025c8bc83490aea16e410591850c46022c30682790a820ce431080a30da605f419385391a560a3c5e782aa8a73025c051942b21fe1e02193c2a7069215d404b917901164614051817d029614e4193827923f21bb4a2d42798aea09e229cc2a7069215d404b917901164614051817d0ace47e413cc00f0402188c2d785b882fb0a9c56091a30116025c051834904f218f4325835702fa45e48fc88ad001d05f615391a3069209e42bb817d01160d5c2c480a126ba046a13ccac10a72468c04b8ac101e218e413c904b1f19159e211932884f3468c04b80a302fa18e413c808b01e2028428582a70c0e159c08d843f061610ac214847d0b1307e46b14567897a476434e85488a7349dc07886250a7505f6078814f054e03c40a5811f02fa419c221850b014a025c1a48627260216248d4853920d6181c36789e703f643e42b383050f2e3a8a2c4c2a701e2052c08f80a506920b44260864502fa419c04b93010886142c4a885390c0e279c87c937082fb0a9c0c2817d06921622313c0f10a761904312d11f1895188604580a3052d185627d92b48c23137433042a19bde344448c82a126ea19c46f2460383aa084ca21400380064d5a2ffc003162d0a4e00182928bef000c66c45e580062e3a2f0c003283d177600194608bb3000ca3a45d7800650d2259c003096517560018f6c8b9f000c52845cd800629a22e5c003142d17160018c428ad3000c2b445c3800633e22ddc00319cd16b60018a228b3b000c67545998006313a2c2c003191d15fe0018c868ad7000c65045658006337a2afc0031711156e0018a9e8ab3000c61d45438006304a29bc00319a914d60018cbc8a4f000c67a450f80062dfa286c003157514260018b74895f000c54444ab800632a2232c00314f111660018c7a886f000c62e441f80062a0a20dc00314910fa60018aaa87a7000c52f43b980062f6a1cfc00317510e660018b2e8717000c5d8436580062ef21a8c00317c50cf60018afe8677000c584431b80062bba178c00317a90bb60018ac88557000c5f0428f80062f22130c003135109760018adc8477000c615423180062e52114c003199107de0018c668303000c619412783ea0c6a07ac41114aa267c6ca40d58012005473940b39c7637a471190f51b3501fe05d81432881002e0018cc30f36000c66180d5016633040058c2d0c620e7a005c1f71032331403f87ed10d208a4093800b17fa03c40c08cb28017000c0638cc301aa02cc6608cbb001632b407a8b030c3217ac545816b0b82457c16e86a519661b8c30e821e8453000c0058cad198603540598cc1197617ac54580f5160605ac03f87ed0fc208a45e0860301d203ac024838a80ff000c66180d5016633042f58a8b001632b407a8b03197605ac66286b3132e031c093860317821b4c03f8d9d007e346a0fbc7e30fde000c66180d50166330465d800b195a03d458185eb151605ac4cb8229018e2f0430181278006330c0598cc1001632b407a8b03220e07da059c0b304b902de05b8cc48167000c09380b31989049e2c6800b046208ec130834d07f2049c2318897194e0f0a130c2311976322c314858d14fe063408382f129522f02093c1270f22002c1558cac824f118c118823b07f2035465d910d03f6049a11dc00b195a03d45818cbb20363182118ca8b033218a411d94a3046230b4083872904c108ee0018a8b0016330c06a8631033218a42e08cad0ff221d414782ed047612a42a08f1f0b3508ee3ad823a85db000c1478723001632b466186b31516163406a8631033208b408f854505da51bc6e242ed8006330c06a86310e56002c656909f0e8a19ac29b823a851f000c3fc8875001632b46618a8b01aa18c40cc86290b82098414782aba0d608ea147c4a90b3615b488c4261801632b4460823b8aaa32ca114c3f30bb907de659800b094206046568cbb092207dc91b8bfc8303002c0c08cac83ef002c65984a10006330c06a85eb001632b465d849104262a2c0b581f71df618c46cb8023029604144908187248907de05a901d0eae36d20c3c6f5115900a63b7802881ab000c0058cad19863fec6598cbb092218cc2ed80d51d0906062aa8cc481c7) (q (ReplayFast.packedGroup 6 0xc3c5d0830a86770fdc85643399f0a43543cc43278d6a26349d04325864a3b0c3988ebc864b1cb43978eba8623181c319430d87e22eba183c4430c090bee475904a85db13dc36942a988c61a3a07ac0b501e909e613c84db1a8d0a966e38d1d03ae367a147ceaf0a4235ea142d11d190907961498ffb07d1077e369829883b7077c0ed81d703ca370a0edcd1903b63412140c0a119d909e613c84dd098a354a13ccd4b09a23b2a119c0312039083e304863283cf47cc8ba41178bd62c040508b1c81a710d49af40a18b86028406991111889034e0508279049e079c67988f308d61634069820f098631146518ce9022e0fe424886d317ca1eb435c8e248143093c314820f0ba209e40f3846b0b1a034c0ea80a119e623cc2b78233086a130c65185d507f212441c387ad1836384422183ef1f66098c5f242339ff6186421a844f0a16328c23183f908e620ec41e8f050fd64b5c1198219020e06540b1854b040e41fc8864279849e079c09b82790509083e0f38137041e0a04142c21d14950a06127820f04f310d413c828126be2a82140c16b155909e646d8aac841f337412781d503ce0284235858d01a618a42f780a50c66183c8148279032a083c1fc8ca284f310d422789db04660f3c3fb8901042109c67f68d8283cf079c127d4a5172d079e09b8213043a02862e18629155a2c8c9009189190233cc3ab90170bde33740f380a119d1079e3a885c70ade145c30b84910e0a3d8c0f38edb2192219210ec5c3049e2c8c30f821d044e058c46d8b96843b11146408b97043a33ca130cc8102da2c62127d4a5148108ee37c85fb13a508de2229145027622fc46b87be846b107420a90cf064908a626982291d1a13a4747422989aa135c74a4225a4d626ea111c43526c108762e4821c818b050c062421d87ca05b41af41c19c3a509c70b41bf8876087417d41bb8c3a30348ab41b794ae422a0d3c6390e4d069630e8824834736845c2418795ae3f4c58841298332066c5b540f381e61f64a4f81d881e7116c079823d278e4adc2208137030e495411181a3278604a480341a381e6061c22d823d24aa1cfa0c3c9450fb21e740bec5d927d904a601f803d1fa103cea4f812b004e04a4a4192f301e6068c2208945128605f411140f388b6110423e844108b604a40c3949f0fb203cc0ec41a38252527c095802708b6332c11e41918b8e156a0c3d3c7030d04a622d823d293e04ac01381bb038222e4a4f812b004e06ec0e0893505261f640948fd1181640d42f987a907ea04b2094c1c1293e04ac01381bb126a0a4c3ec81290ca604b20c3c4b1044505f622d90bf000a08f2079c0f901c2116c079824f026e04ac0138293062604b62f9916d0bba43b2074c0e907d1046e074811b025a12ba08dc24502360f9c02d411b82fa3c440be811b01fe0cf421b82250b5a0f3c2848187055e1dbc140829f050a383ca11823b0efa1fa422a810d20b63c143008234830f046c07f833d086e14d40c0d01b053d05f62eb811b0bae0f7418985ca825b09841f3831308c9046e18985ac81d30fc406840dd888610b43ea8d6d01d2159a03bc231205215aa007c187001e162c08d812d00ee06440be92bb139624c434d86cb034e05346fc80dd0bd905f60c884430b1622ac096800f030e01dc0be82a7029a053c092811f01d2092c83c9301040e0e240d58f93233206040db82b11522131444684dd1a6906062558181051e4d042c241918886162c455812d001e061c03b817d054e04dc261863f065a15cc320812520f2003406e834f018a188c103838d071205740d58ff1060e44640db91990a062a440c8872b054a19840178d10832341e422184f7280a0644366930106de0e320c8c0e90e8104b605280a301160a9c0c39185001e046c32a844300ee025c980838d0cf617c41b784c10da23734156400f80ee0a9c0d1812d0322025c1a482d10aea003c25e876b23b106461538077034605f4103858b0c4606fc32e814d029e047c074824b20f215d40ab85dd0eae064492291e70a221d943b58fff115a09c46e781a527fd06fe0c387a283470a9c8bc809701d2053a0c3d35d00ef061c3ce81bf0b1601dc08d83f9079e22ac20281b70452068c2b585270462262c06b41a3847614242bf853508a2068c314876312e620c43fe8237020e18fa114c279030e1c640df858b00ee046c20283f923320f3c0be82a70552031c07482ed023e17b483c891914ea1cec2a4860b13ce07f433c830d00ba362c2248011067608a448684aa861b0dbc81942ed84f20532154c14f04f3061c38c81bf0b1601dc08d840507f2466415380a50116025c1a4905703f24c040b0860b0a92425c26083cb06de12cc6fd41bf8cba061e0df8077030e028c203811b239a03b422386370445061e8dd818720da1e8c1bc91970a7d061e0df8279014a17dc3698757030d09e61e78077115606fc17687a306f21d5c2ee8279055218fc1dc8399073e0e2c083919c85db06fc455807705da19b4338871101da046c1bc814d020e177436b83b907320e2c0c682f085db14b4823853e837f100c3d141bd8d364c2c0a641b787720bb41cc838b20520d9203bc077036e07e40d683c080ef01dc0be814f029a06f407480ed024a047c1e082d10aea0c3410191f9037e1d5c2ee862327f2491428885451ffe0c4439e82ab0592) (ReplayFast.packedGroup 6 0x706285928500dd06be0ed829282e7060c20d846502e6156a0c1c5ff05360c6a0b3c72b0aba33720b2d281145d04ce2c98e3082230f3c8be410f8ede17ac0dc81e681f73c14059c83b224d014608783b100da044402880e311c602ca028c06d0dce01440ae81c8816705941d8806d08ce04447b9902b1efe072400d938b016605340b3813301f61e6c319873f0c3a0a4c3828fd719fd059e00d84450ebe25bc12040b388ce059408883b100da3dcc0e4938b02ba006c7bf8f812056043c071808905760a7442c90d706563eac3ea895d0b6a0dec114850502ce053c0818ffb0a560ea4059416788ce10b47908445048a1e6c7fd87050526040467f873f1fad059608883b102ca117497c879f02ce22fc86b832b25ca11ec1dd41678762117497c806d1f0204cc1958fda82cb04441d8840a826705344f081d88223043c1d8806d02223e0c7ff8f71208a393a088c1f910b2043ca2483b100da09f4071905f0e5202243ae85b5080e10141148ff7095607dc1d18584821f21641d8810f1eca1a9c8918f9f1ee2225c283905f062a218c3b8874702663dcc8c1811103a604ac01381d913c21cfc2958fac8267417c233806d07623e5c0e68f7b02ce196ca4441119ff63dcc0e984a6821f21640888505021e01b41d88f97032a04cc14e82bb02ca060c0e681d3080a3fec3ab84a1016615ec669418384fa529480b812b0f3e32441e78763074e32b4417883f1e463cca0b2c3b104fa06541e785370b0a1d8c1d388310ffa05943738537076216140ca83cf04fa1d8c1d388310ffa0594417883f0266119c0b384750955059e036840708f642fc1d68f8882cb4b3428741338762475c7c2806d06da3eaa088c3b103f20b0480a81cd294a506a087c8590762130c11482c1127903861a883eb00b502f6088813301c2003c05e8ad5021e04aa07ec05b20360c5a05ec133017a0ff43c8879d0b8603f4354829d00b60fac2ee81c081fb383c35a8e170eee1d5c71f40bd8266003c070843f08ba060c0d782e51ff202f40b3905f287a1d94484835902ca5134982862306e603f20d7c1830f3a170c09980e1001e076408883fd03c208c406b85c50aba0a2c53393830c0204ac3b781af0eae1774194905a8517038406b81e10fee1faca118316835f04441fe81830266003c0ec843f055e06bc3ab82f10ab217742b2828b051a043493b93591b190786099805a82230384099856b0222016a0c1cf4b06a104ce007824481c3003c099843f01fe009c0c191df1e3a100c09580e10c120b448bc801d0d0e081c0f0805f05b50a8612882b4852b1174150425991ea0d0449b425787163202126c06b20f201720d7c76906aa1d320bac7bf00ce22fa0b7c16f086e10d418d416f886210e419e407780ee04dc0ba83e904b204dc2b5835b01fe044606b88e1062d01de0ba85c307d215ac0ec838901a206bc1a8811102de003c1b3831701ae03442b583dd089621f441d882b049a149c3b1807722b61efc4a585c4849b0344225887d107e1a0c41e87eb01ae186421a83dd058e1af410c85c50b76262438d80e30eba1d949eb824d27d105be225847725463c748ef823106ce182406d80e7062e21f441d88711c26149c168801d0e3212fc2a44111835e0d441c480d10ad60f740ec817507d2170c02d840902220a5406b82570a4e05bc18b42578b760c5c25d87570bba0ab435c84911d7e3ea475841af871203442b583dd03b205d41f485c301460c6402d829501ae06bc293825706860ab43ab85dd0e720afa0d7c1af07c646721a1c56b00b610c405183dd0896095c15683170bba11bc2ed834307ba112c41d883d107e20ac411868312161384827878b02c60944354875d05a626243cc827d1ee210841d08227032a37d214ac05b01a20f7414a4319880a03449cd856a858f10d41ec883b107a20743f5800f06ce4ae424e90e10b750a561a1941d062d095e4b380ef097506be0d7823082eb0e1c0ba856b01a208c414a824500b6114412b429582ea0d9212bc0f30a4d08be7ae838282eb0e1c0ba856b032e114c068824507b6016c1a18431242220ec4158319074a4d342e241758ad60e1c00583db03aa170c22d85c5045e0d9c2198a2d1b0a149c083871902ea153c1568f710bce17e414a422f801615ac22d85c5032e0f6c2258257145a11c4293883b1e0a1c641179221020e0b1c8ff42578ad6116c0cb83db0896105421a843101ae016c07683170bbe095c41887fd0fca08bc0f7810700e6052212bc56b074a0e843ae84b306963cd439b825688b7116c218843300b6284c1b3445b832e0f6c225847110762624415875d261a4692228c7632015107628981c709010f966d687311b5d0e361c6829287970b3436943c1811616221d9c09922750e7e16c91b5059d0e6e6e081d71b310e663a88b1a871b02d43d4438b8ea233ca062c5ef0c820294062814c83d7417c3c881eb076625f20f5d05f0f2207aa093c757024d09ce13990230082053a1c4c79f070f1e742e1437997ca2e745e94365a94a08c208dc31300b604dc06880ff2556035c118811b1bfe0ffc1a88d69062d0986640816904c10d3e1ed83e50b3103ce1b280f3130e03a41a789110bba1d5c2058e8086e7182c28888ad24890d9606b834f130e02d41f4805b02d2364a14dc16b05350d5ea5281d8869f5294122430b8886))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc2278435032618cc303860f0302212c9de8a9d018e352461c43a18c520e84319860911b2041c2a6907b0f2213d47e043a19ff62be42ae8b00867b03fc0fc8205064f3d0c319425d84ba0d3c1d2425d9dbe07dc767418193ce4274204416f864e0c9459840db81fe02140ff861f044e108c7a7820501b60c441e0411b83f21efa07fc3a11e220e841fc805b07420fe41fe83a9014a03fc08d833d02de0604095416f840a0eda08dc3a9014a08141d0825d076e04ac80d855f07f20ff407f816f03b20f3c0c9811b0b8909761d480a503b20f3c10283a107f20ff407f816f0a1a0edc0958193023609721dbc4b524150ea61a883a107fa24441db83a107f2081419387570bba3b9484b89811dbe0e961998ed4874308141d081d9014a0e9420183a90eae177474c83b7870a0d942ce43ad83ee3a1a1d4c3a103b20e9405283a90f3a1b4a1d4c3a103b207e4102808b0b7a0e942018351017a43947e543a58f461cac03b43a1874a0e821d3c0bd06cd0e96201803487430c4c20440838986020a1c5c4c30ad10e2626184928003130c000407989be01e21c3c55700f10e162ed80788707179c03c437b8ac601e21b9c4dd00f10dc626d807886db139403c43658ba201e21aec4d500f10d66268807886ab133c03c434f899a01e21a5c4cb00f10d0e26380788667131403c433189ce01e2195c4e300f10c9e35c8078864b1acc03c41e78bd6079a186c3ef064d035622380d482130cd40844225a2620892017c02f0c2100c6235803085c71cd417142fb826e03fa141c64b090508be0058a268453187c7a7803f1e31004603c80111f5208a20fbc4d900f107a61a781f68347447c0e441719cfe1cc473e40f982d2114c0cb80f90bf63c6a07cc3ed045e274c3ba8c8c818305c4141407b80f601e2048c1a3172d013e06080910cfa3f14027814d03b1013e33e804f223e3fcc27586328183030433e804f01220ccc07c832b225a443c35381e900490aee7f982fa83d30d74092857720ba0762060c0c101f349bc89a911f12ce44d488f8091225a07a4275863303b1030633e804f1a1e44d488f82bb012244b406081e90a2e13ac261829d1f8a18cc07c41e98c3a14c41a540f98a8e1cf42e1832501f20c341aa40c19ee244b428b8091009e447c27584c3226a0aec14e867d1f8a343c0f48343018205742a3833120ba14bc39e85c301f21ea41aac569222e0002060c04f1ee207a41db8ffd225a024488f84eb226a0aec0388d0f003a03041df83551fba0e14191435581760c1483b861d0697259c0ec4343809e19f40aa800501820efc1b8913d04f50cc60ae9118812319f47e280910e7d07a619883bd1ee103e669c872f1a7902460f48137226a013c35380710cfa0d0c05d801d012214c407c930f223215dc2a38cd681f3013c89a81e9068602442988071017603e43878fdc812304dc149900101223eb21a1c67d1f8a27820f4d135057637fc33e8fc513c2447c275834303d238121a1c3430cfa3f1439f4343a23e13ac89a82bb0cfa3f143d48d7711ae34121a0c6990653051c26040998132023400e431b84962f4218cc51d1c010c562e983f103dd0c3668381e903ba3752178c6a70d360722172c2070526200c52c42998532141c03c41df83be01e216dc14719090b1e2aa807885030a0465c41318262381a160c4fd07950afe47580a7056b2f740508bbe855f0b2c36942ad804633a414dce090e62381a146ce090e5a382a06cc0d91c110a2e0a385f484f3427c90a86ca84bf022c7f4425b8cea3f3a12ac615094e03bc0a74241889e4d2a11cd49325a608e210bc3a90bf21d5c05a85dd02e636da0e8c1d107e60fbc1ef8a7c83a30c340e841f7883e0f4423241e18a0a08a403c41db851e147c6bc41c98a0609e403c41bb892201e20cec5a10c02167a0b3d38b04a905965b38e5082631cbc705407980f21e7c15640e38a161ca482f906b0a9a04c49534079995a059c15681bb02ca1cac0718c35199a01e48c48c030e0a1bac0ce80c71e9e1eac01140798376038c61a8165294a01e40b38ccd161612246018ef1018e08942908e0082cf059c79181c9089a11cc41e87eb16160ab40b2861d19a6186444080c71f1a441c021814e82cf0ab4943816582ce2c2c0b28a97218a334a0b2c1c9089a059c5858f2308e620f43f58165055a076c7fd8ccc83b7072422681671e4611cc41f8683055a17ac09581db1706020451741db8b8206ec39580e308d23c444a493a70dce00ac648865707ba1d8c707878d0f161e44354865904bd059e1568085152e0ab40b3806f03920fc423a883b1e0a3bf45c18a81180604ac517810d21e236143858ad5192107260718c34837733743cd82ac81c7072451781c902ce06ec0718433055a076c0428a9726be085c09541db8392059c07181bb089e10cc585872911821fc408385fb1e15059e156879b19ba33340b38a2e839307248888ccc8393145c156879b01c60bcc3828cdd03831bac70441bb9ee62e0a071cc0303760ab43cd80e31616337453881671999038e7b98b83037604dc22780e30256449c41d883d1e0a1fac96c8807020e502466640e3a24e0ab40e0883d0fd6201c07182e5199a1874394905f11821d9479386688383449c41e87eb0f9d06ee51791bb180506de0dd9073036e2302037d0170c3e0704285825b00dd) (ReplayFast.packedGroup 6 0x170a1a0c34106e20ccc77043419db20d54766433f86f60e1c674431d85661e62162c02318110ace210916680f30cfc03c835d1c41067e0cf82b31a9e0d0c6ab42b386ba01e4767419f9daa3b7c1a58d5e8227101401840fd84ae070a046c66b0cda1b14363863901fa170c1598ce9070e29041e881f70a3e0dcc1998e2f011a0b346ae8631029a37e41a0408d8b860e1c52081f70a3e0ccc71781bb0226028c1628aad011a3b1477483e1101a41fc1e48c9682270dcc0fb8d5d063a18c40cf814c811b023471b81131c310f56051833c87a319bc700433d9a2a0d6471042e786e63472159c66f0d8a03f42e1866b0349085e39682e681fb1b1c163837b0cde19ac07e83d103b103f636382c7042e16ec3cf80fc842f03f436386710cde19ac33686c5034a14ec0638c4b1a86035c1b3833d103e0acc10b840109590acea4f82310146101c0a69041059e041c2e2827d08aa0aca19ec3170fd645744cb805b07d2101419e40fd8d8e0b1c1bd86710cde19ac07e81d9294a08bc2dd82310a76350c6258825089e031c06b83670c1e426c43e40fd8d8e0b1c1bd866f0cd603f41e8c1a5146903f60058df90cd619bc0d286c7058e19b4a528b8507a20a4c0518ce3029a03f408381190bd63394446818d0776070c64a87950f221d441ff8d2f18e2369400e43d187e237fc70082cd06e634421ddc2bf0e5a3a2c1b98d3c85cf3a2c1998e92857f0afc19983591a990afe76683731aa9049e1a691bb0886118c0a7814b10ae4e5c02f812704de09b413182a9066a3fb46c888cb06fe15dc9994127861e110c42b82e7029e052c02f879b23761e7c23183bb106e455418586750ce641e401f8127016200140bc8eff25120afca468fcb078304c415a42bf829e052c02f80b10c621e447e58131057d0eee30e83a11ff509567ee920322320722120c50103c219bc12a41c1a2ee1e6c30f8eb9182e090467287050381090630f8eb9182e1e7c0058433294a2e4c077896d1ade3fec0a781630b82080453b807304822a9a1d2c3a51a2a0dc468d43a586620dcc71243998c3e05fa18cc3f1051f1ac454042439102186461f423b97722eec5618ef3174908665618ba517762e645db8fe51771076e1cc8af28387070c76783591a9d070e1b98318814302845ee4193851e148c0ed4187830e2b643758b1282d32c6c0b4816f98f205ac57940ffa26243a40a740fd82de3a141b98d3681a308640c9400f801e38941998e2c801f0dc41aa8e208007034407f80fd001e2444018800322220e92001c0ff01fa0344488803108c61f243b68767001e3c443d1872b0e32000c1fc834d024a1ec4906918f038610944d2400381ae000c1b394ab0ba903f612280d704861dbc07e812a81ff0eec7b980ff01d20f041dd80d704760f442e78dfd17190f4607488b7089e20ec782943d02562a0496c8293020e502211dc0e9095e142421b823b287a14d211dc5d303324d3411d40ff81fe0eea1e0c3bb048a03fe45091bb07d23dcc06b80d101d22cac6fe80fe877f3c142e283e92946149a1ddc0d10b8a035c1f4844d0d5a0c5a1d2c25f074a006c08c85be874b41e41d281ab11a20d240a743a587f20d34103906f0146108491141ef80f607ba1c5c44510ad07a60f4838b095d08aea528231032e15aa0e2d1d101da20da0b9c1730bba02d43ab8da280670a4c1f481c514f601bca05879f14de2a2c978883d0fd600ca0e2c3a5045629ac1f48237149a071454294a5135a1e7c54583dd0dbe20f43f592ad154508ae11583e9074a0714542879f15160f7411b8a4d086a501c41e87eb077e4b9414983e90c3a229c1dd872324d90efe1d2829321660fa43cd837b15590e961f4879b07490eee149850b07d2187429e93b515450e961f48293220622fc14983e90c3a11a42858f310c1a0e9419b43b791820a4a1d6c79f07d10ea60358340874b187424d85791f1e209431e9336833b0f743b18d7310ee06721d0cf8d21323f3c0a7438b83d215fc1ea8436867f345c1a18d14867b3d2462889ce864f35441998d5886330ccc6ab41a385ae0b6444b81a285731d6c4d34181a0fe060214fc4050129091e68285971a2d05be1b681f71a650006000816f0f8507d605480948303225c1e4416f90c20e2a0b3d1bb03b104ce70d8d1f03ba3722093c85707ee4cea08dc45f02cd03fe14f855f145a167206dc62903323c1443892490b36041c5d3409581fe1e7c07f879b0236036c0c0809502de381a06dc0ff03f2081419380a5030202540fc8205025604cc70780db0f7e049c1fc81f50ec61de45938b63061a2daa099c1f90f7e060404a820503fe04cc2778791063204c45c541338302081409988631ed20cfc7064133840a04cc0c084fe82670fe4052812b012a07e410290130265060604a80ff03f2081436980a509ea0c442dc812b01824a8482483f91e2204ce4cd8e3b0266372a04ac0ff012a08147fd90e903021b4c0c980ff012a08147fd90e904330dc41958e2283270eb471a41818f3603fa04ac0ff0f36025206dce350b2a371204ac0a5067a04ac06d80ff040a01cc04a8a41138a3fec1178a35086a113c1e7861b13d611b441d883d108220fc78287eb10221a0c96692cb0432286c1fc8a0f0d6a0ae41b18246812b060410280ff1ff602520c0c3cf040a03fc06d80a5067a04ac1d08ffb03f2)) (q (ReplayFast.packedGroup 6 0xd40ec80ed07da07ac4c284871fa2012c06a916f085601dc3b78ad511860f3428a81b880ef023c2ee801503aa17cc8b68e98800701dc3d1805b08ba3d3400a81d5011e05cc047801503aa103402d8003006a076407691d1029e029c2fc80bd81fe0342047c3ed011e016c001845d101e03748a6935d23ae02f41ed8350817b037400a81d5062600d40ec914d2056035c05e805b00ee038418580051efe01840a240e180b60c4c03b845d101e03748a6935d002a07540e6902b088609bc1bf836b05064e5c01288ad0e4614fa06ec03503b2453400a822b1b79035e02d803503b203c406b8f3508523c0c1f640d780ee1e8c02d935d006a076406b805b01c20d4422e808f233203c405e80030f22052c08f80dd08563f2c137826d05fe0c141bf89231195038600180770262170a06bc05b011e110c00180770b860fd41a68457272e36443c883350dfe036205ec05b006a0a9c0ec408f80b600d40b3405b80b600d40ec800300ee1ca488887050685016e2e280770b86016c0018fc680b7023c03b85c300b6035c1f6801503aa000c1a880f9017a0c941c185f91d2902f603b8035062608c41b3805b01ae005416e843b03aa000c0ec80a705ae0b6413e8251017a1b8c8488fdf05f2309c1df8812817b0054189823108aa0b7400183430e160c5c190936f22d5023e03b85c306ce016c06b84890b75016e1f6800300ee00d40ec91d10bb21c1474e845d090e016c1a187911c8a1dcc75292a506a1016e1f68077006a07648e885d900061c1474e86b50b85005603b87a3002a00d40ec91d1052640c401a8077002a07648e88293017a1d5c2ee8394802b0fa41f6903107da02f41b3805b07da00d40ec801503d6035c05e800301d2023c21291f701c103a6001803503b252041a880f9241103861a8827521ca2462047c3ed006a00543ed81d8802b0fb400a808f080e15ac02d83d71bfd023e03b85c300063f1c1a8401587da01dc2e183fd002a023c35a8350811f000c0708e7c802b0fb408785c5074e0fb405e803503b2000c1fe80a305b23f74128801504fa4344217831305ba08c422a808f020e0c7c40f881505ee031c0a7408f806a076405186dd112e03a200ac003006a076405187168007000c1f680f3011e0b0c00a845d04e503ce1f6880f011f01dc01a81d900061a6c036808f22b2163c044408f80061a6c1f6803503b207ac14b8077065a01b200ac07700061a6c00a806d8da602343654015802a00d40ec83ed214e035c895810f0c82031c08e4015800645fc03b869b011e0234365803503b20fb422e8f490586194400a90411f05005600a800900da0642047c03503b2000c8bf81bc8007071403b80030ce20fb422e9374800703cc124808f0006023c0798249017a45340b9408f81e60fb405e843f038a05f403b8313006a076422e8f4d07960b0420684f50136023c18d81c70aea473c2dc85b71efe412402e41c786260eb42f281cd038d092603b803503b2111c0768efd106d07160468077006a07640e2817c81e705f403b803503b203cc04681c5814e1b2c122869500ee466c3d140f381e605f40e2914100ee0c4c01a81d90da6023c1248f811efe0fb422e93750cda094c2068273890e05ca129c43d072109260be80770da613f427d84f507d603cc0e282490bb23822124c3ed06264b242dc85e5075a071e8b68dd481e705f40e2914100ee03cc0e386d309ea13f43d18313122a3794124825304f63a7c139427b83320f4a139c3b90a86520422c41c780ee00d40ec808d059a029c13940f382fa01dc01a81d90f4603cc04680a7213e09148cd40f3806a076403b87a302fa0714369855109ea026c27e9427038e17740798e98838f00d40ec876f038e16dc08c8f86838b01dc01a81d90243028c090417d80ee00d40ec829504f60fb41a591d108820d4416481c502f90d2e1f6829504f6035c07cc351062608c41fd8401080e15ac02d80f907d109ee14a827b059e0d4203cc0791a3238ac1a58e2284f719c401a81d908060fb422e847d087a451c1d9827a88074d741f6c0770f450fae03b889487c7430c85d4295853a01dc14a87a287bf018c46143db9b163f2a1ecc2d31ee207821abd0950483010c120431386ae00d6189803487a7174c6e143958e0a176472140c3818602ec41443818c3a0e02163c6751fcd0a46163833f1481043e087829085f72c6465c892518790b1617a82c485231c54488428f8da60ffc0468273848a154c36542458da602347aa42418092053a0dcc1b9200907a6547808d0da5067e8748290832302a4a08412d86a6488a08ec527062e3bcc02d40e7829e039c0a68209148a01ac12040f3a2da064455240e98bba1d5c2f8819e80ef07a4079872b00ee0914096811d0462149c23580030b1611ac1f480e9051d0916139812d823a1cac03b81e908d6000c0958027048a04b41f44273823a07a429380f304621cac03b846b00060d9c62a83e9072a17743ab805b07ce3a041ff835104e652020f4c72b101601da079c0f32472529412282fb025a00ca079c79d294a0bec019824501e607a420585f322da17748d542fba94a09140ec879d0e560bec00180768293232c39c82e31eb203c4323849b20ba05242bb85ec87a33d14046909e84a70f4c23282530b990e1e0e88dfe86bb050c2a3853b0e7a0ab21a1c73d01b2) (q (ReplayFast.packedGroup 6 0x23c14981eb0402028c0fd84c102c2279c3768639084625d2047c54f029a01942a6814b017e00f400e907f03aa02c4047831d04ce17d42d584950ae1023e0a6814b007a153c03281d5016241fc18e81d504c602d203bc06901b200fc2a7814d00ca15340a580bf007a007483f82bb02f61d5c100905902aa1c842fa85710cfe067c15e83c9072e328a01fc11f007e03fc007403f807e0904855403f807e09140bd806d0d361b4c08c812501fa047c091806900ee061c04780c70286040c1dd829f008e33a416783cf0802002c4ca890c811f008c10b8ce880ef00fc122817b0232049407e811f0a92182c0af829300d20afc722814322820f2c628838f011e01dc3bb8dba82bf01a407f815f0692081405181fb0da642744f3834125da15841bc415f81fe01a40a781c907760914369829f18a205ec6d28102823f06e488c803f01fa046408f81b900d24a9c1d4826b0c72057c00684a302f6040c1ae814e82f706e442e822682bf06e408f82da807f047c0dc803f0c1605641428548807f1eac07e8119037201a40af803f0286080400291190376032a0afc7ab0232047c0a788d7008a0074081817b223217d40e48245248903f608c811f037201a4148801d044a0a8c0af87ab02b244640e4806d07760aac83c836f01f90aae3d58159039206ee1228fbc82bf01a408f82a30522089408c801d0372057c0dd912d051615240e4860b0da642740b082630592109c7a682e483770aac2fa415f80d20a8c14881b903d6081c250815f056607a40e49119254e1e620afc15f05921b4a0afc14f06060bf40dc806901b20724674911902be10b423c828103763a1c1988d148547050c187912d055e032a148c00d1f71089608f8119037201a400e815d22320a4411282450da642ac15183bb053d0a8e131831c853f3d4407e4225844a0722148c143061e40dc896800e822b07ec306903f02ba403408a847e84770a8c11d4069838e49ac03490c300da003a13bd071257a0722034d0c30e0a01a401a426b80d60ca2034c06d04d606e414891bb0296053401e82770b46183496f841d00d204c49dc8c448523047c194426ba4d609ac06841af81d206ba135c73b1139097639d8f548423425c53a814c8243048417b42098d2a0a9a0ffc1eb02e5079e021806509de02ba0efc1c70da506ce1f38484830709ac04682d480ab0154700851f1c1102560c184b50129061618782c483070254061c6990173071c036409580fa07ac14182510b6e06449c78095130244b40618241009202e439f82f513f502560f58183012a5014046829f038e14040ef409583d60a0c2db82d100fa071c1778095109614020c1c1eb030a0a0c2dc81f3018601e62808078818719bc148409580da0914180407d83d609440c880c304220254161807c8187094404a82c303d60a640ff81f303ce418c0f586d4812b09440c881b30422030c0f581b3012a418c75140c3836602540f5820b04a206441638211041213fc12e81830f06030a108c73b218642ec054806c841316d4191409584a2064416381eb012a07d416680d0836707ac128819105f249aca2482f904a23e54120867524de0644935912d03d608441e7820903660a0c35484ed0e7616dc382875d208e0c2c203873f106e289c7ec842f0f1222f4422924f13b90be60f5825103220a6403ec73b0cd6430c03e86ca858701347ca40bb8c8202ec0a6418385860d3c0c142f79c460ccc71542c39d660ccc75640c381863b241aa8ed281870ccc1b88edc8007030c001406f80de000a160cf7d000506960d28002824f049c00141c18382000a15dc3990005021604280028027004c00142298452000a0dbc1b700050ab67e18002854f3fdc00142978ea6000a14ad05d00050316062800283cf079c00142918576000a141c3110005083e1078002822f045c0014237846e000a09dc13b000509ee475800284eb3bfc00142739b02000a137d107000509b68b1800284a748040014251a2ea000a124d189000508c646280028457405c00141f79f1e000a0f5c5eb000507962f4800283b317bc00141c78f36000a0e2c7a1000506f63198002837318c400141938c3e000a0c8c61d0005060e0fb8eaa82430d3c0fb8e20817b000c3cd812100063fec05280bc82fb037455640e984160824051809481bb037409880e901ba0a6a076c36d1dc503a600182930c3a03a484c8f8d029e000c0218fc50eb6047c7fd82bb09f20512074c003052614cc076817d01d201941c0814482fb0a4c06e853302f903b614980dd0a6605cc076817d9f4e07220b9cffb0005015609b8de51c02344402a8dee82cf15dc4654149828a0194074411d8006142c1c0811c828b000c7fd80e11f1e03a40a1869f11810476001861d11d620a429e8241235103e600180ef029e25b430e8f8d1ff6258c07040f389f203b627980e9800618747c681430eb50386001861d12a21d6c0a183a081bb03740f2814f2152000c1498f8f01bb000c149861d0c66037400182930c3a0e042fa84f709e22094835866b02910376001829301ba3fec27e83d081bb050c1db40d78482072206ad1570005032e29d82ac811f14ec0118b0c80ef36cc0c98b0c80b7032c306404ba32a000a01ac33f052228d200ac79f0007000c047801503aa02d43ab85dd030636c2001c00308c6023c02d801503aa) (ReplayFast.packedGroup 6 0x3b60ec80bd194903967d682b8813b02241e8906a812f017c28581910a7a06dc072809d200502260448359066238b2004c19102be49ec8d48097001a002414240eb8a1637c483540e1825232740cb8b908097058c02540a182de0d6c0b68168812f14a493540899a360d5468b4077829a052c032826480db0cf4199811c80731cf401f402f8a760612016c1c703b207ac016821106ae00e41ea86d2805b01dc03681eb03b200b404582010146025c050911f01fe3c3c8d48fcf12da0e3c31c802f011234ac0e38c8117662f745eb82eb15950286016808b03d6076405080e102421a7c07540e183b2003a050c1d903d600b404580a1001e037e34f803e814307ac0ec8148805b07640f5814f029a071c01681c900d61a7c260803f01e2069c0bd402d83b207ac0368077038e068c0a780c7029a447c07f82411e1e46a406f80ef01c218e498582b1005a028464088fd177d037e120904a80ef071c03681d900ee1b4c147808d014606d40d5839f029e053402390ae80ef005403681d900ee447c07f82411e1e46a406e814f029a038406380ef01be234408b8207139e485c83c40dd83b2037203bc06d007207ac0ec807703f60604007407783d607640a7814d0392225c0358a9105ae130435183c911a247b4861837901d901b60a881d900ee03fc102814d00da1b4c09b406d82a2076403b80ff040a0534202806d026f07242a3803e80db05440ec8077040a01b4861813682a30764102807701fe07ac0a8821100720cf20a8c14d0392151c075c0690e7901de00a8205029e03ac07881d900ee447c0d291dd080a49f203bc205029e03c40c8814d03b201dc42981c702a207240d3826a82a3069c0364077840a053c075820312da07ac0ec81a5212a038403b811f8062002a08bc1eb00620a0408b8c811de632fa03bc1d9040a053c846820312da053408380c703fa0f3c0f583f9178608f40e38281022e01dc30c897b172d01de1408c89197e06345bb403983b207ac01c807706e20ccc71681d9066600e40f58077023a076405181de80ef123c108825f034a1a7c39e80d900ee33a201cc1d906e20dcc0f581710072084469c403982e2053c0b0851703b20dcc199848f03aa05f40e1811f1a0600e424b8581109e1f5c0a881fd1a16054c0bb835b06c649f469241519a0605340a7851703aa081c6a0806706c205442f1411f83b205c4247817d03860dcc19982031a82123c0e4866b04ba1ddc08f417d82e2123c0e48161029e03c44d0417182c2076424781eb029105860ec8068826f00840dc814d075200841ab813706660cf209bc357067a04761b98d16805f0084395802f01c2023c036869906ae0eea070c0ed0e62036469c83591f4e3a3a01bc3ff23f500be070802f004204741a0803701b10476070802f0e56008403686991d220ccc744402f805e038601080dda1d204740704083823a17d2017c021005e03643988e87066606e4747805780ca4b7c34f403780ca1a7c0dc92de805f1cac047806d0d32085a010c1d91c12008405384fd005e1d5c01b87311d4100de11080dd07e600542088170805f008427e93ff0b8207640f28021014e055400a84110a320a040058c8102da093c1af81c10c062c72016cacb17ae3bcc5ee40218042076400a84110a3237fa010cd1103b200b41d98021029a02d40c781590326092412a4021805a0764010817d03ca364c0f18dff05920a6c01b8260805b0a740ec802102fa38240f28de5005e00b401b82611b2500b6331802d029a04dc14685471c06015c04187c11ece3e447e486eb07120a6c27b8e00827336f40eb8d92805f00bc0a6814f03b200840be80b5008a03bc0cf813903ba37fc706829b1ae223ec02a413983b202d40c981e50272382439681611bad067e0ec80b503ca0704109817d026e0874029c015001500de09b8213038209b410e800a805f0a740a6814f03b2008470481e5005e00847048de5006e32041b18d92806f00b40a68137051a151c701805701061f047b38f91006e0f9496d84f71b4d00be14e8137016a011409c818f02b2064c12480ef258e095c6f2802d005e20243e2808300a6015c88c8dd2805f197c7e486eb0c25008668881d9038a1cac7048137004213dc36484110a3200bc73c40218042076405a814d029e01140c981610e7900863958e09026e0084680802f1b4e13ac27b8da91b5a1a146f2819f123d00867048d1102aa071439581d9026e075c0f18dbd1bfe00bc208840b07623804010912d033f468c7ee41618a8a016a0aac1d9038e05f2076c15501da067c15f415581da05546aa83551ac1055619883591dc1013602681591e322482076c2e702c206ec0aa80d5034a01240bd909501d905ee0bd81a482ab389c4ff81bb02c212f41128a5b0f5605547d48db903ae377a112cfa901d906ee0b08d4d1ac2067e337849f0cde129406a4161866235340b0832b1ab905860b085ab02f61eac152815482f705842d1829482c327fc0afc0d5052a0124825863d0c723cbc2bc4155852607ac4ff412389f243a2090c0650289047e193837306b23b4207ec4112512103a068c0d102e603fa068c0d10186048205fc69900d9023e34a806c80ef147c1b88e9c807f00fc0a6814b0a9e00f489780770da6023413c4077807e153c0a680650a9a052c05f803d003a431c03480770206)))) (q (q (ReplayFast.packedGroup 6 0x5e408c92290286002c00a8029007200f4207841101fa049c3c8870501b2032c15a912d1f9500f6007832d025a006a01bc02f001e029c0a1803909fa13d427d83e302a60a9c02888ca805f002c00780a7002a00a401b87290f2a1e441ef80fd0792006e01483868017003c0538047002a015c0148039065a52940e690090396118c1a9801b0016052c01b8ff50e521e441ef8041078a10446c59055209a0f6c00bc04705360ad2005c0470052003c19694a5039a118c804809b014e005402b80390526050c19c800b037213f427c81150a2215141549349019619dc8168705207634ac18380f48017003c0538047294a00a40e684630672050c19681cb06a6402404d801500ae00e4149800b008613d42a39349007a032c3828017061634ac07a400b801e029c02394a50052073423183390286049419681cb06a6005401c82a70f220f141e78411024e1c143408377001613ec017400b808e005402b8087294a00a40e684630672041c0ca8fcb16660254005404784ea003a01fc00f05a6011c01f811680ef00e40078029016a00840d740578072003c1968193049208ac0bf8705004100e607c800f00520a5409b817300ae00e419681910742178c0ae809280db15dc14a40698322059c453405781e6003a020c85f210100fe9848102807305540074037829a003c74b8230801f00dc0208039013200a40688129052a06e40078057038e00fa01cc03701a206e400781190a26015c2a64037801e05340688029006e06441454037806e003c0a6854701a201a401c4037801e053405580d0801f00dc068800f0152023c01f4037801e00dc054400f8106003c03680b100da0104165873b010600ba036c08300d9010605286d300ee02bc02080b182862972020c0a50da602bc39d802901061a84020802e815f020c036807781a202940148077015706e41d440a98106003a052c0d10372014c0418029001e051c03b408381fe03440148082807b16d47d2400d801a00f411440a385ba03340df409f9d36122a04ad24f089e4d9a049c1391a2102460708dbe810f18ec0054053801217d2027c087009e064402984eb0379014e01880870a1606440de911d0be9013e0438191053a3e340278065007a014c27981bc80a702c401480ae809f0244027829d00a6348a048c29d0322069404386990cd6442c0de4087853a41ac0188091034a42f40434091853a41ac0b980910e720bb2048c1730eb60a740188091009e2462048c19111f2096c839408b801206f2043c75b03223e3447c81c880e307dc275826e809f0a74045804f221201c444f905e809f0a74045804f010e0a74027808b0d4e0694335910b02e5013e14e804f011601c40c88de700863e3401e8091015609cc05740918322022c03880431f1a00f4014817309e602c2021c1e709de010c01480b0809f022c027805281171d6c86a906a81130e0c0f7405d816a08844cf8da280a7069493481f6804f002402980270f09014e0fc808a804f00a4013812b038e07fc01482750069009e0048e0506ca13ec04f80a90b1a425c01480270012071c01880e5054e1a543668009054e0b8c028c671005d00de047906a806300240b9402d83e6022a014c009017a05340688641005a078414c90530456031c05d8283002a06f40c8912d1fe2017402880371e2600a486d8233006208ea01bc009038e00540de819100ba02f40168299225a034432081e124de0314204924d07b209f401b8fab01b21d7464080530746328a028c015001206f40c8805d017a00b414c912d01a2190482980bb029a0784035801d018a01440d5852480bb00240688641017a053401681e10532414c11580bb02063fc4896926f049900b600480bd01a202ec0a68641005a03a4022805d20f201ac0b98c2080bb0024068802d00ba02f40738015023d017600480d1041e0a0c780402d801202f406880bb029a190400a88d700ce00b40c48251002601f40d68297012a45e4307824b0482002c3ab8009018a0f3c0688641018e01744cd897b03b5017600480c5079e034432080c7038e01744bd81871c85017600481c7171a02447748edb0afa36ea016c009041e071c016805d1f42413492d405d8012031404483f904a600b40688641017a053446b81c7037a064407683e303a60b8402e8c210ce22b12044c02d001202f4062805101a2190400a84092856160c46891ed0062086411986d6805b002406280150456044c005400983b200240e3808f017e41ac7d4809302bd00260ec81c7012607ac0168035011200241d240978f2241aa049c1fb012d022e051809f0152025c0458aa90256024c87182a70f220302049c0a3012e2aa40fa820b0152024c75186d50f221e4c3ab83750dd208c438192228147071c045809702e600d204bc08b010a07640f587bf014a028c091804312a2096c88f875b20d64e5404b805f21ae3baa052c1d903d6071c1e880eb0069028e0ec800f03b207ac04587bf038e019434f803503b206e44608f8d052a038c801408b838e02f4052808b03d6051406f80a5017a071c05186d301ba003a0afc06d017e0e920a9c63d281d054686180190e09031606280d082930704095413782b224847f0804503ed04a62ba85f48243169c0e5411d82062ca47cc4117a4fa008414c8c831fb903c60c8850b0c9e41aa077c1d902e5) (q (ReplayFast.packedGroup 6 0x28da067c1c72185033600591b68197071c84840c9801604aa062c00b031503069e08000817f4c7c00040bd8dde000205dc7f1000102c60e392c6815f201c00040ad8e7e0002055c9e1000102a60648000814f4e0c00040a5a502000204fc1c72075026e00583928133002c7d64097801602b204ac0cd0001024e08680008123033c000408f8aba0002046c00b0201021e0a08000810b071c3804083838e1c1203ac075000101de09e800080e304fc000406d838e33ca034c1c7172d017e0e38bfa80b3071c591404d8dd62ff2025c1071afd00fe0e38001032233a40c982fa807b000c0b94001802a000411740358b8206f2000c00b147600d400580011e2200f47b99100807b00f40058059000100f60058001130e28f43b188bf020e1efc0ca83dd007a10d451d85c71ee6280c144800b07ba00f421a8009140600fc0ce870b09520a9a01ec00b010a2712000c00b010a27140e3800b000228d4520895913f600f44ee804d0886012c0958f4714360f74915883d10821fac408875902c6419c02f807d1e81017e00581c71406000452089eb06161ad413f82a08097071c005844f000228d4520895913f610d48148a1b069a0fe4231811b08e620ec41e8f050fd64b2c3ac819502c60f0c1e3804b0676471a026c00b13ba283c5ab883d0fd60e7201ec00b0002031c51a803d009a3bc40058085135e3c4402f403d801600040428101007a110ca2693e500d20d341fc941304e101a60058069089e0214063805f93720f7402f40698016113c00080c71de228d201ec00b0002031c51a803d089e3bc4005803d089e021406389b707ce017a01ec0c7009a002c042805f07ba00f202fc00b000228d448689c4809b112c01ec00b00b2277201ac00b038e000401a800b00020a4c01e83f108ea20ec7828a8104ea04aa01ec00b13ba002c0008293007a43144e2403d801600f416089fa807b071c0058001146a290417986eb007a1c1411b87571fb23a9201ec1c7001629040008a3512b22712012c02524ee126496440219892476a00fc06d00d2009425b906a803b007403480f125c9007628592c1066e0a1a000c173001628ec28581910002014c00e903f0f7d007600080038016014c285800903220a5488e921b01c6378c00e40018016020c0f28a3d0a160024000854b09720a5402b8dbd135a002c0cc89dc8003002c04180871c1e417c0f28a3d009e002428b801f00e200f409a900303960a54001804d09f20084000839b0b2e36f201ec00b20d61c2c083804f00ee145c02f8021000200f45728a8113b901c6005810b0972400c0384087838e002c5208791012e13c40984083801200cc6fb850b0322020c23493130769020e0058f7300de01dc24d81f7034a031c07b86e313f6002c1f882231c8e26d203bc015045d019e0c89190809b181c026405d8322224a02bc15d024101560e38fa080a3071c366404b80120832024c1c71661011e00a8cb280871d0c89240418016021201fc419046900f60058a028073236c217804a805f05ac3ef40218042025c707402180160084017812b03c2142c0c882470c1a00de014801b091900be83586950a160084014817309ee0ab433582950e6a42ec83885870e9601b40fb819123221e540208f588053014c0b9402182e600760f2809c8037192c31e800902ba142c2a5906b00ce048419b8fb509361ce4156903d03ed006602490ae802f18a40cc85d302d618640978413013e3d6c3bb8164801f113c06991b28017071c0238057005200e414994a5002a002c0a7801700320f8c007807700360744207809114b22e04498852d02661cb470c401b8016005c01c801907c60534092817908c64dd4338866f00a9003e023800b029a049400c8179002e053c00a8057005200e4149800f065a52940e688a92012072c08e846302b64dd4336867120aa017420885b08033005c005814d024a053c02380570072003c19694a50052023400c81cd115240240e5815d023a118c0ad833b00821d5c0d081088033003c00b86c1011a002c0a7814d00ae00e4014801b08c600740d78d5b016a2e042a3834d12fe006200ec463011a015c01c800f09e213dc13b807707ee44343c88eef0669006e005814f005200e4149801b008a024a00dc00b029a0494007832d002e1b047c1808d029e031c08c8047002a015c01480390526529400e8103094e008427881bd035e183c0b180b502ae46bc13183cf003645c40a884491c0a177c5c694a1196a2a7458a4021801e0cb4005814d0232005c0468039094e015c0a78103024a1b047c1827700ee098c00dc00b00a9005e005814d024a04640a7804700ae00e4007832d002e00fc00d80211f063dc431c82f101ae129a010c14d0232053c02b803900420fdc95d826902050086007803900ae053c0a68119007e049403b81170e0a0c2442f83af05b1006e0a68125029e00e4007832d294a00a40e688a92012072c0ae811d14c20ef419d83ab008200841c6401780160534092814f008e005402b80290072003c19694a502f2006c0e688a903960474231815b0082246400b401b808e002c0a6812502f2005402b80290036118c01780fd0f2224641e0402f829a04940bc802900720a4c15884c901e9006e014801a80170054014800f014e002c231801b881e006a005c037008e00bc00780a7024a) (ReplayFast.packedGroup 6 0x10c41b481f1068a0d1c889803b00ea212442887a50f4e1ecc7e486e50151001e001800516f10006001800500022afc77e8003000a000455f8173000600142d4813b02c6001c030806300160d3423184c9156a0f341be809b0f223f2c098804880170014005800d800601a2003c0030276058c002800700d2002e00581490026038a005c003000a2de45b683f108ea4cb44994007871616a4055806b065e41aa002c007046e00143ab800d0016383405880df0ea2086c608400d800e001403780831c11002e037800780160fc4000800515b2001c23a883d102a20ec40e800d0c76003c0478b1300260324234940b15c2113400b88a30629005e16e807700e24f82007c0e3000f000402c4005800e0fc4002800d1bee0222006c7e1216d0016002819101ea226a005c0011605001600082c100b2003c002400780020b04581400581920b04000800508c23cb411f80070eae0dbc04f84430c9a002c866833b07620154187807f1a462b32005c1950ba60b040ea8163018a489c00583f1265d002e000802315f1001e796819508c24f1c2e982c103aa001c221834d00160fdc1d8864d20aa0f3c00081d502c6031406b837d03da0c3c3f080cf13be20fc69184751585002e1a692ef122d001e16081d5016a00040ed8b131b46023c06e4005800e0b0445f81d50f7e332c04c810502ea073c234800b000a1d5c13180e0800b0014221826314d9001600081d50009001e0ea82c10f7e22fc6658099015900160ed840b10063872000c00507e211d441e87eb015e37f46718003000a0fc46fe8b8d000e11d441f8683107a1fac41d882b0002084c0ea8f7700260a540278c3f019204dc5ec844d0ba6003405084430676098c12c8c98801b0fc421a934b00e20852002c00704ea000c5bc80070002001400682e9011e32cc14a80f5003a18f431c8024801b032465d85d30002406c6308d8319160f842d9819b0ec6104c017400781c60012000c007001a00040418213011a0254659804d1ae900060068007165632ec2ef816b1ca21fb443480030c322de40c8940b043e30b43718000801b2ff4003cb2b07e211d46fe883d0fd602946718007000a038c2e980130191001e00183f1000a37f45c68b2b08ea20f43f580a519c6001c05f85fd0bf621043e9809501c620ec438800d03ca032445f87bf020e0654043859b00e612a401b8294801b0fc46fe8b2b08ea20f43f580a502e6338a003c3f11bfa3042002c0b7218a01b2001c22d0006001c0c98041002e003400f8199063200840de800500520a5402b848d0972018400d400580821c240c9850b146606642e9858d045a058c002829500b615b40ac804323b616a406d8dcb1c1e12e43ee87770b223702002d009000a12e43ad402984da04ec3ab901d1b95008600f8015063203c200fc193003d003600b80070326003400fc27b0291003631480070082005c0068293003e0084083809311821ca453740219cbe3c2a00fc00700820054545400d80820a4c00a82950a1628cc0278193045a4c940518159008605240339233031e18a45458a6f01a604445314007800e003400f80c906320054581401f84ea005e0718002801b000c003800d002e1ca4233801f0526309c071401f84ea002419280e91c6a0e1458d4017800e000c526801701de023c589401781920d9400b80290525005e19280091c6a030c10480b8801b293400a8b03001a2bdc1ee847510763c1496680c9001f09d4071400d821e0324314844f001a105c31d843115e62b841a683f90126029c06987fb15ca0fbc410870b159a0c7c9a4833b22fa09f401681831ed1003608780c901022b82001c007000603ac02080588007001c02c80150326000c13d8149016e00e49af4003832600d4116807b001a346400180ec801b0754006809701ce01943ad80ec800f001c109800f01da005c029817301d9005e0b9850b0322002400b911d0139005e0c880e520e6096c0fb400f800e084c00a801f011a03bc00980c9002e2a8c0078cba802f186400b8a8b14d6113c05d401f84ea032400f801501aa18a4595803d004203c201ec5d50c3602440528d750fe6146c894806c8043113c0608c0919c6186405d401f8196020c0c881f724be13ac0b94007802a001c00f80f1000e02dc00fc0ed003e09d4064401f81f602cc438844f0c524b64083801f20be1ca43ae854f095203048de8ce2803f03ec053844f018230e2003c015000e08b401e40078a16064411680d1001203d4003807d26a64f7c02e90730f220332003c0d1019203cc0648629086a02f414a8007018e007c394905f20d6255c3a384b70049007e1218f37224d001e064862901ea0a548148435017a013c0c880d521321bdc00f802100ce2e8c61480070096017a07ac0f7093607da079c50b009e06445e08cbb0c32406c4798c6119161a24202811b067645f461681630e9e029c7378f2a81a3013c13a80c901a22a2c00b8cba81a318a421a80bd20524d7c02f8107150a298c3328a6e80bf10d4785404d809a1754068805e81e3023c65940a3802600f2000c0a300010226044800081db071c19f800081d7071c55640e9838e07a2005c00b0471039e0058d2c81cb002c15b40e386f6000203dc07b000103860e3830a81bf071c12b40dd838e0982040c0810001035e005883881a7237c00040d1838e))) (q (ReplayFast.packedGroup 3 0x360018001001e0024003800d002a009c3218863010a1e44234827303620a9c30780d909da023c0568e01008e26740d980c7008a147454e8b1a802b3dcc00140138002022c0018015001203247b9803f0b8e3812007c0011e22000a004c009000100360208000800f0644045800180060004019400380060004529800d0062001a005c027117e1efc0ba92e50a8e06a403c80190159001607681730002002407180ea800300540018005000201a4003c003011e2e12000c003000a00044cd8517171a001c001806900060fc42ef8475061a038c41e883f102a208c43387e10d061e3c4878b610d561abc0b6892905be) (q (ReplayFast.packedGroup 1 0x21400686e9002611a400280270f2224fc0d88da500a20362005c0090002002c001400d8002000c004800b0026000400380090006009c006802b0021) (ReplayFast.packedGroup 0 0xa000c4c38000800b001c007800900060004005864310c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35740 : (runProg 6 (evenMask 217) (s35740,get4 s35740 0) p35740).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h62 h64 h80 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s35740 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z606,(R Z4819 u106 106),Z606,Z606⟩,⟨Z1450,Z5469,Z1450,Z1450⟩,⟨(R u45 Z2302 45),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z163,Z3741,Z163,Z163⟩,⟨Z953,Z4996,Z953,Z953⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5648 u62 62) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z7640 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z297,Z4202,Z297,Z297⟩,⟨Z1131,Z5144,Z1131,Z1131⟩,⟨(R Z1866 u104 104),(R (R Z6752 u24 24) u88 88),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R Z2781 u126 126)⟩,⟨⟨Z496,(R Z4654 u106 106),Z496,Z496⟩,⟨Z1349,Z5273,Z1349,Z1349⟩,⟨Z2156,(R (R Z7068 u16 16) u80 80),Z2156,Z2156⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z715,Z4853,Z715,Z715⟩,⟨(R u93 Z1484 93),Z5521,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z183,Z3813,Z183,Z183⟩,⟨Z992,(R Z5038 u106 106),Z992,Z992⟩,⟨(R Z1760 u106 106),(R (R Z5700 u62 62) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2614 113),(R (R Z7675 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z334,Z4290,Z334,Z334⟩,⟨(R Z1170 u24 24),(R (R Z5185 u62 62) u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u40 Z1937 40),(R (R Z6790 u16 16) u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u103 Z2829 103)⟩,⟨⟨Z529,Z4738,Z529,Z529⟩,⟨Z1381,Z5336,Z1381,Z1381⟩,⟨Z2214,(R (R Z7198 u16 16) u80 80),Z2214,Z2214⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4899 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2510 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1023,Z5075,Z1023,Z1023⟩,⟨Z1815,(R (R Z5741 u62 62) u126 126),Z1815,Z1815⟩,⟨Z2664,Z7721,Z2664,Z2664⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4394 u106 106),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1254,Z5218,Z1254,Z1254⟩,⟨(R u103 Z2015 103),Z6830,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z555,(R Z4761 u106 106),Z555,Z555⟩,⟨Z1406,(R (R Z5371 u62 62) u126 126),Z1406,Z1406⟩,⟨Z2242,(R (R Z7298 u16 16) u80 80),Z2242,Z2242⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z908,Z4948,Z908,Z908⟩,⟨(R u93 Z1591 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),Z7558,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z281,(R (R Z4115 u62 62) u126 126),Z281,Z281⟩,⟨(R u29 Z1056 29),(R (R Z5113 u62 62) u126 126),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1834,(R Z5798 u106 106),Z1834,Z1834⟩,⟨(R Z2731 u125 125),Z7782,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4506 u62 62) u126 126),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1323,(R (R Z5245 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u40 Z2048 40),Z6869,(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u60 Z3008 60)⟩,⟨⟨Z575,Z4785,Z575,Z575⟩,⟨(R u60 Z1423 60),Z5408,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2259 60),Z7389,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z613 u80 80),Z4829,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1461 u124 124),(R (R Z5479 u62 62) u126 126),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2315 109),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z167,Z3760,Z167,Z167⟩,⟨Z969,Z5007,Z969,Z969⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5659,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2586 49),(R (R Z7647 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z302,Z4218,Z302,Z302⟩,⟨Z1141,Z5152,Z1141,Z1141⟩,⟨Z1871,Z6769,Z1871,Z1871⟩,(R Z2786 u126 126)⟩,⟨⟨Z506,(R (R Z4686 u62 62) u126 126),Z506,Z506⟩,⟨Z1354,(R Z5293 u106 106),Z1354,Z1354⟩,⟨Z2160,(R (R Z7079 u16 16) u80 80),Z2160,Z2160⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3570,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z721 u77 77) u80 80),Z4859,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),(R (R Z7450 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z187,Z3823,Z187,Z187⟩,⟨Z999,Z5047,Z999,Z999⟩,⟨Z1765,Z5712,Z1765,Z1765⟩,⟨Z2628,(R (R Z7685 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z341 103),Z4315,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1174,Z5197,Z1174,Z1174⟩,⟨Z1956,Z6803,Z1956,Z1956⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z539,Z4746,Z539,Z539⟩,⟨Z1385,Z5347,Z1385,Z1385⟩,⟨Z2223,(R (R Z7229 u24 24) u88 88),Z2223,Z2223⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4916,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,Z5588,Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z7496,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z250,(R (R Z4041 u62 62) u126 126),Z250,Z250⟩,⟨Z1030,Z5083,Z1030,Z1030⟩,⟨Z1821,Z5756,Z1821,Z1821⟩,⟨Z2673,Z7734,Z2673,Z2673⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4416 u62 62) u126 126),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 Z1266 29),(R Z5228 u106 106),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z6841,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,(R u113 Z2934 113)⟩,⟨⟨Z559,Z4769,Z559,Z559⟩,⟨Z1410,Z5377,Z1410,Z1410⟩,⟨Z2246,(R (R Z7303 u16 16) u80 80),Z2246,Z2246⟩,Z3361⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z923,Z4961,Z923,Z923⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5615 u62 62) u126 126),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2532 49),(R (R Z7572 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z285,Z4130,Z285,Z285⟩,⟨(R u93 Z1077 93),Z5118,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,(R (R Z5812 u62 62) u126 126),Z1838,Z1838⟩,⟨Z2747,Z7824,Z2747,Z2747⟩⟩,⟨⟨Z471,(R (R Z4546 u62 62) u126 126),Z471,Z471⟩,⟨Z1333,Z5253,Z1333,Z1333⟩,⟨(R u40 (R Z2052 u39 39) 40),(R (R Z6932 u16 16) u80 80),(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,Z3041⟩,⟨⟨Z585,Z4790,Z585,Z585⟩,⟨Z1427,Z5433,Z1427,Z1427⟩,⟨Z2273,(R (R Z7404 u16 16) u80 80),Z2273,Z2273⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z617 u80 80),Z4838,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1465 u124 124),(R (R (R Z5492 u62 62) u106 106) u126 126),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2330 45),(R (R Z7434 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z175,Z3765,Z175,Z175⟩,⟨Z980,Z5015,Z980,Z980⟩,⟨Z1723,(R (R Z5670 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u49 Z2590 49),(R (R Z7655 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z317,(R (R Z4246 u62 62) u126 126),Z317,Z317⟩,⟨(R Z1145 u88 88),Z5161,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u103 Z2816 103)⟩,⟨⟨(R Z510 u106 106),(R (R Z4702 u62 62) u126 126),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1358,Z5299,Z1358,Z1358⟩,⟨Z2197,(R (R Z7189 u16 16) u80 80),Z2197,Z2197⟩,(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z746 u13 13) u16 16),(R Z4869 u106 106),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1501 29),(R Z5544 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u128 Z2473 128),(R (R Z7458 u16 16) u80 80),(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨Z191,Z3854,Z191,Z191⟩,⟨Z1009,Z5062,Z1009,Z1009⟩,⟨Z1789,Z5719,Z1789,Z1789⟩,⟨(R u60 Z2643 60),Z7694,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u103 Z345 103),Z4346,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1191,Z5204,Z1191,Z1191⟩,⟨Z1968,(R (R Z6818 u24 24) u88 88),Z1968,Z1968⟩,(R u40 Z2852 40)⟩,⟨⟨Z544,Z4752,Z544,Z544⟩,⟨Z1394,Z5358,Z1394,Z1394⟩,⟨Z2230,(R (R Z7235 u24 24) u88 88),Z2230,Z2230⟩,Z3325⟩⟩,⟨⟨⟨Z87,Z3641,Z87,Z87⟩,⟨Z883,Z4932,Z883,Z883⟩,⟨(R u29 Z1564 29),Z5594,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z263,Z4050,Z263,Z263⟩,⟨(R Z1037 u88 88),Z5093,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u40 Z1825 40),(R Z5770 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2678 u124 124),Z7739,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z406,(R Z4442 u106 106),Z406,Z406⟩,⟨(R u93 Z1287 93),Z5235,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6846,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u60 Z2962 60)⟩,⟨⟨Z563,Z4773,Z563,Z563⟩,⟨Z1414,Z5386,Z1414,Z1414⟩,⟨(R u60 Z2250 60),(R (R Z7332 u24 24) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z929,Z4979,Z929,Z929⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5623 u62 62) u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z7583,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z289,Z4150,Z289,Z289⟩,⟨Z1091,Z5123,Z1091,Z1091⟩,⟨Z1852,(R (R (R Z5845 u62 62) u106 106) u126 126),Z1852,Z1852⟩,(R Z2756 u62 62)⟩,⟨⟨Z477,(R (R Z4582 u62 62) u126 126),Z477,Z477⟩,⟨Z1341,(R Z5261 u106 106),Z1341,Z1341⟩,⟨(R u45 Z2090 45),(R (R Z6939 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z591 u16 16),Z4802,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1432 60),Z5439,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z7412 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z694 u13 13) u16 16),Z4845,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5501 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),(R (R Z7439 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z179,Z3793,Z179,Z179⟩,⟨Z986,Z5025,Z986,Z986⟩,⟨Z1750,(R (R (R Z5691 u62 62) u106 106) u126 126),Z1750,Z1750⟩,⟨(R u113 Z2604 113),(R (R Z7670 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4266,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1160,(R Z5174 u106 106),Z1160,Z1160⟩,⟨(R u40 Z1925 40),(R (R Z6786 u16 16) u80 80),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u127 (R u103 Z2821 103) 127)⟩,⟨⟨Z519,(R (R Z4715 u62 62) u126 126),Z519,Z519⟩,⟨Z1369,Z5316,Z1369,Z1369⟩,⟨Z2210,(R (R Z7193 u16 16) u80 80),Z2210,Z2210⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z771 u77 77) u80 80),(R Z4884 u106 106),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5557 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3861,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R Z1015 u24 24),Z5067,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u103 Z1798 103),(R Z5734 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u60 Z2648 60),Z7716,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z354,Z4374,Z354,Z354⟩,⟨(R Z1197 u88 88),Z5212,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1972 u104 104),(R (R Z6823 u24 24) u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u128 Z2871 128)⟩,⟨⟨Z548,Z4756,Z548,Z548⟩,⟨Z1401,(R Z5366 u106 106),Z1401,Z1401⟩,⟨(R Z2237 u111 111),Z7278,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3651,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z904,Z4941,Z904,Z904⟩,⟨(R u93 Z1581 93),(R Z5601 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2524 49),Z7519,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z273,Z4086,Z273,Z273⟩,⟨(R Z1041 u88 88),(R (R Z5100 u62 62) u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u40 Z1829 40),Z5779,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2708 113),Z7754,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4463 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1304,(R Z5240 u106 106),Z1304,Z1304⟩,⟨(R u40 Z2044 40),Z6854,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨Z568,Z4779,Z568,Z568⟩,⟨Z1418,(R (R (R Z5401 u62 62) u106 106) u126 126),Z1418,Z1418⟩,⟨Z2255,(R (R Z7341 u24 24) u88 88),Z2255,Z2255⟩,Z3422⟩⟩,⟨⟨⟨Z158,Z3724,Z158,Z158⟩,⟨Z933,Z4986,Z933,Z933⟩,⟨(R u128 Z1639 128),(R (R (R Z5636 u62 62) u106 106) u126 126),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2556 113),(R (R Z7633 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z293,(R (R Z4182 u62 62) u126 126),Z293,Z293⟩,⟨(R Z1117 u24 24),Z5139,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1859,(R (R Z5864 u62 62) u126 126),Z1859,Z1859⟩,Z2772⟩,⟨⟨Z485,(R (R Z4614 u62 62) u126 126),Z485,Z485⟩,⟨Z1345,(R (R Z5266 u62 62) u126 126),Z1345,Z1345⟩,⟨(R Z2133 u106 106),Z6982,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u60 Z3060 60)⟩,⟨⟨Z599,Z4809,Z599,Z599⟩,⟨Z1442,(R Z5457 u106 106),Z1442,Z1442⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7419 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z607,(R (R Z4824 u62 62) u126 126),Z607,Z607⟩,⟨Z1451,(R (R Z5471 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u45 Z2306 45),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z164,Z3756,Z164,Z164⟩,⟨Z960,Z4997,Z960,Z960⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5653,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),(R (R Z7641 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z298,Z4206,Z298,Z298⟩,⟨Z1138,(R (R Z5146 u62 62) u126 126),Z1138,Z1138⟩,⟨(R Z1867 u104 104),Z6755,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2782 u126 126)⟩,⟨⟨Z497,(R (R (R Z4666 u62 62) u106 106) u126 126),Z497,Z497⟩,⟨Z1350,(R (R Z5275 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2157,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z2157,Z2157⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z718 u77 77) u80 80),Z4854,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1485 93),Z5522,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2381 u106 106) u126 126),(R (R Z7446 u16 16) u80 80),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨Z184,Z3814,Z184,Z184⟩,⟨Z993,(R (R (R Z5040 u62 62) u106 106) u126 126),Z993,Z993⟩,⟨Z1761,(R (R Z5703 u62 62) u126 126),Z1761,Z1761⟩,⟨(R u113 Z2615 113),(R (R Z7676 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4306 u62 62) u126 126),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1171 u24 24),(R (R Z5188 u62 62) u126 126),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u40 Z1940 40),(R (R Z6794 u24 24) u88 88),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z531,Z4739,Z531,Z531⟩,⟨Z1382,(R (R Z5338 u62 62) u126 126),Z1382,Z1382⟩,⟨Z2217,(R (R Z7199 u16 16) u80 80),Z2217,Z2217⟩,(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4908,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1024,Z5077,Z1024,Z1024⟩,⟨Z1818,(R (R Z5745 u62 62) u126 126),Z1818,Z1818⟩,⟨Z2666,Z7723,Z2666,Z2666⟩⟩,⟨⟨Z380,Z4398,Z380,Z380⟩,⟨(R u29 Z1255 29),(R (R Z5220 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2016 103),Z6834,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u113 Z2927 113)⟩,⟨⟨Z556,Z4764,Z556,Z556⟩,⟨Z1407,Z5373,Z1407,Z1407⟩,⟨Z2243,(R (R Z7300 u16 16) u80 80),Z2243,Z2243⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3694,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z920,(R (R Z4950 u62 62) u126 126),Z920,Z920⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5608,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2529 49),(R (R Z7567 u24 24) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z282,(R (R Z4116 u62 62) u126 126),Z282,Z282⟩,⟨(R u29 Z1057 29),Z5115,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u40 Z1835 40),(R (R (R Z5800 u62 62) u106 106) u126 126),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2734,Z7818,Z2734,Z2734⟩⟩,⟨⟨Z459,(R (R Z4507 u62 62) u126 126),Z459,Z459⟩,⟨Z1327,Z5247,Z1327,Z1327⟩,⟨(R u40 Z2049 40),Z6871,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u60 Z3009 60)⟩,⟨⟨Z579,Z4786,Z579,Z579⟩,⟨Z1424,(R (R Z5410 u62 62) u126 126),Z1424,Z1424⟩,⟨Z2260,(R (R Z7398 u16 16) u80 80),Z2260,Z2260⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z614 u80 80),(R Z4831 u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1462 u124 124),(R Z5488 u106 106),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2322 109),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z172,Z3762,Z172,Z172⟩,⟨Z970,(R (R Z5010 u62 62) u126 126),Z970,Z970⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5661 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z7648 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z305,(R Z4226 u106 106),Z305,Z305⟩,⟨(R Z1142 u88 88),(R (R Z5155 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6770,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2787⟩,⟨⟨(R Z507 u106 106),(R (R Z4687 u62 62) u126 126),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1355,(R Z5294 u106 106),Z1355,Z1355⟩,⟨Z2162,(R (R Z7107 u24 24) u88 88),Z2162,Z2162⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z722 u77 77),(R Z4861 u106 106),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1493 93),Z5537,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R (R Z7454 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z188,Z3824,Z188,Z188⟩,⟨Z1003,(R (R Z5049 u62 62) u126 126),Z1003,Z1003⟩,⟨(R Z1786 u39 39),Z5713,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u60 Z2633 60),Z7688,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u103 Z342 103),Z4318,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1186,Z5198,Z1186,Z1186⟩,⟨Z1957,(R (R Z6806 u24 24) u88 88),Z1957,Z1957⟩,Z2840⟩,⟨⟨Z541,Z4747,Z541,Z541⟩,⟨Z1388,Z5348,Z1388,Z1388⟩,⟨Z2224,(R (R Z7231 u24 24) u88 88),Z2224,Z2224⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4917,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z5589,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z7498,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z255,(R (R Z4042 u62 62) u126 126),Z255,Z255⟩,⟨Z1031,Z5084,Z1031,Z1031⟩,⟨Z1822,Z5757,Z1822,Z1822⟩,⟨(R Z2675 u124 124),Z7735,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4426,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1267 29),Z5230,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z6842,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,(R u113 Z2939 113)⟩,⟨⟨Z560,Z4770,Z560,Z560⟩,⟨Z1411,Z5378,Z1411,Z1411⟩,⟨Z2247,(R (R Z7304 u16 16) u80 80),Z2247,Z2247⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3712,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z924,(R (R Z4964 u62 62) u126 126),Z924,Z924⟩,⟨Z1606,(R Z5618 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2549 113),(R (R Z7573 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z286,Z4134,Z286,Z286⟩,⟨(R u93 Z1082 93),(R Z5120 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1846,(R Z5838 u106 106),Z1846,Z1846⟩,⟨Z2750,Z7830,Z2750,Z2750⟩⟩,⟨⟨Z472,(R (R Z4547 u62 62) u126 126),Z472,Z472⟩,⟨Z1335,Z5254,Z1335,Z1335⟩,⟨(R u40 (R Z2053 u39 39) 40),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,(R u127 Z3042 127)⟩,⟨⟨(R Z587 u16 16),(R (R Z4797 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 Z1428 60),Z5434,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2275,(R (R Z7405 u16 16) u80 80),Z2275,Z2275⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z671,Z4840,Z671,Z671⟩,⟨(R u29 Z1468 29),Z5494,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),(R (R Z7435 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z176,Z3767,Z176,Z176⟩,⟨Z983,Z5016,Z983,Z983⟩,⟨Z1735,Z5675,Z1735,Z1735⟩,⟨(R u49 Z2591 49),(R (R Z7656 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4247 u62 62) u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1146,(R (R Z5163 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6782 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2817⟩,⟨⟨(R Z511 u106 106),(R (R Z4703 u62 62) u126 126),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1359,(R (R Z5301 u62 62) u126 126),Z1359,Z1359⟩,⟨Z2198,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z2198,Z2198⟩,(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z747 u13 13) u16 16),Z4872,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1502 29),Z5546,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R Z7459 u16 16) u80 80),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z192,Z3858,Z192,Z192⟩,⟨(R Z1010 u24 24),Z5063,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1791 u39 39),(R (R Z5723 u62 62) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u60 Z2645 60),Z7698,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4362 u62 62) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1193,(R (R Z5206 u62 62) u126 126),Z1193,Z1193⟩,⟨Z1969,(R (R Z6819 u24 24) u88 88),Z1969,Z1969⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z545,Z4753,Z545,Z545⟩,⟨Z1395,Z5359,Z1395,Z1395⟩,⟨Z2231,Z7243,Z2231,Z2231⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z894,(R (R Z4935 u62 62) u126 126),Z894,Z894⟩,⟨(R u29 Z1565 29),(R (R Z5596 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2519 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z264,Z4062,Z264,Z264⟩,⟨(R Z1038 u88 88),(R Z5095 u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1826,(R (R (R Z5772 u62 62) u106 106) u126 126),Z1826,Z1826⟩,⟨(R Z2679 u124 124),Z7748,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4445,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1292 93),Z5236,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2041 40),Z6850,(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z564,Z4775,Z564,Z564⟩,⟨Z1415,(R (R Z5388 u62 62) u126 126),Z1415,Z1415⟩,⟨(R u60 Z2252 60),(R (R Z7334 u24 24) u88 88),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3395⟩⟩,⟨⟨⟨Z141,Z3718,Z141,Z141⟩,⟨Z930,Z4980,Z930,Z930⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5632 u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2553 113),Z7590,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z290,Z4154,Z290,Z290⟩,⟨Z1095,(R (R Z5125 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1853,(R (R (R Z5848 u62 62) u106 106) u126 126),Z1853,Z1853⟩,Z2763⟩,⟨⟨Z478,(R (R Z4583 u62 62) u126 126),Z478,Z478⟩,⟨Z1342,Z5262,Z1342,Z1342⟩,⟨(R u109 Z2121 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 Z3054 60)⟩,⟨⟨Z593,Z4803,Z593,Z593⟩,⟨(R u60 Z1433 60),(R (R Z5441 u62 62) u126 126),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7416 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3533,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z695 u13 13) u16 16),(R (R Z4847 u62 62) u126 126),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z5504 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2338 45),(R (R Z7440 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z180,Z3794,Z180,Z180⟩,⟨Z988,(R (R Z5027 u62 62) u126 126),Z988,Z988⟩,⟨Z1751,Z5693,Z1751,Z1751⟩,⟨(R u113 Z2605 113),(R (R Z7671 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z331,Z4274,Z331,Z331⟩,⟨Z1161,(R (R (R Z5176 u62 62) u106 106) u126 126),Z1161,Z1161⟩,⟨(R u40 Z1927 40),(R (R Z6787 u16 16) u80 80),(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R u127 Z2822 127)⟩,⟨⟨Z522,(R (R Z4716 u62 62) u126 126),Z522,Z522⟩,⟨Z1370,Z5318,Z1370,Z1370⟩,⟨Z2211,(R (R Z7195 u16 16) u80 80),Z2211,Z2211⟩,(R u128 (R u127 Z3298 127) 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z4887 u62 62) u106 106) u126 126),(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨(R u29 Z1508 29),(R Z5567 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3863,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1017,Z5068,Z1017,Z1017⟩,⟨Z1800,(R (R (R Z5736 u62 62) u106 106) u126 126),Z1800,Z1800⟩,⟨Z2651,Z7718,Z2651,Z2651⟩⟩,⟨⟨(R u40 Z357 40),Z4378,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R Z1198 u88 88),Z5213,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1973 u104 104),(R (R Z6824 u24 24) u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u128 Z2877 128)⟩,⟨⟨Z550,Z4757,Z550,Z550⟩,⟨Z1402,Z5367,Z1402,Z1402⟩,⟨(R Z2238 u111 111),Z7284,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3675,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z905,Z4942,Z905,Z905⟩,⟨(R u93 Z1582 93),Z5602,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2525 49),Z7549,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z275,(R Z4094 u106 106),Z275,Z275⟩,⟨Z1042,Z5104,Z1042,Z1042⟩,⟨(R u40 Z1830 40),(R (R Z5781 u62 62) u126 126),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2713 113),Z7760,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4464 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,Z5241,Z1307,Z1307⟩,⟨(R u40 Z2045 40),Z6863,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z569,Z4780,Z569,Z569⟩,⟨Z1419,Z5403,Z1419,Z1419⟩,⟨(R u60 Z2256 60),Z7350,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3427⟩⟩,⟨⟨⟨Z159,Z3733,Z159,Z159⟩,⟨Z934,(R (R Z4989 u62 62) u126 126),Z934,Z934⟩,⟨(R u128 Z1645 128),Z5638,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2557 113),(R (R Z7636 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z294,(R (R Z4183 u62 62) u126 126),Z294,Z294⟩,⟨(R Z1119 u24 24),(R Z5141 u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1860,(R (R Z6716 u16 16) u80 80),Z1860,Z1860⟩,Z2773⟩,⟨⟨Z486,(R (R Z4615 u62 62) u126 126),Z486,Z486⟩,⟨Z1346,(R Z5270 u106 106),Z1346,Z1346⟩,⟨Z2150,Z6987,Z2150,Z2150⟩,(R u60 Z3061 60)⟩,⟨⟨Z600,(R (R Z4811 u62 62) u126 126),Z600,Z600⟩,⟨Z1444,Z5460,Z1444,Z1444⟩,⟨(R u45 Z2297 45),(R (R Z7420 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z611,Z4826,Z611,Z611⟩,⟨Z1453,(R Z5474 u106 106),Z1453,Z1453⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩⟩,⟨⟨Z165,Z3758,Z165,Z165⟩,⟨Z967,(R (R Z5000 u62 62) u126 126),Z967,Z967⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5654,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z7645 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z299,Z4210,Z299,Z299⟩,⟨Z1139,Z5148,Z1139,Z1139⟩,⟨(R Z1869 u104 104),(R (R Z6764 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R Z2784 u126 126)⟩,⟨⟨Z499,(R (R (R Z4667 u62 62) u106 106) u126 126),Z499,Z499⟩,⟨Z1351,(R (R Z5283 u62 62) u126 126),Z1351,Z1351⟩,⟨Z2158,(R (R Z7071 u16 16) u80 80),Z2158,Z2158⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z719 u77 77) u80 80),Z4855,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1486 93),Z5523,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z185,Z3820,Z185,Z185⟩,⟨Z997,Z5042,Z997,Z997⟩,⟨(R Z1762 u106 106),Z5708,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2616 113),(R (R Z7679 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4307 u62 62) u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1172 u24 24),Z5195,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,Z6797,Z1943,Z1943⟩,(R u127 Z2831 127)⟩,⟨⟨Z534,Z4742,Z534,Z534⟩,⟨Z1383,Z5341,Z1383,Z1383⟩,⟨Z2218,(R (R Z7227 u24 24) u88 88),Z2218,Z2218⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4911,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1532 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3881,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1025,Z5079,Z1025,Z1025⟩,⟨(R u40 Z1819 40),(R (R Z5748 u62 62) u126 126),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2667,Z7724,Z2667,Z2667⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4414 u62 62) u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1260 29),Z5224,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2019 103),Z6836,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u113 Z2928 113)⟩,⟨⟨Z557,(R (R Z4766 u62 62) u126 126),Z557,Z557⟩,⟨Z1408,(R Z5375 u106 106),Z1408,Z1408⟩,⟨Z2244,(R (R Z7301 u16 16) u80 80),Z2244,Z2244⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z921,Z4953,Z921,Z921⟩,⟨(R u93 Z1593 93),(R Z5610 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),(R (R Z7568 u24 24) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z283,Z4122,Z283,Z283⟩,⟨(R u93 Z1070 93),Z5116,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1836 40),(R (R Z5805 u62 62) u126 126),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2738,Z7820,Z2738,Z2738⟩⟩,⟨⟨Z465,(R (R Z4508 u62 62) u126 126),Z465,Z465⟩,⟨Z1329,Z5248,Z1329,Z1329⟩,⟨(R u40 Z2050 40),(R (R Z6886 u16 16) u80 80),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u127 Z3037 127)⟩,⟨⟨Z580,Z4788,Z580,Z580⟩,⟨Z1425,(R (R Z5413 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u60 Z2261 60),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z615,Z4834,Z615,Z615⟩,⟨(R Z1463 u124 124),(R Z5489 u106 106),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩⟩,⟨⟨Z173,Z3763,Z173,Z173⟩,⟨Z971,Z5012,Z971,Z971⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5666,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z7653 u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z308,Z4230,Z308,Z308⟩,⟨(R Z1143 u88 88),(R Z5158 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z6779 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨(R Z508 u106 106),(R (R Z4688 u62 62) u126 126),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1356,(R (R (R Z5296 u62 62) u106 106) u126 126),Z1356,Z1356⟩,⟨Z2189,(R (R Z7115 u24 24) u88 88),Z2189,Z2189⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z724,Z4864,Z724,Z724⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5540 u62 62) u126 126),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u40 Z2446 40),(R (R Z7455 u16 16) u80 80),(R u40 Z2446 40),(R u40 Z2446 40)⟩⟩,⟨⟨Z189,Z3829,Z189,Z189⟩,⟨Z1004,(R (R Z5052 u62 62) u126 126),Z1004,Z1004⟩,⟨(R Z1787 u39 39),(R (R Z5715 u62 62) u126 126),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u60 Z2637 60),Z7690,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z343,Z4326,Z343,Z343⟩,⟨Z1187,Z5199,Z1187,Z1187⟩,⟨Z1960,Z6813,Z1960,Z1960⟩,(R u40 Z2843 40)⟩,⟨⟨Z542,(R (R Z4749 u62 62) u126 126),Z542,Z542⟩,⟨Z1389,(R (R Z5350 u62 62) u126 126),Z1389,Z1389⟩,⟨Z2225,(R (R Z7232 u24 24) u88 88),Z2225,Z2225⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4919 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5591 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z261,(R (R Z4043 u62 62) u126 126),Z261,Z261⟩,⟨Z1035,(R (R Z5086 u62 62) u126 126),Z1035,Z1035⟩,⟨(R u40 Z1823 40),(R (R Z5759 u62 62) u126 126),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2676 u124 124),Z7736,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4429,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1281 93),Z5231,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z6843,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,(R Z2942 u125 125)⟩,⟨⟨Z561,Z4771,Z561,Z561⟩,⟨Z1412,(R (R Z5380 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u60 Z2248 60),(R (R Z7305 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3713,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z926,Z4974,Z926,Z926⟩,⟨(R (R Z1627 u16 16) u24 24),Z5619,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2550 113),(R (R Z7575 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z287,Z4138,Z287,Z287⟩,⟨(R u93 Z1083 93),Z5121,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,(R Z5839 u106 106),Z1847,Z1847⟩,⟨Z2753,Z7840,Z2753,Z2753⟩⟩,⟨⟨Z475,(R (R Z4548 u62 62) u126 126),Z475,Z475⟩,⟨Z1336,(R (R Z5256 u62 62) u126 126),Z1336,Z1336⟩,⟨Z2083,(R (R Z6935 u16 16) u80 80),Z2083,Z2083⟩,(R u127 Z3043 127)⟩,⟨⟨(R Z588 u16 16),Z4800,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1429 60),(R Z5436 u106 106),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2277,(R (R Z7408 u16 16) u80 80),Z2277,Z2277⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z692 u13 13) u16 16),(R Z4842 u106 106),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1469 29),Z5495,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2333 45),(R (R Z7437 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z177,Z3769,Z177,Z177⟩,⟨Z984,Z5017,Z984,Z984⟩,⟨Z1736,(R (R Z5678 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u113 Z2602 113),(R (R Z7667 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,(R (R Z4248 u62 62) u126 126),Z328,Z328⟩,⟨(R Z1147 u88 88),(R Z5172 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1917 109),(R (R Z6783 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u103 Z2819 103)⟩,⟨⟨Z512,(R (R Z4704 u62 62) u126 126),Z512,Z512⟩,⟨Z1360,(R (R Z5305 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2199,(R (R Z7191 u16 16) u80 80),Z2199,Z2199⟩,(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z4874 u62 62) u126 126),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5549 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2490 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z193,Z3859,Z193,Z193⟩,⟨(R Z1011 u24 24),Z5064,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u103 Z1796 103),(R Z5732 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u60 Z2646 60),Z7712,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z347,(R (R Z4363 u62 62) u126 126),Z347,Z347⟩,⟨(R Z1195 u88 88),Z5208,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1970,(R (R Z6820 u24 24) u88 88),Z1970,Z1970⟩,Z2867⟩,⟨⟨Z546,Z4754,Z546,Z546⟩,⟨Z1396,(R (R Z5361 u62 62) u126 126),Z1396,Z1396⟩,⟨Z2235,Z7254,Z2235,Z2235⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z895,Z4939,Z895,Z895⟩,⟨(R u29 Z1567 29),Z5598,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z267,Z4070,Z267,Z267⟩,⟨Z1039,Z5097,Z1039,Z1039⟩,⟨Z1827,Z5774,Z1827,Z1827⟩,⟨(R Z2680 u124 124),Z7751,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4461 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),Z5237,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 Z2042 40),Z6851,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z565,(R Z4777 u106 106),Z565,Z565⟩,⟨Z1416,(R Z5398 u106 106),Z1416,Z1416⟩,⟨Z2253,(R (R Z7336 u24 24) u88 88),Z2253,Z2253⟩,Z3413⟩⟩,⟨⟨⟨Z146,Z3719,Z146,Z146⟩,⟨Z931,Z4981,Z931,Z931⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5633 u106 106),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2554 113),Z7618,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z291,(R Z4162 u106 106),Z291,Z291⟩,⟨Z1114,Z5133,Z1114,Z1114⟩,⟨Z1854,(R (R Z5855 u62 62) u126 126),Z1854,Z1854⟩,Z2764⟩,⟨⟨Z482,(R (R Z4584 u62 62) u126 126),Z482,Z482⟩,⟨Z1343,Z5263,Z1343,Z1343⟩,⟨(R u109 Z2122 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3055 60)⟩,⟨⟨Z594,Z4804,Z594,Z594⟩,⟨Z1440,(R (R Z5452 u62 62) u126 126),Z1440,Z1440⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7417 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3536,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z696 u13 13),Z4850,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1477 29),Z5510,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),(R (R Z7441 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z181,Z3799,Z181,Z181⟩,⟨Z989,(R Z5036 u106 106),Z989,Z989⟩,⟨Z1754,Z5694,Z1754,Z1754⟩,⟨(R u113 Z2612 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z332,Z4278,Z332,Z332⟩,⟨Z1167,Z5179,Z1167,Z1167⟩,⟨(R u40 Z1928 40),(R (R Z6788 u16 16) u80 80),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u103 Z2823 103)⟩,⟨⟨Z524,Z4733,Z524,Z524⟩,⟨Z1374,(R (R Z5325 u62 62) u126 126),Z1374,Z1374⟩,⟨Z2212,(R (R Z7196 u16 16) u80 80),Z2212,Z2212⟩,(R u128 (R u127 Z3299 127) 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R (R Z4892 u62 62) u126 126),(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨(R u93 Z1527 93),(R Z5568 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3864,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1018,Z5069,Z1018,Z1018⟩,⟨(R u103 Z1808 103),Z5738,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2660,Z7719,Z2660,Z2660⟩⟩,⟨⟨(R u40 Z360 40),Z4382,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R Z1199 u88 88),(R Z5215 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1974 u104 104),(R (R Z6825 u24 24) u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z551,Z4758,Z551,Z551⟩,⟨Z1403,Z5368,Z1403,Z1403⟩,⟨(R Z2240 u111 111),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z906,Z4946,Z906,Z906⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5603,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2526 49),Z7552,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z276,(R Z4095 u106 106),Z276,Z276⟩,⟨(R u29 Z1044 29),Z5110,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1831 40),(R (R Z5784 u62 62) u126 126),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2714 113),Z7776,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4470,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1321,Z5242,Z1321,Z1321⟩,⟨(R u40 Z2046 40),Z6864,(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z2999⟩,⟨⟨Z573,(R (R Z4782 u62 62) u126 126),Z573,Z573⟩,⟨(R u60 Z1420 60),Z5404,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2257,Z7359,Z2257,Z2257⟩,Z3432⟩⟩,⟨⟨⟨Z160,Z3735,Z160,Z160⟩,⟨Z936,Z4991,Z936,Z936⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5641 u62 62) u126 126),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R (R Z7637 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z295,(R (R Z4184 u62 62) u126 126),Z295,Z295⟩,⟨Z1127,Z5142,Z1127,Z1127⟩,⟨Z1864,Z6724,Z1864,Z1864⟩,Z2776⟩,⟨⟨Z488,(R (R Z4616 u62 62) u126 126),Z488,Z488⟩,⟨Z1347,Z5271,Z1347,Z1347⟩,⟨Z2151,Z7016,Z2151,Z2151⟩,(R u60 Z3062 60)⟩,⟨⟨Z601,Z4814,Z601,Z601⟩,⟨Z1445,(R (R Z5462 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u45 Z2298 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3493,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z612 u80 80),Z4827,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1456,Z5477,Z1456,Z1456⟩,⟨(R u109 Z2314 109),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z166,Z3759,Z166,Z166⟩,⟨Z968,(R Z5005 u106 106),Z968,Z968⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5658,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z7646 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z4214,Z300,Z300⟩,⟨Z1140,(R Z5150 u106 106),Z1140,Z1140⟩,⟨(R Z1870 u104 104),(R (R Z6767 u24 24) u88 88),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R Z2785 u126 126)⟩,⟨⟨Z502,(R (R (R Z4668 u62 62) u106 106) u126 126),Z502,Z502⟩,⟨Z1353,(R Z5292 u106 106),Z1353,Z1353⟩,⟨Z2159,(R (R Z7077 u16 16) u80 80),Z2159,Z2159⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨(R (R Z720 u77 77) u80 80),(R (R Z4857 u62 62) u126 126),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1489 93),Z5527,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),(R (R Z7448 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z186,Z3821,Z186,Z186⟩,⟨Z998,(R (R Z5045 u62 62) u126 126),Z998,Z998⟩,⟨(R Z1763 u106 106),(R Z5710 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2617 113),(R (R Z7682 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z340,Z4314,Z340,Z340⟩,⟨(R Z1173 u24 24),Z5196,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1949,Z6801,Z1949,Z1949⟩,(R u103 Z2832 103)⟩,⟨⟨Z536,(R Z4744 u106 106),Z536,Z536⟩,⟨Z1384,(R Z5345 u106 106),Z1384,Z1384⟩,⟨Z2219,(R (R Z7228 u24 24) u88 88),Z2219,Z2219⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4914 u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1534 93),Z5587,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z247,(R Z4021 u106 106),Z247,Z247⟩,⟨Z1029,(R Z5081 u106 106),Z1029,Z1029⟩,⟨Z1820,(R Z5754 u106 106),Z1820,Z1820⟩,⟨Z2670,Z7730,Z2670,Z2670⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4415 u62 62) u126 126),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u29 Z1261 29),Z5226,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2022 103),Z6839,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u113 Z2933 113)⟩,⟨⟨Z558,Z4768,Z558,Z558⟩,⟨Z1409,Z5376,Z1409,Z1409⟩,⟨(R u60 Z2245 60),(R (R Z7302 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z922,Z4960,Z922,Z922⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5612,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2531 49),(R (R Z7571 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z284,Z4126,Z284,Z284⟩,⟨(R u93 Z1076 93),Z5117,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1837 40),(R (R Z5809 u62 62) u126 126),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2744,Z7821,Z2744,Z2744⟩⟩,⟨⟨Z466,Z4518,Z466,Z466⟩,⟨Z1330,Z5249,Z1330,Z1330⟩,⟨(R u40 (R Z2051 u39 39) 40),(R (R Z6902 u16 16) u80 80),(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,(R u127 Z3038 127)⟩,⟨⟨Z581,Z4789,Z581,Z581⟩,⟨(R u60 Z1426 60),Z5432,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2262 60),(R (R Z7400 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z616 u80 80),(R (R Z4836 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1464 u124 124),(R Z5490 u106 106),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2329,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z2329,Z2329⟩⟩,⟨⟨Z174,Z3764,Z174,Z174⟩,⟨Z979,(R Z5014 u106 106),Z979,Z979⟩,⟨Z1712,Z5667,Z1712,Z1712⟩,⟨(R u49 Z2589 49),(R (R Z7654 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z314,(R (R Z4245 u62 62) u126 126),Z314,Z314⟩,⟨(R Z1144 u88 88),Z5159,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z6780 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u127 Z2815 127)⟩,⟨⟨(R Z509 u106 106),(R (R Z4701 u62 62) u126 126),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1357,Z5298,Z1357,Z1357⟩,⟨Z2193,(R (R Z7173 u16 16) u80 80),Z2193,Z2193⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z745 u13 13) u16 16),(R (R Z4866 u62 62) u126 126),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1500,Z5542,Z1500,Z1500⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7456 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z190,Z3830,Z190,Z190⟩,⟨Z1005,Z5060,Z1005,Z1005⟩,⟨(R Z1788 u39 39),(R Z5718 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u60 Z2639 60),Z7692,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u103 Z344 103),Z4334,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1190,Z5203,Z1190,Z1190⟩,⟨Z1967,Z6815,Z1967,Z1967⟩,(R u40 Z2846 40)⟩,⟨⟨Z543,Z4751,Z543,Z543⟩,⟨Z1391,Z5352,Z1391,Z1391⟩,⟨Z2229,(R (R Z7233 u24 24) u88 88),Z2229,Z2229⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4930 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1556 29),Z5593,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z262,(R (R Z4044 u62 62) u126 126),Z262,Z262⟩,⟨(R Z1036 u88 88),Z5089,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u40 Z1824 40),(R Z5769 u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2677,Z7738,Z2677,Z2677⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4434,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1286 93),(R (R Z5233 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z6845,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,Z2946⟩,⟨⟨Z562,Z4772,Z562,Z562⟩,⟨Z1413,Z5385,Z1413,Z1413⟩,⟨Z2249,(R (R Z7320 u24 24) u88 88),Z2249,Z2249⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3715,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z927,(R (R Z4977 u62 62) u126 126),Z927,Z927⟩,⟨(R (R Z1628 u24 24) u64 64),Z5621,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z288,Z4146,Z288,Z288⟩,⟨(R u93 Z1088 93),Z5122,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1848,(R (R (R Z5841 u62 62) u106 106) u126 126),Z1848,Z1848⟩,(R Z2755 u62 62)⟩,⟨⟨Z476,(R Z4562 u106 106),Z476,Z476⟩,⟨Z1337,Z5259,Z1337,Z1337⟩,⟨(R u45 Z2084 45),(R (R Z6936 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u127 Z3044 127)⟩,⟨⟨(R Z590 u16 16),Z4801,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1431 60),Z5437,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2286,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z2286,Z2286⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3530,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z693 u13 13) u16 16),Z4844,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5497 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),(R (R Z7438 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z178,Z3773,Z178,Z178⟩,⟨Z985,(R (R Z5019 u62 62) u126 126),Z985,Z985⟩,⟨Z1737,(R Z5689 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2603 113),(R (R Z7669 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z329,Z4254,Z329,Z329⟩,⟨Z1148,(R Z5173 u106 106),Z1148,Z1148⟩,⟨Z1924,(R (R Z6784 u16 16) u80 80),Z1924,Z1924⟩,Z2820⟩,⟨⟨Z518,(R (R Z4714 u62 62) u126 126),Z518,Z518⟩,⟨Z1368,(R (R Z5308 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2209,(R (R Z7192 u16 16) u80 80),Z2209,Z2209⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z750 u13 13),(R Z4883 u106 106),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1505 29),(R Z5552 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R (R Z7469 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3860,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1014 u24 24),(R Z5066 u106 106),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u103 Z1797 103),(R Z5733 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2647,Z7715,Z2647,Z2647⟩⟩,⟨⟨Z353,Z4370,Z353,Z353⟩,⟨(R Z1196 u88 88),Z5209,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1971 u104 104),(R (R Z6822 u24 24) u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u128 Z2868 128)⟩,⟨⟨Z547,Z4755,Z547,Z547⟩,⟨Z1400,Z5364,Z1400,Z1400⟩,⟨(R Z2236 u111 111),Z7275,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z899,Z4940,Z899,Z899⟩,⟨(R u93 Z1580 93),Z5599,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,Z7517,Z2522,Z2522⟩⟩,⟨⟨Z270,Z4074,Z270,Z270⟩,⟨(R Z1040 u88 88),Z5098,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1828,(R (R Z5777 u62 62) u126 126),Z1828,Z1828⟩,⟨(R u49 Z2682 49),Z7752,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4462 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1299 93),Z5238,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 Z2043 40),Z6853,(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨Z567,Z4778,Z567,Z567⟩,⟨(R u60 Z1417 60),(R Z5399 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2254 60),(R (R Z7339 u24 24) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3417⟩⟩,⟨⟨⟨Z153,Z3722,Z153,Z153⟩,⟨Z932,Z4985,Z932,Z932⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5634 u106 106),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),Z7620,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z4166,Z292,Z292⟩,⟨(R Z1116 u24 24),(R (R Z5136 u62 62) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1858,(R (R Z5858 u62 62) u126 126),Z1858,Z1858⟩,Z2770⟩,⟨⟨Z483,(R Z4595 u106 106),Z483,Z483⟩,⟨Z1344,Z5264,Z1344,Z1344⟩,⟨(R u109 Z2128 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z3056 60)⟩,⟨⟨Z595,(R Z4806 u106 106),Z595,Z595⟩,⟨Z1441,Z5455,Z1441,Z1441⟩,⟨(R Z2293 u124 124),(R (R Z7418 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3538,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z714,(R Z4852 u106 106),Z714,Z714⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5519 u62 62) u126 126),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2359 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z182,Z3800,Z182,Z182⟩,⟨Z991,(R Z5037 u106 106),Z991,Z991⟩,⟨(R Z1759 u106 106),(R (R Z5696 u62 62) u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2613 113),(R (R Z7674 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4286 u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1169 u24 24),(R (R Z5181 u62 62) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u40 Z1936 40),(R (R Z6789 u16 16) u80 80),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z525,Z4737,Z525,Z525⟩,⟨Z1380,Z5335,Z1380,Z1380⟩,⟨Z2213,(R (R Z7197 u16 16) u80 80),Z2213,Z2213⟩,(R u128 (R u127 Z3300 127) 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R (R Z4896 u62 62) u126 126),(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨(R u93 Z1528 93),(R (R (R Z5570 u62 62) u106 106) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1019,(R (R Z5071 u62 62) u126 126),Z1019,Z1019⟩,⟨(R u103 Z1809 103),Z5739,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2661,Z7720,Z2661,Z2661⟩⟩,⟨⟨(R u40 Z366 40),Z4386,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1200,Z5217,Z1200,Z1200⟩,⟨(R Z1976 u104 104),(R (R Z6826 u24 24) u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2893⟩,⟨⟨Z554,Z4759,Z554,Z554⟩,⟨Z1404,Z5369,Z1404,Z1404⟩,⟨(R Z2241 u111 111),(R (R Z7296 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z907,Z4947,Z907,Z907⟩,⟨(R u93 Z1590 93),Z5604,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),Z7554,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z277,(R (R Z4114 u62 62) u126 126),Z277,Z277⟩,⟨(R u29 Z1050 29),Z5111,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1833,(R Z5797 u106 106),Z1833,Z1833⟩,⟨(R u113 Z2720 113),Z7779,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4472,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1322,Z5243,Z1322,Z1322⟩,⟨(R u40 Z2047 40),Z6866,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u60 Z3003 60)⟩,⟨⟨Z574,Z4784,Z574,Z574⟩,⟨(R u60 Z1422 60),(R (R Z5406 u62 62) u126 126),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2258 60),Z7383,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3433⟩⟩,⟨⟨⟨Z161,Z3737,Z161,Z161⟩,⟨Z941,Z4993,Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5645 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,(R (R Z7638 u24 24) u88 88),Z2574,Z2574⟩⟩,⟨⟨Z296,Z4194,Z296,Z296⟩,⟨Z1128,Z5143,Z1128,Z1128⟩,⟨(R Z1865 u104 104),(R (R Z6749 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2779⟩,⟨⟨Z491,(R Z4651 u106 106),Z491,Z491⟩,⟨Z1348,Z5272,Z1348,Z1348⟩,⟨Z2152,(R (R Z7053 u16 16) u80 80),Z2152,Z2152⟩,(R u60 Z3066 60)⟩,⟨⟨Z605,Z4817,Z605,Z605⟩,⟨Z1447,Z5464,Z1447,Z1447⟩,⟨(R u45 Z2299 45),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3467⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35740 ok35740)
