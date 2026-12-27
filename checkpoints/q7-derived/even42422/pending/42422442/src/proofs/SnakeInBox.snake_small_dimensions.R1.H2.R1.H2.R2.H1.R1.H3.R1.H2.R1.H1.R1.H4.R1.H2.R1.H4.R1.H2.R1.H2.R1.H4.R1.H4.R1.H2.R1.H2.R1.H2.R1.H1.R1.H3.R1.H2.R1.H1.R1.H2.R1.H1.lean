import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s35792 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277079) (lf 1153022668266995720) (lf 57349)) (node (lf 128104447402149) (lf 105564056027200) (lf 128104447402149) (lf 128104447402149)) (node (lf 1468220762355195910) (lf 1008901985317683246) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 958565) (lf 138005084798984) (lf 958565) (lf 958565))) (node (node (lf 1155085) (lf 3244369) (lf 7305658333195195957270) (lf 1155085)) (node (lf 131403384938639) (lf 10604380190) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097464460) (lf 7527172396562072010796) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68726792478765) (lf 1153006726691160084) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1220629) (lf 3539325) (lf 130849266335792) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 17046831230) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415255) (lf 123157382692916) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192107241) (lf 1153059504457252902) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 103914386137229) (lf 107213927809068) (lf 9076861052532334362712) (lf 103914386137229)) (node (lf 4094074925) (lf 7822194193255813709854) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 117661435084876) (lf 14832738461) (lf 14832738461)) (node (lf 114852675792889672658419772) (lf 1130531064315183192) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1204363) (lf 3309861) (lf 1044953867785797640) (lf 1204363)) (node (lf 15772016811) (lf 13691543628) (lf 15772016811) (lf 15772016811)) (node (lf 4899528713) (lf 12886278208) (lf 4899528713) (lf 4899528713)) (node (lf 7449927751) (lf 891797947766325260) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049477) (lf 3318163) (lf 90165322580004) (lf 95118293049477)) (node (lf 1466419) (lf 94567664681004) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 9372026947921477763116) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080994218401956012) (lf 1107970730551590934) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 99516339626117) (lf 112159850332195) (lf 891813886658396216) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 7084324429206577840156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549287205854937160) (lf 112162400469046) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 9224480056519836713138) (lf 138005084799024) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6510092319) (lf 864785697394393132) (lf 9445840982098098176110) (lf 6510092319)) (node (lf 4362592287) (lf 7379517371482252951582) (lf 4362592287) (lf 4362592287)) (node (lf 2089183) (lf 14228095060) (lf 2089183) (lf 2089183)) (node (lf 9445881521099733975230) (lf 1153049058358591592) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11074183301) (lf 3309873) (lf 76971183046668) (lf 11074183301)) (node (lf 90673421238057828838834188) (lf 123156242071648) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745161) (lf 1080980470076670036) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 698140415144149006) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365067) (lf 3342697) (lf 1153011673150914596) (lf 87420906365067)) (node (lf 31339638464533) (lf 918834389206007862) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933397) (lf 109962840309806) (lf 5704933397) (lf 5704933397)) (node (lf 16175194343) (lf 1044925283906158628) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282159251) (lf 878297595318222876) (lf 1107994367903793222) (lf 12282159251)) (node (lf 106115288703145) (lf 105563585773596) (lf 106115288703145) (lf 106115288703145)) (node (lf 104576584825608356753915930) (lf 8855392024062220468288) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975260759) (lf 1130538758749208632) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10773348923200854310916) (lf 864786796906020910) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325167) (lf 112160789856286) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668572) (lf 17046683772) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358772929) (lf 1153059509289091182) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 81369229557780) (lf 11208417415)) (node (lf 61026184060971) (lf 711654512695427100) (lf 61026184060971) (lf 61026184060971)) (node (lf 1679437) (lf 8855220876281263800364) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 738675560972320788) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6420178585566483398790) (lf 3277173) (lf 9076861025044543668262) (lf 6420178585566483398790)) (node (lf 6936804533563976614036) (lf 963882480107700300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364884) (lf 100067638165556) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856946225) (lf 1130512369261789222) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12349259924) (lf 864780749256523806) (lf 1108004263508508752) (lf 12349259924)) (node (lf 1564851) (lf 1008892086760243228) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 112163608428616) (lf 1810525) (lf 1810525)) (node (lf 135805189939383) (lf 1153059506604736582) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10847144912193109418018) (lf 13087703092) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 140750441922744) (lf 10604216350) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892547) (lf 16844718088) (lf 1892547) (lf 1892547)) (node (lf 3449251) (lf 891802890870751240) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155655) (lf 3473693) (lf 1062958370958917640) (lf 155655)) (node (lf 127554691580068) (lf 918844280247222307) (lf 127554691580068) (lf 127554691580068)) (node (lf 14430052551) (lf 918833291304992820) (lf 14430052551) (lf 14430052551)) (node (lf 16443580645) (lf 140754333728776) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270128132100) (lf 3408215) (lf 828744800177422358) (lf 9887797121270128132100)) (node (lf 1071961176664260750) (lf 100066833596470) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 13624729743) (lf 7896125292435443646508) (lf 13624729743) (lf 13624729743)) (node (lf 68726792233005) (lf 1130494776001740822) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10182981059645083369476) (lf 3441023) (lf 1098997064119550000) (lf 10182981059645083369476)) (node (lf 105015777091751) (lf 7526983236581629083676) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 12080611380) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507124990184) (lf 138001997414448) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 990895282651873428) (lf 112161460944931) (lf 8781713156148537688168) (lf 990895282651873428)) (node (lf 8389107757) (lf 774706005648179230) (lf 8389107757) (lf 8389107757)) (node (lf 8523620447) (lf 131955086458956) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 1130534362850115672) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3227943) (lf 1153040260453302280) (lf 1089541)) (node (lf 26941055131685) (lf 1144026466477916236) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745223) (lf 963880282695057480) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 972862741059141644) (lf 6912794663) (lf 6912794663))) (node (node (lf 6346382602072256233604) (lf 3514795) (lf 1071946878650023972) (lf 6346382602072256233604)) (node (lf 12148170899) (lf 918829991159496750) (lf 12148170899) (lf 12148170899)) (node (lf 1513271052884082760) (lf 98967723868206) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 69826572574767) (lf 1130494776941264932) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230220957683957892) (lf 123156242235488) (lf 1071957873766563896) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 8855211860285916020764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764553) (lf 9371909859828724056118) (lf 119311441764553) (lf 119311441764553)) (node (lf 68727329169461) (lf 140754333728816) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 303139) (lf 918828892922937388) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 7527136360068471586846) (lf 8523341879) (lf 8523341879)) (node (lf 6510338137) (lf 131955757547606) (lf 6510338137) (lf 6510338137)) (node (lf 70927023841393) (lf 1099008059235991579) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 1098955282677628940) (lf 1543577607)) (node (lf 130303739125901) (lf 16107724912) (lf 130303739125901) (lf 130303739125901)) (node (lf 15570903238) (lf 14362673238) (lf 15570903238) (lf 15570903238)) (node (lf 1621353597059760200) (lf 137998239137806) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96216999387271) (lf 3309933) (lf 9003083054849314373668) (lf 96216999387271)) (node (lf 64324987297813) (lf 1144014370574942262) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241820693) (lf 8855392014166615818286) (lf 6241820693) (lf 6241820693)) (node (lf 16175194287) (lf 1071946881670430756) (lf 16175194287) (lf 16175194287))) (node (node (lf 14429708439) (lf 1008913529384468508) (lf 8781623065464292442182) (lf 14429708439)) (node (lf 864792845495992488) (lf 8265060165114212745244) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056413) (lf 117660629778496) (lf 2056413) (lf 2056413)) (node (lf 69826975162423) (lf 138001997496390) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 95119098552453) (lf 918841538044854318) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362575929) (lf 8855392005370522796062) (lf 4362575929) (lf 4362575929)) (node (lf 876645) (lf 85221546491912) (lf 876645) (lf 876645)) (node (lf 141304291655872) (lf 76971182751752) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1188989884648439812) (lf 3195205) (lf 828743700665794580) (lf 1188989884648439812)) (node (lf 61026184060943) (lf 918820095554846748) (lf 61026184060943) (lf 61026184060943)) (node (lf 5167996941) (lf 8855247897879028072492) (lf 5167996941) (lf 5167996941)) (node (lf 7449976939) (lf 85222083657748) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731948684) (lf 3228023) (lf 891813885987192880) (lf 9731948684)) (node (lf 9002857884217955877012) (lf 1144026465202847820) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 105565196386356) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856716849) (lf 1130522264866586662) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14497022100) (lf 963877533244899358) (lf 1108013059601662032) (lf 14497022100)) (node (lf 1466539) (lf 10469998620) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 117661166649416) (lf 6510321693) (lf 6510321693)) (node (lf 1112522164304265398) (lf 138004279394384) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100617059377319) (lf 1080971125167358006) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728707) (lf 810742502201393196) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 138001997414408) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 1044926379994693640) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 1153030364848504840) (lf 1138821)) (node (lf 1400875) (lf 963880284506996808) (lf 1400875) (lf 1400875)) (node (lf 118210990497927) (lf 12080971828) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 698140415009931276) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049483) (lf 3277145) (lf 1098960780235767830) (lf 95118293049483)) (node (lf 62125695688749) (lf 1376400) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040845455) (lf 9371864818334892130348) (lf 16040845455) (lf 16040845455)) (node (lf 132507057873101) (lf 891797948437413910) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 99516339626131) (lf 89620802043934) (lf 1099008059235991600) (lf 99516339626131)) (node (lf 135802102669463) (lf 86871887822876) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 8265006136212335362102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1990771) (lf 138003205521456) (lf 1990771) (lf 1990771))) (node (node (lf 86441664369572064459407374) (lf 123156577935456) (lf 9003083094431732973676) (lf 86441664369572064459407374)) (node (lf 12953559197) (lf 95668115193886) (lf 12953559197) (lf 12953559197)) (node (lf 8523603999) (lf 1144026463994871884) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711704186634616894) (lf 1062977065811017832) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 73733) (lf 3391789) (lf 1153049056546455560) (lf 73733)) (node (lf 26941055082509) (lf 14228676692) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094345) (lf 109962438082632) (lf 7047094345) (lf 7047094345)) (node (lf 15638257863) (lf 1130533258238197772) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046286980775231620) (lf 3309923) (lf 828752496758816804) (lf 7527046286980775231620)) (node (lf 16308920467) (lf 95667176308782) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 8855256906177794457646) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332567834670) (lf 891802896575283236) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 30238650327047) (lf 1335440) (lf 9076861034940148318264) (lf 30238650327047)) (node (lf 171527639580724) (lf 95667980976156) (lf 171527639580724) (lf 171527639580724)) (node (lf 14564384969) (lf 131953610063926) (lf 14564384969) (lf 14564384969)) (node (lf 134705544077493) (lf 138001057972280) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1351843) (lf 1080971124496269356) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 8855301933377975222302) (lf 12953575607) (lf 12953575607)) (node (lf 8657838169) (lf 139652339056726) (lf 8657838169) (lf 8657838169)) (node (lf 70927023743041) (lf 1108015261108060268) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 2617368583) (lf 3277113) (lf 738668407435853838) (lf 2617368583)) (node (lf 846771849111306380) (lf 1144046259834699888) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 16107503728) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 1044920335231418382) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11745239183) (lf 3244399) (lf 1098969576328527910) (lf 11745239183)) (node (lf 99517816152213) (lf 1080969473349779520) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530389) (lf 117659421818926) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114718439) (lf 1107975678689460260) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782145171) (lf 13087506460) (lf 9076861042636729712710) (lf 118209782145171)) (node (lf 516139) (lf 8265096193911231774748) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 1008911877969543232) (lf 2056415) (lf 2056415)) (node (lf 13798732086116386390070) (lf 1062958374113345606) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 99517413499013) (lf 11678277678) (lf 99517413499013) (lf 99517413499013)) (node (lf 8657575985) (lf 117658348077086) (lf 8657575985) (lf 8657575985)) (node (lf 13060808272824844976162) (lf 85222083428360) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3187075) (lf 81369229328392) (lf 3187075) (lf 3187075)))) (node (node (node (lf 145140366778372) (lf 3342661) (lf 1153002877057892372) (lf 145140366778372)) (node (lf 61026049777679) (lf 1144000076923781148) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 8264961094718503436332) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 85222083919892) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 3187075) (lf 1153022668266995760) (lf 1543675923)) (node (lf 31339772698647) (lf 1144030863249358932) (lf 31339772698647) (lf 31339772698647)) (node (lf 103366625961301253300994070) (lf 8855355988668131672116) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 70926084186161) (lf 1130533259983028262) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 221203) (lf 10940039198) (lf 1108015258624950352) (lf 221203)) (node (lf 2056363) (lf 918826693564137502) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 9372026963314640552008) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 138004682096720) (lf 1024123) (lf 1024123))) (node (node (lf 127005875364007) (lf 918841539252813888) (lf 127005875364007) (lf 127005875364007)) (node (lf 6778691661) (lf 954857690277511212) (lf 6778691661) (lf 6778691661)) (node (lf 1876069) (lf 138003205521416) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 118753161773064) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 130849266335752) (lf 1138823)) (node (lf 11745468587) (lf 1144024269602144328) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 900825489865244736) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 1130494775330652172) (lf 7986815079) (lf 7986815079))) (node (node (lf 112709673787525) (lf 3440987) (lf 9445831926520331796502) (lf 112709673787525)) (node (lf 11216124835161333678124) (lf 918828891647868972) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130856783528078) (lf 8855446056262632734764) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507057627309) (lf 1130531059885998102) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295474325) (lf 107214598701110) (lf 1108016358136594480) (lf 14295474325)) (node (lf 105015642742935) (lf 1008898685977493532) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 7896107283534492270646) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662515) (lf 138004547862576) (lf 16443662515) (lf 16443662515))) (node (node (lf 999903581552459918) (lf 13087604860) (lf 9445831973799331790956) (lf 999903581552459918)) (node (lf 864795044384964764) (lf 8855247890182446678046) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321375) (lf 123159530176596) (lf 15101321375) (lf 15101321375)) (node (lf 141304358887647) (lf 1099005862830047336) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 172037) (lf 3457327) (lf 1153055653616320520) (lf 172037)) (node (lf 90671650296583557193433100) (lf 1080987066810892384) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028745) (lf 13691584588) (lf 7047028745) (lf 7047028745)) (node (lf 16040911015) (lf 1130537656284774412) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961448981879698046982) (lf 3211625) (lf 1062939679261327396) (lf 9961448981879698046982)) (node (lf 31339638579221) (lf 954862086713409588) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309215443) (lf 105564793733166) (lf 16309215443) (lf 16309215443)) (node (lf 13503584176538450182190) (lf 90168208523300) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10256777031044682629126) (lf 139651064135806) (lf 1044943972181082182) (lf 10256777031044682629126)) (node (lf 12416639157) (lf 810733703155580956) (lf 12416639157) (lf 12416639157)) (node (lf 1008925627905638600) (lf 8265060184905422045248) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1103514964915290292) (lf 1062950677531951160) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1351717) (lf 107213927448620) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 7822338308443889827870) (lf 12819292335) (lf 12819292335)) (node (lf 141302345474265) (lf 139653010145376) (lf 141302345474265) (lf 141302345474265)) (node (lf 70926889394241) (lf 1099009161364930670) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4765048839) (lf 3473723) (lf 1062927584633421838) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 17046986878) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 17047027838) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 1130534357884059662) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96217938911367) (lf 3375473) (lf 1098969576328790054) (lf 96217938911367)) (node (lf 134702591025317) (lf 918844284810657864) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854716114) (lf 131953073193006) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372026984762366017710) (lf 91269867372582) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12416376981) (lf 878296495940796446) (lf 1044953867785797712) (lf 12416376981)) (node (lf 1548467) (lf 8855401011470265925660) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 12885917760) (lf 1728667) (lf 1728667)) (node (lf 135805995245751) (lf 1098987171132375110) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8412526037914533249156) (lf 878307492533633076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115624304824) (lf 1008893186271871006) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876163) (lf 137999715434504) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 82468740972552) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11476770955) (lf 3457357) (lf 9076897043945958047764) (lf 11476770955)) (node (lf 131403384971431) (lf 900806796556959774) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629901) (lf 8265006130714777223212) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 1062934734143586324) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 3416479) (lf 1153030364848504880) (lf 12013723795)) (node (lf 34638307581975) (lf 15033565280) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 116560312827956) (lf 122610110881991) (lf 122610110881991)) (node (lf 70926083956785) (lf 1130537658029604902) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1269899) (lf 1144003926154002462) (lf 1108019656671526992) (lf 1269899)) (node (lf 4362575925) (lf 92369580949534) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 7896161338824648720460) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 138005219033168) (lf 2056427) (lf 2056427))) (node (node (lf 8486285992611741450374) (lf 1080969474624847936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1459221259950292996) (lf 819750800967778350) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 7047258149) (lf 138004547862536) (lf 7047258149) (lf 7047258149)) (node (lf 3391763) (lf 134148203610120) (lf 3391763) (lf 3391763)))))) (node (node (node (node (node (lf 155653) (lf 3326231) (lf 108857020432392) (lf 155653)) (node (lf 128105521160359) (lf 107215269625920) (lf 128105521160359) (lf 128105521160359)) (node (lf 1468229558448218118) (lf 95668786921518) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7852564517) (lf 135250333057032) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957888523) (lf 3342673) (lf 747680006884605974) (lf 24740957888523)) (node (lf 855780147877691534) (lf 86871083286558) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097464460) (lf 8855337969871575646252) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930637) (lf 1153059503249293332) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46731190509587) (lf 3359103) (lf 134148203872304) (lf 46731190509587)) (node (lf 93696104730989123407757334) (lf 139647641436284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 1008905280899776564) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303419363565) (lf 101165472088112) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 121506572181645) (lf 109962437656611) (lf 9445795934007196483672) (lf 121506572181645)) (node (lf 4094074909) (lf 8264916051025648255006) (lf 4094074909) (lf 4094074909)) (node (lf 1008927826794610844) (lf 8855446073854818779212) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 114852675792889672658288700) (lf 1062968269717995608) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597579) (lf 3326245) (lf 1062968266563715080) (lf 1597579)) (node (lf 15771984011) (lf 13691805772) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852103) (lf 105564391571520) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927719) (lf 1130512367516958732) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093893) (lf 3375457) (lf 972867685371478052) (lf 112710479093893)) (node (lf 3691421747) (lf 1144008873016803372) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 11543740460) (lf 62128917192781) (lf 62128917192781)) (node (lf 1067481769849749676) (lf 1130538756467507222) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108525670533) (lf 112163273441356) (lf 9445624779629170049080) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 7527046286976412385308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549291054346977352) (lf 116560447045686) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2007157) (lf 135250333057072) (lf 2007157) (lf 2007157))) (node (node (lf 6510092317) (lf 878307491996762156) (lf 9445840985396633059444) (lf 6510092317)) (node (lf 8523358271) (lf 7527091324072197799966) (lf 8523358271) (lf 8523358271)) (node (lf 1826975) (lf 139652204838996) (lf 1826975) (lf 1826975)) (node (lf 9445881521099197104318) (lf 1153059508886437992) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 90169886736517) (lf 3375413) (lf 828739302619283468) (lf 90169886736517)) (node (lf 90673421238059478307602444) (lf 123158389555296) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107668906183) (lf 14228455508) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282160193960349040712) (lf 738675560569667598) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96216999387275) (lf 3539307) (lf 9003074047650059616292) (lf 96216999387275)) (node (lf 64325255864357) (lf 954863186225037366) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852466261) (lf 9371846805035894243374) (lf 7852466261) (lf 7852466261)) (node (lf 132507192058031) (lf 1130531060825522212) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429642899) (lf 878307490923020316) (lf 1153030364848586822) (lf 14429642899)) (node (lf 12953526453) (lf 7527172387765978988572) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 116561118134336) (lf 1827037) (lf 1827037)) (node (lf 69826975260727) (lf 1153022670079524920) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10773348927598900822020) (lf 878307492130979886) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325151) (lf 918821193724297246) (lf 17114325151) (lf 17114325151)) (node (lf 140752589668568) (lf 85221547401228) (lf 140752589668568) (lf 140752589668568)) (node (lf 141303419248833) (lf 1153055653616320539) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 972858889278455828) (lf 13355901063)) (node (lf 26941189316623) (lf 92369446895644) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448843) (lf 95669054717996) (lf 5436448843) (lf 5436448843)) (node (lf 1080992019110232232) (lf 1130493676355878932) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9731948684) (lf 3309941) (lf 9445795906519405789222) (lf 9731948684)) (node (lf 9002857885867424759972) (lf 1080976070419546188) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854716052) (lf 819754096549871668) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 62129856913489) (lf 91269867634726) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14496743572) (lf 878307491057238046) (lf 1153040260453302352) (lf 14496743572)) (node (lf 1564843) (lf 131951865233436) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 9371864833728054919240) (lf 6510321749) (lf 6510321749)) (node (lf 1144050111280365782) (lf 118757658394704) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10847144907794593103878) (lf 878307492667850806) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 140750441906360) (lf 139648580960286) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892515) (lf 101165472088072) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 90165322481672) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 1071965570347876360) (lf 155659)) (node (lf 1044936279962468516) (lf 918844286085726280) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15503794375) (lf 954862088324022324) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 698136016963354636) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321394720907) (lf 3424599) (lf 891795194960723990) (lf 86321394720907)) (node (lf 1071961176664227982) (lf 105564391735360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040681615) (lf 8265060173910305767468) (lf 16040681615) (lf 16040681615)) (node (lf 110016824881924623630630988) (lf 85222217875478) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10537312403) (lf 3506559) (lf 1062977062656868400) (lf 10537312403)) (node (lf 135802505339063) (lf 7895918118056491204636) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061571270) (lf 139650057355316) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140753663541484) (lf 10402529328) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 990895282651873420) (lf 112161461657676) (lf 9076861061328427384936) (lf 990895282651873420)) (node (lf 8389107741) (lf 6715398556030482104350) (lf 8389107741) (lf 8389107741)) (node (lf 6510338079) (lf 9372026965513663807564) (lf 6510338079) (lf 6510338079)) (node (lf 70927023792239) (lf 1130537661385048152) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 872488965) (lf 3309863) (lf 1062977062656868360) (lf 872488965)) (node (lf 24741897609229) (lf 963886881576763476) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166964745) (lf 1008916278968844360) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214782563847118569510) (lf 1044920335097200652) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 7526974222789667537028) (lf 3162467) (lf 1098968476816900132) (lf 7526974222789667537028)) (node (lf 16308936883) (lf 954858788178526254) (lf 16308936883) (lf 16308936883)) (node (lf 1513271053890756684) (lf 7084369475098456277038) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 69826438324271) (lf 90170355744804) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1237015) (lf 131952335257712) (lf 1098979471933440056) (lf 1237015)) (node (lf 1515577) (lf 94568469331996) (lf 1515577) (lf 1515577)) (node (lf 14564384981) (lf 123157516910646) (lf 14564384981) (lf 14564384981)) (node (lf 13724936101522781667380) (lf 891813891691561016) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 319523) (lf 918841537910636588) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 7822284265248361283614) (lf 4228243487) (lf 4228243487)) (node (lf 6510338129) (lf 1080981566635507798) (lf 6510338129) (lf 6510338129)) (node (lf 70927023841377) (lf 1099008061853302892) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 1152998479011381260) (lf 2617319431)) (node (lf 103915460010125) (lf 131952335093872) (lf 103915460010125) (lf 103915460010125)) (node (lf 127557845983430) (lf 1080987067146436704) (lf 127557845983430) (lf 127557845983430)) (node (lf 1621357445551800392) (lf 828747553117241358) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 9731956871) (lf 3342701) (lf 9445831934216913190948) (lf 9731956871)) (node (lf 93091568025198314593337380) (lf 900825488254632000) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852433429) (lf 116559910174766) (lf 7852433429) (lf 7852433429)) (node (lf 17114718443) (lf 1130534359360454692) (lf 17114718443) (lf 17114718443))) (node (node (lf 12282159239) (lf 1080971123422527516) (lf 9445705852119044259910) (lf 12282159239)) (node (lf 499763) (lf 8855355975473992138780) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 963875881695756352) (lf 1810587) (lf 1810587)) (node (lf 69826975031351) (lf 1130522267014070342) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125905692598437) (lf 1008901984982138926) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362543153) (lf 116558836432926) (lf 4362543153) (lf 4362543153)) (node (lf 942181) (lf 137998104625160) (lf 942181) (lf 942181)) (node (lf 1157564758318907584) (lf 78070694395912) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1188989884648439812) (lf 3227973) (lf 891794095449096212) (lf 1188989884648439812)) (node (lf 25841409253391) (lf 954848892573876252) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241787981) (lf 98967589650476) (lf 6241787981) (lf 6241787981)) (node (lf 7449960523) (lf 137998641790996) (lf 7449960523) (lf 7449960523))) (node (node (lf 1187982) (lf 3252619) (lf 101160438923312) (lf 1187982)) (node (lf 9002857885867424645268) (lf 1080980468466057300) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 7527172400960118521908) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129722695761) (lf 1044926383417786406) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269787) (lf 1008895937332641822) (lf 1153049056546455632) (lf 1269787)) (node (lf 1466523) (lf 139648446742556) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 123158724870216) (lf 6241820749) (lf 6241820749)) (node (lf 1144050110474928310) (lf 129752774836304) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 96218610196615) (lf 12215148598) (lf 96218610196615) (lf 96218610196615)) (node (lf 5704884297) (lf 819749701456150572) (lf 5704884297) (lf 5704884297)) (node (lf 1990851) (lf 10402529288) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 101158828245000) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 118753162035208) (lf 1204357)) (node (lf 3154485291) (lf 13423108168) (lf 3154485291) (lf 3154485291)) (node (lf 15503909063) (lf 900819992307105846) (lf 15503909063) (lf 15503909063)) (node (lf 1099008067021611172) (lf 738675560435449868) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 112710479093899) (lf 3342681) (lf 1153003976569520150) (lf 112710479093899)) (node (lf 62126769446959) (lf 139649252196478) (lf 62126769446959) (lf 62126769446959)) (node (lf 130856783528134) (lf 116559775957036) (lf 130856783528134) (lf 130856783528134)) (node (lf 132507057873069) (lf 85222218137622) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117108525670547) (lf 107212988088350) (lf 1108015258624950320) (lf 117108525670547)) (node (lf 100617327796375) (lf 711654511353249820) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 105565330604086) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986913395) (lf 127553751547952) (lf 7986913395) (lf 7986913395))) (node (node (lf 855771350710796430) (lf 131952670539811) (lf 9076870070726705397868) (lf 855771350710796430)) (node (lf 12685058221) (lf 783713204902936606) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 8265105231896812109908) (lf 15101321431) (lf 15101321431)) (node (lf 115457138711704186097745982) (lf 1130533264412213352) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 1099008059235991560) (lf 2483134469)) (node (lf 59926672416805) (lf 14362632278) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436416009) (lf 954875282463555660) (lf 5436416009) (lf 5436416009)) (node (lf 15638257831) (lf 1071941932861472780) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980976582788) (lf 3342691) (lf 891802891542118436) (lf 7527046286980976582788)) (node (lf 8929043885775664726162) (lf 1144009972528431150) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150867) (lf 100067235512366) (lf 14430150867) (lf 14430150867)) (node (lf 13503521126143666995246) (lf 1130512369127571492) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47830836371463) (lf 1597584) (lf 9445795916415010439224) (lf 47830836371463)) (node (lf 171528109367350) (lf 7379508363183486566428) (lf 171528109367350) (lf 171528109367350)) (node (lf 15101272277) (lf 12214829110) (lf 15101272277) (lf 15101272277)) (node (lf 134706416615636) (lf 972878684984377400) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1368227) (lf 11544059948) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 105563719991326) (lf 12953575599) (lf 12953575599)) (node (lf 8657838161) (lf 131956428636256) (lf 8657838161) (lf 8657838161)) (node (lf 70927023611969) (lf 1108015258960576620) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764852231) (lf 3309881) (lf 738668409583337486) (lf 4764852231)) (node (lf 1062952877763674276) (lf 1015843) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7181279307) (lf 131952670638192) (lf 7181279307) (lf 7181279307)) (node (lf 128108608430249) (lf 1130531059349127182) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 96217938911371) (lf 3285391) (lf 1153012772662280230) (lf 96217938911371)) (node (lf 134702322573461) (lf 12886081600) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007239381) (lf 963865986091106350) (lf 134705007239381) (lf 134705007239381)) (node (lf 140203773452463) (lf 1130538757407031332) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782210711) (lf 107212853706780) (lf 9445795924111591833670) (lf 118209782210711)) (node (lf 417835) (lf 8855392004271011168284) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 9371954901322555981888) (lf 1826971) (lf 1826971)) (node (lf 13798700558169410289718) (lf 1130533262130511942) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 125906229502117) (lf 1144009973803499566) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241712) (lf 963857189998084126) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892581) (lf 85222217662472) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 1044916484389896200) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006739467) (lf 3162439) (lf 9003074038853966594068) (lf 1006739467)) (node (lf 91276186993368266130636814) (lf 92369581113374) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7315628109) (lf 100067101294636) (lf 7315628109) (lf 7315628109)) (node (lf 15906726059) (lf 137998642053140) (lf 15906726059) (lf 15906726059))) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 108857020432432) (lf 82814444134824463330082835)) (node (lf 65424767508519) (lf 1080981567977685078) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 112162266251316) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129722499121) (lf 1071947981182058534) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1286299) (lf 13087522846) (lf 1153051255569743952) (lf 1286299)) (node (lf 2056347) (lf 1008898686111711262) (lf 2056347) (lf 2056347)) (node (lf 6241755165) (lf 13422788680) (lf 6241755165) (lf 6241755165)) (node (lf 1040507) (lf 134150821412944) (lf 1040507) (lf 1040507))) (node (node (lf 127005875298439) (lf 954870336271843392) (lf 127005875298439) (lf 127005875298439)) (node (lf 5704884229) (lf 1008900885806055468) (lf 5704884229) (lf 5704884229)) (node (lf 7315726437) (lf 127553751547912) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 127550328537096) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 134148203872264) (lf 1204359)) (node (lf 11611234443) (lf 954875284275494988) (lf 11611234443) (lf 11611234443)) (node (lf 5436416071) (lf 918839888374759488) (lf 5436416071) (lf 5436416071)) (node (lf 7047274567) (lf 85221546786828) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293082253) (lf 3473755) (lf 747687701318516772) (lf 95118293082253)) (node (lf 1369155862660497452) (lf 954857688666898476) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 130856783495310) (lf 123156845821996) (lf 130856783495310) (lf 130856783495310)) (node (lf 1080994218402152652) (lf 1062934734277804054) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12147925125) (lf 105564056191040) (lf 1108019656671526960) (lf 12147925125)) (node (lf 135802505322663) (lf 1080956280015552540) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603593) (lf 109963377180726) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577880275) (lf 130852286480432) (lf 16577880275) (lf 16577880275))) (node (node (lf 8191210140077751713934) (lf 783720904101576748) (lf 9445840980998586548332) (lf 8191210140077751713934)) (node (lf 1564735) (lf 98966650126366) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 1008922873085821012) (lf 1827031) (lf 1827031)) (node (lf 141304358887615) (lf 1130537662458789992) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 303109) (lf 3178801) (lf 1153056753127964680) (lf 303109)) (node (lf 90673421238059478307651620) (lf 1080987068958376032) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333810761) (lf 112161461338188) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 1107970729880502284) (lf 16577781959) (lf 16577781959))) (node (node (lf 1215988393071165446) (lf 3228009) (lf 1071946878650286116) (lf 1215988393071165446)) (node (lf 64325255864371) (lf 12080775220) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134419) (lf 9371810776238875213870) (lf 14430134419) (lf 14430134419)) (node (lf 16175194347) (lf 137999715794980) (lf 16175194347) (lf 16175194347))) (node (node (lf 10256777044238822162438) (lf 878288799225069596) (lf 1062958370958999622) (lf 10256777044238822162438)) (node (lf 106115288719529) (lf 100066027552796) (lf 106115288719529) (lf 106115288719529)) (node (lf 761883) (lf 112163071557696) (lf 761883) (lf 761883)) (node (lf 1103514964915290292) (lf 1071957876786708536) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29140078338053) (lf 1144021519279570988) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819292319) (lf 7896125284738862252062) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942040) (lf 16107143280) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70926084087873) (lf 1130537662861443182) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 10134610055) (lf 3506491) (lf 9076861011850404134926) (lf 10134610055)) (node (lf 1062952877763625100) (lf 17047249022) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925323) (lf 139649252049020) (lf 1925323) (lf 1925323)) (node (lf 1080992019110461640) (lf 1098963530759962638) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671480967) (lf 3408241) (lf 1153012772662542374) (lf 10671480967)) (node (lf 134702591025301) (lf 1080973871396290632) (lf 134702591025301) (lf 134702591025301)) (node (lf 990910679573217428) (lf 11677958190) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1974385) (lf 137999849750566) (lf 1974385) (lf 1974385))) (node (node (lf 14563860629) (lf 783715955963707422) (lf 1062968266563715152) (lf 14563860629)) (node (lf 1548459) (lf 117658213859356) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 139650862661696) (lf 2056395) (lf 2056395)) (node (lf 140204310323415) (lf 1130537660177088582) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412526040113556504708) (lf 918841538447507508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 9371954882630858309662) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876131) (lf 91269867290632) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 1044917583901540360) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624254603) (lf 3490125) (lf 9445831925420820168724) (lf 13624254603)) (node (lf 131403384971407) (lf 918821195066474526) (lf 131403384971407) (lf 131403384971407)) (node (lf 129757137707210) (lf 8855301941074556616748) (lf 129757137707210) (lf 129757137707210)) (node (lf 68727060930667) (lf 1130533258775068692) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14161207443) (lf 3441021) (lf 118753162035248) (lf 14161207443)) (node (lf 65424633159703) (lf 16107307120) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653084887) (lf 954862085371232308) (lf 135804653084887) (lf 135804653084887)) (node (lf 111225898279995991999184976) (lf 1107976778201088038) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1286173) (lf 1144021518340046878) (lf 1153055653616320592) (lf 1286173)) (node (lf 4362575917) (lf 6420241643651337650206) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 116561923440716) (lf 15101304989) (lf 15101304989)) (node (lf 70926889558125) (lf 140747891277904) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8486322021408760414342) (lf 1080971125838446656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1459221260487163908) (lf 900815594260594734) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7852630117) (lf 130852286480392) (lf 7852630117) (lf 7852630117)) (node (lf 3195157) (lf 140746078683144) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 286725) (lf 3375389) (lf 972886377069330440) (lf 286725)) (node (lf 128105521160357) (lf 1144019869408149568) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027736550504451858438) (lf 1144009974139043886) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 827429) (lf 138005219033096) (lf 827429) (lf 827429))) (node (node (lf 42333143932939) (lf 3424597) (lf 82468741185558) (lf 42333143932939)) (node (lf 1071961176664260774) (lf 1144001176435408926) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 129757137707148) (lf 109962706092076) (lf 129757137707148) (lf 129757137707148)) (node (lf 68727060930605) (lf 1130493676490096662) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46732801187861) (lf 3383707) (lf 135247849717808) (lf 46732801187861)) (node (lf 93696104730988573316399126) (lf 756691609286066204) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 131953475846196) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303419363561) (lf 138001057775664) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 846763051944411276) (lf 109962438402120) (lf 9003083083436616695896) (lf 846763051944411276)) (node (lf 8389107765) (lf 8855211861385427648542) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 123158993305676) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672121417788) (lf 1130533263338471512) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597587) (lf 3162407) (lf 1071975465952673800) (lf 1597587)) (node (lf 8633859947400709554314) (lf 112161125793868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874311) (lf 918844286421270600) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798663) (lf 85221547048972) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835717) (lf 3408225) (lf 1044925280483147812) (lf 112711552835717)) (node (lf 3557187603) (lf 819750799357165614) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192777) (lf 139649520484396) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994217999302828) (lf 1153059503383511062) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 117110136348821) (lf 116561319952468) (lf 972878680488017976) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 7895981168451274506268) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1549291054346960968) (lf 8855401025763917086774) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 68727329415253) (lf 138005219033136) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 158333969612828) (lf 900814494413422636) (lf 158333969612828) (lf 158333969612828)) (node (lf 4228309039) (lf 100066161770526) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 123159664394326) (lf 17114587295) (lf 17114587295)) (node (lf 9408965512754617893054) (lf 1071986464089030764) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1105927) (lf 3424565) (lf 891789697402585100) (lf 1105927)) (node (lf 95119232770189) (lf 1144037463741677664) (lf 95119232770189) (lf 95119232770189)) (node (lf 127557845983430) (lf 116559507849300) (lf 127557845983430) (lf 127557845983430)) (node (lf 1621357445551800420) (lf 747682759824424974) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9731956875) (lf 3195245) (lf 9076861023945032040484) (lf 9731956875)) (node (lf 64325255864341) (lf 12214992950) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385237) (lf 8855355985369596788782) (lf 5973385237) (lf 5973385237)) (node (lf 17114734831) (lf 1062939682415673380) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671546503) (lf 918841536836894748) (lf 8560262136579375169606) (lf 10671546503)) (node (lf 12416622761) (lf 109961632350236) (lf 12416622761) (lf 12416622761)) (node (lf 1810643) (lf 954868682440998976) (lf 1810643) (lf 1810643)) (node (lf 65428660084791) (lf 1153059505665212472) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 88255274414894044026257412) (lf 900815593925050414) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9371810785588483047582) (lf 9371864810638310735902) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140752589652184) (lf 10402881584) (lf 140752589652184) (lf 140752589652184)) (node (lf 141304291786976) (lf 1153059509691744372) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 1098959680723877908) (lf 13356032135)) (node (lf 61026184060967) (lf 864776900026302492) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388921869) (lf 7379508371979579588652) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080992018976014504) (lf 747682760227078164) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9731948684) (lf 3162487) (lf 9076897053841562697766) (lf 9731948684)) (node (lf 9002857885867424759956) (lf 13691387980) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 7527136372163099492404) (lf 1761367) (lf 1761367)) (node (lf 62129856913457) (lf 137999850012710) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118759605059732) (lf 918841536971112478) (lf 1062977062656868432) (lf 118759605059732)) (node (lf 1564827) (lf 1080949680798302236) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 8855392028460266979400) (lf 6510321741) (lf 6510321741)) (node (lf 1144050111280365750) (lf 138003205521488) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10847144912192639614982) (lf 900819991971561526) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630403) (lf 1144001175227432990) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 138001057775624) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 891803990382395400) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 9518673074317735018500) (lf 3522845) (lf 1098987168514752520) (lf 9518673074317735018500)) (node (lf 127555698237606) (lf 918844288233209928) (lf 127555698237606) (lf 127555698237606)) (node (lf 13490512007) (lf 1008905283852566580) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 698139315498287116) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743115) (lf 3490135) (lf 8707754997987748134934) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 109962438246472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966907023) (lf 8855355984270085161004) (lf 14966907023) (lf 14966907023)) (node (lf 110016824881924623630630956) (lf 137998776008726) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12147925139) (lf 3539327) (lf 1071984262045827120) (lf 12147925139)) (node (lf 101717107859607) (lf 8264852999531353325596) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1144013269855338548) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140753663541480) (lf 16844980272) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1302559) (lf 112163273637964) (lf 9445795942803289505896) (lf 1302559)) (node (lf 12953559221) (lf 8264925058224903012382) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 13691224140) (lf 8523604055) (lf 8523604055)) (node (lf 69826975227999) (lf 1153040262265569368) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 1071984262045827080) (lf 1409359877)) (node (lf 59926403964941) (lf 1080980471888609364) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259986953) (lf 1080973873006903368) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 1130531059214909452) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046280383705464964) (lf 3195235) (lf 1107975676205858852) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 1080959577745129518) (lf 12282388627) (lf 12282388627)) (node (lf 1513271053890756680) (lf 7527091332868290822190) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 69826438291503) (lf 137999715532836) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 30238650327059) (lf 131954482741360) (lf 1107986671322398776) (lf 30238650327059)) (node (lf 35737953558581) (lf 6715398554930970476572) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509769) (lf 1008906380411404342) (lf 123709622509769) (lf 123709622509769)) (node (lf 13724904574675183108148) (lf 1130512370469748792) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 352291) (lf 954870334929666092) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 7896071241543333707806) (lf 8523341871) (lf 8523341871)) (node (lf 70925010280529) (lf 9372026971011221946454) (lf 70925010280529) (lf 70925010280529)) (node (lf 70927023841345) (lf 1130537662727225452) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4764803079) (lf 3178809) (lf 9003074034455920082956) (lf 4764803079)) (node (lf 130303739076749) (lf 131954482577520) (lf 130303739076749) (lf 130303739076749)) (node (lf 127557845983430) (lf 15033761888) (lf 127557845983430) (lf 127557845983430)) (node (lf 1621357445551784008) (lf 85221681266702) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 96217938927759) (lf 3162479) (lf 91264834207782) (lf 96217938927759)) (node (lf 93091568025198314593337364) (lf 918839886764146752) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 954858786836348974) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773485231) (lf 1098968479434702884) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429642887) (lf 10469269532) (lf 9076843028238220197958) (lf 14429642887)) (node (lf 499755) (lf 112160655638556) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 9371909865326282195008) (lf 1827027) (lf 1827027)) (node (lf 65427854778423) (lf 1044943975603830854) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 99517145063557) (lf 1080959579020197934) (lf 99517145063557) (lf 99517145063557)) (node (lf 70922862534705) (lf 954849990743326750) (lf 70922862534705) (lf 70922862534705)) (node (lf 827427) (lf 85221680726024) (lf 827427) (lf 827427)) (node (lf 141303352131776) (lf 1062927584632881160) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1188989884648439812) (lf 3260741) (lf 1044916484390387732) (lf 1188989884648439812)) (node (lf 61026049810471) (lf 10470162460) (lf 61026049810471) (lf 61026049810471)) (node (lf 7315529805) (lf 810742499248603180) (lf 7315529805) (lf 7315529805)) (node (lf 109412288176133265261412394) (lf 1130504671472320532) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1187980) (lf 3342711) (lf 1062950674377408560) (lf 1187980)) (node (lf 1499191) (lf 14228258900) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 8265042163909842763828) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722695729) (lf 1130531060959739942) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 237595) (lf 1008913529518686238) (lf 1071986461069115472) (lf 237595)) (node (lf 2056371) (lf 774711505488019486) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 131954818023496) (lf 8389369941) (lf 8389369941)) (node (lf 9372058511608756486326) (lf 138004547862608) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100616656707719) (lf 13087719478) (lf 100616656707719) (lf 100616656707719)) (node (lf 5167980549) (lf 900814494748966956) (lf 5167980549) (lf 5167980549)) (node (lf 1990819) (lf 16844980232) (lf 1990819) (lf 1990819)) (node (lf 3227913) (lf 108856349163528) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 127550328799240) (lf 1335429)) (node (lf 3020251147) (lf 13423370312) (lf 3020251147) (lf 3020251147)) (node (lf 14430036103) (lf 12215189558) (lf 14430036103) (lf 14430036103)) (node (lf 1892455) (lf 1130493675819008012) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720901) (lf 3359067) (lf 9076861016248450646038) (lf 86321394720901)) (node (lf 62126769446957) (lf 783720902826508332) (lf 62126769446957) (lf 62126769446957)) (node (lf 122059348295822) (lf 954857687324721196) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507057823949) (lf 137998776270870) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10537312389) (lf 94568939913260) (lf 1153051255569743920) (lf 10537312389)) (node (lf 135801968418983) (lf 900812294920405020) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 864791192335286326) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896691) (lf 138004279394352) (lf 16577896691) (lf 16577896691))) (node (node (lf 999886538786652302) (lf 1376419) (lf 9445804952201567518828) (lf 999886538786652302)) (node (lf 12685058205) (lf 7527082316872943042590) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 117661971955796) (lf 1843423) (lf 1843423)) (node (lf 141304358953199) (lf 1071984265065775208) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 106501) (lf 3506477) (lf 1108015258624950280) (lf 106501)) (node (lf 59926672416781) (lf 14362894422) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047159881) (lf 1008918477992099916) (lf 7047159881) (lf 7047159881)) (node (lf 16577847527) (lf 1130534357749841932) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 3539303) (lf 972867685371740196) (lf 1171471)) (node (lf 1482805) (lf 819754097892048948) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 819750798014988334) (lf 16309199059) (lf 16309199059)) (node (lf 13503584177088541573166) (lf 90165322481691) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 47832447049751) (lf 13087408252) (lf 9445831945212029468728) (lf 47832447049751)) (node (lf 171528109367348) (lf 8855247889082935050268) (lf 171528109367348) (lf 171528109367348)) (node (lf 14564368585) (lf 139650191573046) (lf 14564368585) (lf 14564368585)) (node (lf 134706416615604) (lf 1044936279022436408) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1400995) (lf 13087637548) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 9371810767442782191646) (lf 12953575583) (lf 12953575583)) (node (lf 106390194929471084095537232) (lf 1080987064193646688) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70926889525345) (lf 1130538762238869612) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 2617434119) (lf 3359035) (lf 828740402130911246) (lf 2617434119)) (node (lf 1062944631225090188) (lf 1335420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5167996939) (lf 1144046258022760560) (lf 5167996939) (lf 5167996939)) (node (lf 132506789388457) (lf 1062934733740933134) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671480971) (lf 3309935) (lf 891803991053746214) (lf 10671480971)) (node (lf 103916265447589) (lf 105562780958784) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237781) (lf 123156980039726) (lf 121510599237781) (lf 121510599237781)) (node (lf 16040911023) (lf 1153011674963247140) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145159) (lf 1144021518205829148) (lf 9076897071433748742214) (lf 118209782145159)) (node (lf 94905178124558540946620442) (lf 116558702215196) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728715) (lf 131954281152576) (lf 1728715) (lf 1728715)) (node (lf 140204310421719) (lf 1071965573368102982) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8412526040113757855906) (lf 1144021519413788718) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744825) (lf 9371909846634584522782) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925349) (lf 137998775795720) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 747680004065902600) (lf 3219847) (lf 3219847)))) (node (node (node (lf 5033287691) (lf 3293511) (lf 9076861015148939018260) (lf 5033287691)) (node (lf 91277957943850287122169870) (lf 783713206245113886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7315496973) (lf 7527136367765052981292) (lf 7315496973) (lf 7315496973)) (node (lf 16040943787) (lf 972862741596012564) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 3375485) (lf 972886377069330480) (lf 10134659219)) (node (lf 65424767508503) (lf 14362476630) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 918833288352202804) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926084153393) (lf 1130534359494672422) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1302683) (lf 89620801880094) (lf 1099009158747635792) (lf 1302683)) (node (lf 9224227824150015983770) (lf 1080956280149770270) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369885) (lf 139651399532616) (lf 8389369885) (lf 8389369885)) (node (lf 2089211) (lf 138005084799056) (lf 2089211) (lf 2089211))) (node (node (lf 6715398561535624495238) (lf 1008911880586788928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1459221260487196744) (lf 1080958479844114476) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 7852597349) (lf 138004279394312) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 129749620228104) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 135247849717768) (lf 1335431)) (node (lf 15772000427) (lf 1080976071694614604) (lf 15772000427) (lf 15772000427)) (node (lf 5973286983) (lf 963875884648546368) (lf 5973286983) (lf 5973286983)) (node (lf 7047274535) (lf 137998104920076) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479126669) (lf 3490139) (lf 747687703466000420) (lf 112710479126669)) (node (lf 1369155863667154990) (lf 1080958478233501740) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1071978770662473870) (lf 1008900882853265452) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1080994218402152620) (lf 1130533258909286422) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14295408773) (lf 107215269789760) (lf 1153055653616320560) (lf 14295408773)) (node (lf 135801968320663) (lf 11275567132) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 9371846809433940754486) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880243) (lf 138004682096688) (lf 16577880243) (lf 16577880243))) (node (node (lf 4362330141) (lf 878297596391964716) (lf 9076897093423981297774) (lf 4362330141)) (node (lf 4362592311) (lf 810734802667208734) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 131955623329876) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106334) (lf 1108013062084804712) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 10000375941) (lf 3211569) (lf 738667307924226060) (lf 10000375941)) (node (lf 90673421184014633310388236) (lf 15033720928) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933703852041) (lf 1144026466813460556) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 1130538755796418572) (lf 16577781927) (lf 16577781927))) (node (node (lf 1215997189164187654) (lf 3260777) (lf 1098968476817162276) (lf 1215997189164187654)) (node (lf 29140480991253) (lf 1144013271063314484) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929188018558074372242) (lf 7527172397661583638574) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192090799) (lf 972867689868099620) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256777044239291965446) (lf 92369916755996) (lf 1071965570347958342) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 7527136358968959959068) (lf 12953526455) (lf 12953526455)) (node (lf 778323) (lf 9371864829330008408128) (lf 778323) (lf 778323)) (node (lf 134705476960436) (lf 1130534360702631992) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 55528894341157) (lf 819750800632234030) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325175) (lf 8265060166213724373022) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095064) (lf 139654083887216) (lf 123709958095064) (lf 123709958095064)) (node (lf 141304358904033) (lf 1108016360619688046) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 738671705970737172) (lf 11208351879)) (node (lf 1433647) (lf 139648916504700) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 7895990184446622285868) (lf 1663115) (lf 1663115)) (node (lf 1080992019110461608) (lf 1107970730014720014) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11745222791) (lf 3457393) (lf 8707908129171172032550) (lf 11745222791)) (node (lf 134702859460757) (lf 13422952520) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406036) (lf 139649654702126) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946281) (lf 1130504672680280102) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14564139159) (lf 878297595452440606) (lf 1071975465952673872) (lf 14564139159)) (node (lf 1548443) (lf 963856090486456348) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 7822338331533634011208) (lf 1663131) (lf 1663131)) (node (lf 140204310323383) (lf 1107994370387132486) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1368103) (lf 1080971125033140276) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 131951999451166) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 137999849668616) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 1062931982679457800) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11476787339) (lf 3178833) (lf 738672805482364950) (lf 11476787339)) (node (lf 105015105872015) (lf 954849992085504030) (lf 105015105872015) (lf 105015105872015)) (node (lf 120960038027404) (lf 105564659515436) (lf 120960038027404) (lf 120960038027404)) (node (lf 62129722712109) (lf 1071941933398343700) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 14161436819) (lf 3473789) (lf 127550328799280) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 131951060025456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 117659824472116) (lf 135804250415303) (lf 135804250415303)) (node (lf 111225898279995991998988336) (lf 1130538757541249062) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1946329101) (lf 94569274638371) (lf 1153056753127964752) (lf 1946329101)) (node (lf 4362575901) (lf 7084324430306089467934) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 954875279510765644) (lf 14832804045) (lf 14832804045)) (node (lf 68727329366077) (lf 140754333728848) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8486322024707295297670) (lf 12886237248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1459221260487196676) (lf 918829992770109486) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 893029) (lf 138004682096648) (lf 893029) (lf 893029)) (node (lf 3277077) (lf 891813885987192840) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90119) (lf 3391773) (lf 1044943972181000200) (lf 90119)) (node (lf 101166412513444) (lf 1144021520621748288) (lf 101166412513444) (lf 101166412513444)) (node (lf 1468229559387742214) (lf 900818892795478068) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15906709733) (lf 140747891277832) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 3359063) (lf 1153003976569258006) (lf 42334217805837)) (node (lf 1071952929991475342) (lf 98967321968692) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040681671) (lf 900814491796176940) (lf 16040681671) (lf 16040681671)) (node (lf 62129722466349) (lf 747682760361295894) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10182836931262867980292) (lf 3408255) (lf 140746078945328) (lf 10182836931262867980292)) (node (lf 135802102669491) (lf 6346391615862070296604) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804653068487) (lf 1080962874937835572) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303419347177) (lf 108862053597232) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 990878240020267148) (lf 109964250382408) (lf 9445831962804215513176) (lf 990878240020267148)) (node (lf 4094009373) (lf 94568603549726) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 1008918475039309900) (lf 6510338135) (lf 6510338135)) (node (lf 114852565098911132447113276) (lf 1071975468972752984) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 1098997064119549960) (lf 7158066364012550996100)) (node (lf 1417261) (lf 112163273277516) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 954873083440300104) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798631) (lf 137998105182220) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552966797) (lf 3490145) (lf 1062939679261065252) (lf 112711552966797)) (node (lf 12282405043) (lf 864786795630952494) (lf 12282405043) (lf 12282405043)) (node (lf 1513262256791060552) (lf 1144008871808827436) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1957999) (lf 747687708499165220) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 117660831580246) (lf 1062950674377605176) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 8264916049926136627228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509781) (lf 117659958689846) (lf 123709622509781) (lf 123709622509781)) (node (lf 68727329415221) (lf 140747891277872) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 158336117375004) (lf 900827139401121836) (lf 158336117375004) (lf 158336117375004)) (node (lf 4228309023) (lf 819742001921966110) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 1008923972597448790) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 1130534364192292972) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1006706695) (lf 3506485) (lf 1062926485121794060) (lf 1006706695)) (node (lf 130303739125925) (lf 16107462768) (lf 130303739125925) (lf 130303739125925)) (node (lf 14497161414) (lf 1080981569588297814) (lf 14497161414) (lf 14497161414)) (node (lf 13282160193960349040712) (lf 85221681004558) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 87420906365063) (lf 3244397) (lf 9445795905419894161444) (lf 87420906365063)) (node (lf 64325524299813) (lf 100065222819894) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327403610133) (lf 112161863598126) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203907735727) (lf 1130533259848810532) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12282224791) (lf 1008895937198424092) (lf 8707836089169320017990) (lf 12282224791)) (node (lf 12953526441) (lf 7896125283639350624284) (lf 12953526441) (lf 12953526441)) (node (lf 1810635) (lf 8855401031261475225664) (lf 1810635) (lf 1810635)) (node (lf 69826975162455) (lf 108862053679174) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 99517413531813) (lf 900827139535339566) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 7896161313535881281566) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 16844980251) (lf 843877) (lf 843877)) (node (lf 141304291786944) (lf 1153059509825962102) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 145136138895364) (lf 3178821) (lf 1153002877057630228) (lf 145136138895364)) (node (lf 34637904994319) (lf 900805697045331996) (lf 34637904994319) (lf 34637904994319)) (node (lf 7315497035) (lf 7527082324569524437036) (lf 7315497035) (lf 7315497035)) (node (lf 1925227) (lf 1130494775867523092) (lf 1925227) (lf 1925227))) (node (node (lf 9731948684) (lf 3211639) (lf 9445831935316424818726) (lf 9731948684)) (node (lf 9002839869819446395028) (lf 112159850725452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 8265006135112823734324) (lf 65426915254343) (lf 65426915254343)) (node (lf 70926084202545) (lf 972868789379727398) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14497022102) (lf 954870333990141982) (lf 1071984262045827152) (lf 14497022102)) (node (lf 2056383) (lf 9372026939125384740892) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 116561655005256) (lf 8389402717) (lf 8389402717)) (node (lf 1144050111280234678) (lf 127553751547984) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 88859811120685952352403462) (lf 900827140072210486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663171) (lf 783720904437121068) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 108862053597192) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 91264834125832) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 1107994367903711240) (lf 1106053)) (node (lf 127555698237604) (lf 954873085252239432) (lf 127555698237604) (lf 127555698237604)) (node (lf 127008023060679) (lf 1080962877890625588) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 1130484879725854732) (lf 15906676901) (lf 15906676901))) (node (node (lf 112709673787531) (lf 3539287) (lf 1062931982679932950) (lf 112709673787531)) (node (lf 35737416622125) (lf 116559508013140) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040648847) (lf 112161729380396) (lf 16040648847) (lf 16040648847)) (node (lf 110016382146554406048989228) (lf 1130504671606538262) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14295408787) (lf 107212853870620) (lf 1071986461069115440) (lf 14295408787)) (node (lf 135802102669479) (lf 8855148809891132719132) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 7527136373262611120182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140753663525096) (lf 118757658394672) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 2080563215) (lf 116561320149076) (lf 9445840978799563292776) (lf 2080563215)) (node (lf 12953559213) (lf 8855220868584682405918) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 139651667968076) (lf 6376054815) (lf 6376054815)) (node (lf 69826975227967) (lf 1153059507812696152) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 2483101701) (lf 3375405) (lf 1108013059601661960) (lf 2483101701)) (node (lf 33538393350181) (lf 14228414548) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973352521) (lf 13423149128) (lf 5973352521) (lf 5973352521)) (node (lf 16577798375) (lf 1062934733606715404) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046286980976582794) (lf 3228003) (lf 1153011673150652452) (lf 7527046286980976582794)) (node (lf 16308953267) (lf 11678122030) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078755400) (lf 7896026214343152943150) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13503584177088541573222) (lf 828752501791981604) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 47832446984211) (lf 1179683) (lf 1153022668267192376) (lf 47832446984211)) (node (lf 1405158271937331252) (lf 7895990175650529263644) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101272279) (lf 9371954895824997842998) (lf 15101272279) (lf 15101272279)) (node (lf 13724936101521842143284) (lf 101165472284728) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 417827) (lf 1080958479508570156) (lf 417827) (lf 417827)) (node (lf 8523341855) (lf 8265006123018195828766) (lf 8523341855) (lf 8523341855)) (node (lf 6510288977) (lf 14362312790) (lf 6510288977) (lf 6510288977)) (node (lf 70927023743073) (lf 1108015258624950299) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1543626759) (lf 3211577) (lf 9076861010750892507148) (lf 1543626759)) (node (lf 130304812884109) (lf 1144046257687216240) (lf 130304812884109) (lf 130304812884109)) (node (lf 15571026121) (lf 123156577615968) (lf 15571026121) (lf 15571026121)) (node (lf 132506789404873) (lf 137998239399950) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671497359) (lf 3211631) (lf 972868784883105830) (lf 10671497359)) (node (lf 101716973740197) (lf 954868683783176256) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771155) (lf 8855401021365870575662) (lf 134704738771155) (lf 134704738771155)) (node (lf 16040943791) (lf 1130537657895387172) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429905047) (lf 10940022812) (lf 9445777909713082318918) (lf 14429905047)) (node (lf 516147) (lf 918820094212669468) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 123158187999296) (lf 1827019) (lf 1827019)) (node (lf 13798732086116386390102) (lf 1130531063107223622) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 125906229469349) (lf 1080971124630487086) (lf 125906229469349) (lf 125906229469349)) (node (lf 8657575993) (lf 8855401012569777553438) (lf 8657575993) (lf 8657575993)) (node (lf 876647) (lf 137998238859272) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 891794094777597960) (lf 3162371) (lf 3162371)))) (node (node (node (lf 145140366778374) (lf 3293509) (lf 1062930883168305172) (lf 145140366778374)) (node (lf 34637770711055) (lf 85771571658780) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448781) (lf 7084369473998944649260) (lf 5436448781) (lf 5436448781)) (node (lf 16040960235) (lf 891797948303196180) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 3449251) (lf 1098979471933243440) (lf 1204243)) (node (lf 65424767508531) (lf 116557897236564) (lf 65424767508531) (lf 65424767508531)) (node (lf 103367511432038939215151174) (lf 109963242962996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 70926084186193) (lf 1062940781927301158) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 253979) (lf 1080971123556745246) (lf 1099008059235991632) (lf 253979)) (node (lf 1400987) (lf 783718704742776862) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 1080973870054113352) (lf 6241820701) (lf 6241820701)) (node (lf 2056315) (lf 130852286480464) (lf 2056315) (lf 2056315))) (node (node (lf 100617059360903) (lf 918839888039215168) (lf 100617059360903) (lf 100617059360903)) (node (lf 6778691657) (lf 918828893258481708) (lf 6778691657) (lf 6778691657)) (node (lf 8929278100447367282850) (lf 118757658394632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260681) (lf 5369102344) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597573) (lf 3244321) (lf 129749620490248) (lf 1597573)) (node (lf 7181017131) (lf 109964250021960) (lf 7181017131) (lf 7181017131)) (node (lf 8486466154191170060422) (lf 100066833432630) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 747682759690207244) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743109) (lf 3391835) (lf 9076897045045469675542) (lf 95117487743109)) (node (lf 1369129474381430828) (lf 864785696119324716) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130855441318030) (lf 117659287601196) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057823917) (lf 1044920335768289302) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12147990677) (lf 95668451541038) (lf 1099009158747635760) (lf 12147990677)) (node (lf 135801968418967) (lf 918826693429919772) (lf 135801968418967) (lf 135801968418967)) (node (lf 1777753) (lf 9371810780636921724982) (lf 1777753) (lf 1777753)) (node (lf 16443662547) (lf 129752774836272) (lf 16443662547) (lf 16443662547))) (node (node (lf 999903581552459926) (lf 1597608) (lf 9076897092324469669996) (lf 999903581552459926)) (node (lf 12684992669) (lf 7896017198347805163550) (lf 12684992669) (lf 12684992669)) (node (lf 17114603743) (lf 8855446078252865290324) (lf 17114603743) (lf 17114603743)) (node (lf 141304358953151) (lf 1130534363923857512) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2483200005) (lf 3408175) (lf 1153051255569743880) (lf 2483200005)) (node (lf 59926403915789) (lf 1144031966183538774) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973286921) (lf 1080976072030158924) (lf 5973286921) (lf 5973286921)) (node (lf 16040911047) (lf 1098963530625744908) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603750411) (lf 3178857) (lf 1044925280483409956) (lf 25840603750411)) (node (lf 31339638579237) (lf 864790094165835828) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916691) (lf 8265006131814288850990) (lf 14295916691) (lf 14295916691)) (node (lf 13503584177088541540398) (lf 90170356006948) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10256632915856606773254) (lf 139648916652158) (lf 972886377069412422) (lf 10256632915856606773254)) (node (lf 106115288719541) (lf 98966515908636) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272265) (lf 109964048269376) (lf 15101272265) (lf 15101272265)) (node (lf 134706416484532) (lf 1130531062167699512) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1466531) (lf 94568939749420) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 109961766567966) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490649) (lf 15033401440) (lf 141302345490649) (lf 141302345490649)) (node (lf 70926889525313) (lf 1153059509154873452) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 4764917767) (lf 3391803) (lf 972855590743834638) (lf 4764917767)) (node (lf 1062952877763674252) (lf 1597564) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679563) (lf 1376380) (lf 1679563) (lf 1679563)) (node (lf 128108474212521) (lf 1071941932995690510) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11745222795) (lf 3342703) (lf 972868784883367974) (lf 11745222795)) (node (lf 101716973625493) (lf 1144019868133081152) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 1008901982364893230) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114718383) (lf 1153059504323035172) (lf 17114718383) (lf 17114718383))) (node (node (lf 7896026205551422750854) (lf 92369916772382) (lf 9445831952908610863174) (lf 7896026205551422750854)) (node (lf 1564861) (lf 954848891231698972) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 1080969472007602240) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 1130534361642156102) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412490009117514285188) (lf 864790095440904244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197728441) (lf 123155906297886) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990885) (lf 90170355646472) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 891795194289242120) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597722763) (lf 3342663) (lf 9003083046053221351444) (lf 9597722763)) (node (lf 96218744414351) (lf 864777999537930270) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 7822284272944942678060) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 1044920335634071572) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161191059) (lf 3391869) (lf 1098987168514752560) (lf 14161191059)) (node (lf 30239992635415) (lf 1144031962760986710) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 8265096207105371308084) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129454063665) (lf 1098969578946330662) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269907) (lf 107212987924510) (lf 1108016358136594512) (lf 1269907)) (node (lf 1548349) (lf 11275583518) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 1144024264971616328) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 135250333057104) (lf 2056435) (lf 2056435))) (node (node (lf 8486322024707362447522) (lf 1008913531800387648) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1459212463857270788) (lf 94569275293740) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 860261) (lf 129752774836232) (lf 860261) (lf 860261)) (node (lf 3162383) (lf 130849266073608) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 140746078945288) (lf 1597575)) (node (lf 11745452171) (lf 1080976073842098252) (lf 11745452171) (lf 11745452171)) (node (lf 7047028807) (lf 1008911880922333248) (lf 7047028807) (lf 7047028807)) (node (lf 7986864231) (lf 828747552983023628) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552868493) (lf 3539291) (lf 891802890870849572) (lf 112711552868493)) (node (lf 1369155863667154988) (lf 11543904300) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 53331750395977) (lf 131952938975276) (lf 53331750395977) (lf 53331750395977)) (node (lf 8855504637150434525356) (lf 1130534358420930582) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295670933) (lf 109964250185800) (lf 1153056753127964720) (lf 14295670933)) (node (lf 7010591510958326464662) (lf 92369446731804) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 7822338321638029361206) (lf 53332287332425) (lf 53332287332425)) (node (lf 16309182643) (lf 134150821412912) (lf 16309182643) (lf 16309182643))) (node (node (lf 6509813789) (lf 878300894926897196) (lf 9445831974898843418734) (lf 6509813789)) (node (lf 4362592303) (lf 7084369466302363254814) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 1080980467123880020) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099734106302) (lf 1130538761970434152) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11074117765) (lf 3244337) (lf 738667310071709708) (lf 11074117765)) (node (lf 90673421238059478307651596) (lf 15033983072) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874249) (lf 1008922876038611028) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1153006726154289164) (lf 15503777959) (lf 15503777959))) (node (node (lf 1215997190170861574) (lf 3309929) (lf 1107975676206120996) (lf 1215997190170861574)) (node (lf 64324987412517) (lf 864791193677463606) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 7822320302841473335342) (lf 1744981) (lf 1744981)) (node (lf 140203907735783) (lf 1130522264732368932) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671546515) (lf 878296495806578716) (lf 1098987168514834502) (lf 10671546515)) (node (lf 12416639145) (lf 7896071240443822080028) (lf 12416639145) (lf 12416639145)) (node (lf 778315) (lf 8265096213702441074752) (lf 778315) (lf 778315)) (node (lf 2023543) (lf 1130537659237564472) (lf 2023543) (lf 2023543))) (node (node (lf 10773132750418740527108) (lf 878301994572759086) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819226783) (lf 8855355976573503766558) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942040) (lf 1144046255204171888) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304358904001) (lf 1130538762373087342) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 738671708118220820) (lf 13355835527)) (node (lf 26941189349415) (lf 139651063988348) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772246155) (lf 8264925065921484406828) (lf 15772246155) (lf 15772246155)) (node (lf 8855486620552901755048) (lf 1153059502846640142) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11745353871) (lf 3482023) (lf 9003074048749571244070) (lf 11745353871)) (node (lf 134702322458773) (lf 954875280852942924) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098997070630109332) (lf 1144009971320455214) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 62129856946257) (lf 891803996086911014) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14564139157) (lf 878300893987373086) (lf 1098997064119550032) (lf 14564139157)) (node (lf 2056381) (lf 123155772080156) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 8855355999663247949896) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310192311) (lf 1130538759688732742) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10846928735012479320070) (lf 12080930868) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 140750441922748) (lf 1080950780309930014) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990887) (lf 10402267144) (lf 1990887) (lf 1990887)) (node (lf 3416479) (lf 90163174998024) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7453250302387237781643) (lf 3211601) (lf 738672807629848598) (lf 7453250302387237781643)) (node (lf 131404458746023) (lf 1080950781652107294) (lf 131404458746023) (lf 131404458746023)) (node (lf 129756131049612) (lf 864785694777147436) (lf 129756131049612) (lf 129756131049612)) (node (lf 68726792478797) (lf 1130534358286712852) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 129749620490288) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 1179772) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 963869284625989684) (lf 119311441649815) (lf 119311441649815)) (node (lf 111225898279994892218925104) (lf 1153012774474874918) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 85837127663780156267462668) (lf 94569275613228) (lf 9003074076237361938520) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 7527046288075924013086) (lf 8389140541) (lf 8389140541)) (node (lf 14832803997) (lf 9371900864724097204300) (lf 14832803997) (lf 14832803997)) (node (lf 114852675792889672658419804) (lf 1044953871208480856) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 101716168335525) (lf 13087801408) (lf 101716168335525) (lf 101716168335525)) (node (lf 1630279) (lf 963865989043896366) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 134150821412872) (lf 7315693605) (lf 7315693605)) (node (lf 3162391) (lf 101160438923272) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p35792 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7435085e508c21ccc25f83f6a627180426183fa8a271a7435085e508c21cd41fb84c321791446288854d0a254c461078c2ea61f14ac986c4b30a1d02ee00580baa61713141fd5309808e414a001c0490276000c0365307806201b2982c2fb05d54c0e42f88c10c894c0620c92ff8bee192297ec62509da101297dd2dd009a4be645f806d064f22843f84325864a0d8419352f7809e063c09c52f58c121982979c73305561a92175c1ab05d54bc61db91b4a5df4a0c32552ed8bd6177c975c4ff082d0bae30e805503c90b9e175835905cd483e032920ea5d305242cf850ea5cf04642bf84dc91cf16542e0474f8ba21d3c45688f311cd4b962d086c50f39487e1e0921ea5c70dfc1bc837b18d94b8630c85f50e26190c45b88f111ca1d4239ec45709291cde3948b548d4b1cf42eb87368d431a942ea86a0a5bf23f4419c8df10654b7630d8648a5b701dc05452d98e2a1cd2185c0d5004d0c1e185830706e94b5e1dd83bf03f94b561dc831ea5a717b401352d18ba64b3e2ea86d8a59b154424a52c590be2302418d2c510614b2e03b80e0a593166c2af52c780ee02b2880c077004d1dae38a87388ecf1d9c2ef876aa1fb43fc88086dd21f949c61aa927111e94b1647c8906a3cf05d48f3855ea58706cc960c63d03f94afe2bc925aa44f0ecc91345c58a86151c24945c38b8a150c2e152bd8af6496a42ec35510ca217295dc2ff25732424424c8ef10914ade31a87950ec94ad636287c883330efc0cc47d18fa222da0c5c17303154ace1d986d8a56316642de52af80ee02aa956c1b50436009a955c40324fa01ba954c04d24fd4a9e17981e4a54b0ecc1ec52a3819603aa950c01d0bdd4a7e3148402a53b154c24a529b80b2101294cc81f11c3234c4705297854e0dd294ac35d06de0942949c1b30c7217ba948c1ab05f6019c947c1e5251b47243f444f781f613dc25e528b8b2a12523e8c7d110e6100a944c06b1037206c943c8f30fd522ee45d883f91d620fa942c64703c64a0e8e488b6907723c441d5281a4d221f293fc40300d649f643988f10fd149ee21f84251bd149e610c8282910b23bc44252778dae038424a52758bde1ddc38d855ea4e718b432e5271920a2152937c39f07a549b61bf8780a4d7159c3bf526991e221ca933c54b0aba11f2609c2f3182507060d481c08f031dc43c0477f8ee21dfa932c05d24bd498e3b883850f014986316865aa4bf019424a47178eee1c5a92ec5f708620fe292dc5950b791c5e38b855ea4b317dc21a8648909b0cc4059c82511e22132057c5a507861e8a008c0af002202ca8e5c3bb2395495e2be847ca4ab1dd42ce875f0f41494e1c486890f09065e0ba819687c7165c1f147d58ac6147c2da43e38eea1f041db87a287c30f8c1ab83e08fa700343ea87d2a4a346ec451524f87821e92926c60b0402197a925c1b3061a080c0fd52498dca185c32548bd8bf20702428c4fd082d041e3ea81068faf213442887d10fae239445e92478ea6172c32452458c12197291ec0012479490e1578374909f48fc42747a58eea1e9272cc8d310a1238e2be855e8ff723cc3fd48cd91e223323edc7db11c5395e72c8e570abd041e3fd8106a4832284437523f91e6206a411c7150ed11f763ee882280ff05e403f523d8bee192491dd1ff07f522464698890a47315e491bc45708f948d60e48026901f00840ab41238246203a919c619240148c63ba81fd0c7218f43d2522f8c7a07ea916c1b303f946b62bd91aca4570e5c0c44123920a228a089c1230226009a914c10f023a009a913c219051106262bf8188a44b15f426d52238dae1262910c34723f106662d1817501be0662904c1732411487e3ba85a10dae1e8a90ec1b30c7e07f290dc39107bd486625984e0a40f05cc903521790da1ff646987fc918f23ac46352158e2a1cca909c57908f948464798868a41f18fc0fd4887920a221a906c8071149482e47c8830911b22a444647e18fc2222a904c581240f0e440c5520590de228441051af8b0246ba901c14902cd480600085f707f219248ffc86911e622e246cc66f0d391bf646c86fca3fb211447788fa9207086414248f78c5e196a46ec6090e6a177c32d46658ba61d92331c6630ba6199246dc7e511fd1f7e31a87648dff23dc34287df11b61bfa46cc903120a23623f1c7e311b9477e1c391dea3f746ec47a51f9871e0f628fbc34707b146d61a191b4851b0da414651f58146062a8f9c1b5036e0dd28f8c21904ad47be05a828ca3db0d6c14251cf8ee2473a8e9c39d23a5201e47c8806a3d747641e951e9838e0e4c1284c8786fe0dec64351e781f6065a8f2c3e707d2157a8f1c4b109e547068e086fea3c31a1411f51df8aea1a143c251dd854e476e10c839306e947668df8860a3af0e548eac117234d474e15182fea3a30cfc0b351cf8aea1e0a8e6c11f02d1472e0ba8147032d4726478882490c724341e987e78fce218a455c7d11156174241cc8df1071471e1e083b30f8d471607a8026a38705d40cc51c191b646fe47c88f6a37b24144074813921622a440951bb920a240a8dcc359064146de1a091b5871a0f628d9c39304a546c62e888b711e222aa8d7c173014e46b61cb818a8fcb1f9440551ab953e021c572418982e604640c451a98bca17740ba81970292051c3b451a782e606228d2c45b0925) (ReplayFast.packedGroup 6 0x1fc4450884110a606cc318831903fb4c5c9ac825d03fa0bb419943198fe2228442087eb11e621a40d985c90b8e17c49b19365066242d431883e51d763adc0188601217a1c542f7866f0ce219cc85d86af062a487418c876504ba140c28383c1262a1e8c2af83c7242a15dc3e64315862a0c6c1ba46af8be21cd43998393097e1a8423083f6866318c41f28443082e196c27e84ff0db61c0438390bf20fe42ec860804900de1e2c3f883310d5d4d9e2e392a8a6cb42cc02685c725554d8e2fe90b88e8b01243a2536190be23b2456c8f3115a1742437c1b303f51f6e3ed886e91cb23c447248d58fd601a23a2c03126261ac694380688663228446a413da16e04f43a286310d6242fc19890b1061242740d5804b0c4e4d0e03787f1114220ac0f1934d21411e7e85d848f20a50c2685f86071d7606cc10181fb0cba0c2438087070f3d0cc635890bf00e21fc4450882b06624274999c1ab00964a9e31392a686634ccc85a80710fe2228442087eb11e621a431886071d763adc0d9833105da48740fd825d21424d6401883f926260fec23090bd097e47a486083cd052e4c5411390bb0cde1a7a8f4d1e92632093c12492f3238e0dd2038c06f000201c2198c7eb0fe223cc450886910a60cc415a803126260fec85e876b897e1a92358d333216a4d0c84e804b00de1fac3f888f3114221a442986b126ae42c2358c6b106620ad43b553438c6206cc9a1935fa162080c9a5c30f03f54d0e99990b526860004024807120fe1fac284831d11e621a418c5343a66642d4303806f0fd61fcc479885f10d2224c9a1831909ca148425f80312626485485e534386560c749a5907ea66b00c41fd53338c620f94221841709fa42fc3038ebb0cb61c0438392e5217643043c58d748e8b1d1484e933921651d1685b8633036604f43038ebb0e8a42c410181fb0cba0c3c18487010e0e42fc3cfc79f217643043c58c588e8b42dc31981b32166013409e86070e8a42d403787f30fe2217c450887710824ccc0fe844704ba42849ac865aa6674ca499a90be8e8b42dc31981b3027a42cc0268607006201ac3f587f30fe223cc42f88a110d221dc420874505da07f412e90a126b20fe42309333268547a698c821923d21a92999c25d05da3aec9ad87690eca4ccc27d83c121821e8c1e6866f052e4d76113869ea6b7179434d53598db61c1c14e83cd21811d16859804d006201ac3f888a110a61d129a2c3cb06654c5e38390c1079a4282925c629255119f698b869a827b42dc33e9345216a04f484e804b249642c403787f1114220ac3f588f310d2012c0d590a126ae42fc31381e3269b4d3413290baa6af00c41fd9313098a1dac85e82db20bd4d36247905304c64282925d357268a42d4025806f0fd623cc43487f1114220ac429934d20fe492c17990bf0a120c62925c04b0356492a9abd345216a012c03787eb11e621a43f888a11056214c0d582ed249707941988627056a1dac85f46b185da0bc418c83138a1241fa09ed345216a18c40d983132162492c101907f03f60124176830f00de42fc3f987e909d6217c47888930ffe04f4291833d03423082189d0b90626428401880710fd61fc447988a1108221a4358535381a203aa18cc6310ed21c549a790bc86274d1485a81b307ca0bb49a6907f06260c649a95355891e03aa9a9c03126a601c4943d28710d14d4e75d8eb700620fec1fc84c500e212fc23a905f0fe240fc07a88a1007a214c013833100f20ad41ba9351830204a29a6d34526994d3e0189312a69b0cac9a5c12b02cd1dae01883fb262612fc85e86090ed54d2637086aea68b18c41f28443082e13fc27e907f217e012403787eb0fe61fc43f488f310be2284478886911da20ac42987ff268a42740d5862705f607929a2c63107ca110c20b84fd217e13fc83f81b3268a0bb417a920f040642c29a2c443268a42c49a3c203185d4d1631883e50886105c27f907f009213f485f84e500620cc409e82b526764d143a9861f2176123c0c79052a68b1c4438990bd0c121ce233ed0b9216e19f4859432f87960cba9a1d0bf26831894954533f835618a40f24a538c66492a358c3cb0c6606cc85081fd04ba0a7414b868707f119f6026803100d61fcc42f88772672427435890bf25fa41fc33e8633249642c4026803100d61fc4450885314a54cee25f83fa94a70bb43a2d33b066519f699c909d0c660134018806b0fe6217c43b86b1217e4bf483f924b216206cc0fe825d21420134018806b0fe2228442087f310be21dc312840510a61fac47988ad07960ccc14e82970e8a19f43428a530ba11ac6026803100d61fc445088530fe6217c46b88412672427443b86b1061e42c41768333061e42c499dc3cb21411ac631981b303f607f4101825d214242c499d90c10d62188485d87950ece4cf627284008d63101427287670f121e5485d86690dc21ac299dc6f1079a0a7299cc04d265d4a3e0d582f1251e01ba99bc26303c54cd618e932b20fd4cce3b492b709ca42ec3108404a66306ac31481e5080a0bb42728768a65f01bc3f9932d90be21dc94f532b89d21002994c62509ce1012993c3c30b4a065a981d30310594c963b387690c6a0f8a991c8a110554c862f286d8a63f17cc324531d8c9249a445b531b84ca078a98cc69d262f17943995315853a0a5c37082272172)) (q (ReplayFast.packedGroup 6 0x18f418783328d731fcc9628646827b3f8c0378641041e082409e82ed0d7242cc1f280650c7e487420b84e502be417c01680f1087223a285bd2c50fe523a6024806d0fd223c43ff92f720a6034456e48d18dae493a35cc04900de186c21681fd25fa101485f84e50c7a0cce41190bd0bea057c82f802d25f507f6037842d03f907ee3768646827b01240af905f005a03c40fd90b307ca019431f841709ca04f20fdc06f085a0cfc68d406f9fc607ec02581ab216e4dec318806f08320ccc83f84e3006242fc31390a111a24dca199c6b903f601bc17d90bf06664e02468c1fb269a4dea199c6b905da07ec02581ab216e4dec318806f08320c6427e805f0ed21d9c82985d70cb61b1485083332176098c31181e28b9b018c2e646b98d724282246c48d0abd1ae60fd81ab00961ae485f86270666079235cc06f270207ec02581ab26f642dc18c833300be1ae40ef44e387ca018c28484168667209447887e903f6012c018806683f7427427190b726f618c4037841904064bd485e8065036607ec18790bf0e260bb40fc825d07ca105c27286630cc21b6c3648607217642e430f86690d66234447588e90ea502ce05983328f3f09943cf400b801602f235cc26320a5138e9bf909d1fc6012c9bd84e300c6017c83f938300621ae485f862725211ae603790b7086e42d430390b90c1242f42eb90b120fe4dfc84e82f120a6012c9bd86311d6e13f43b487630f1216841de819b0d7242ec3ca90c10ef6063c5f046b98356188c138866903ca4d5c35c5383a6f64dfc85b863100de10649c144e3a6fe42748588fe3216e4dec31883e500de106420b84e506264e1485e84e3217e0c649c044e38096189c2715385a6f601bc20c90b70c624dfc3049383840e19829bfc06f1fc64dfc9c0c43721694dfe85090b726f601942e6907f009242c418c90bf05ea4df6018806710a71fc4450885326894dee9bd8fe2909b0b14426537b80de108485948c591e6231224dc4570abd125e24b854f09354de630084cb0e592136179884d254d4dde47887f6a6eb23ac468537383c64dc641288f126df1fa4033536b90760a6a9acc1ab26b14d5e416885f11ad4cde3de88d38b2e170205fc18f017d21561e5829c9003241442a8354827b04ec03380bb9002234c3f7406fa16e04f405d933700be414c7f1806320fe019484e8045214201bc85a932f00e20bec3f587f1217e23cc450886910562a2c2e3935680df428422181ab0c62098c03787f1114220ac54581df0c4e188c17690bf217613f43b387690d8a175c32d533780c601947f1804500be414c84e90b120fe0bc4850932f8356098c038928d03bd4cae1db87bf07bd40fe2628039021102ee85b80bb02792a2e0d5933690e716542dd431b8e2a1d8a05dd0b3017642747f18045265d07f643988f10fd201c205dc0bb008a007403090b320fe3f8c1018633006201a43f9831b10be13942768877217e07f418790bb0ed21d9c0fb85d70d8e197253cc6070cde1c0434f4745858a132c08444fb8b8e100a18dc7f310be21dc20040bba166011405d8061213a4cbc7f140bba1660c6c02290b11fc641fc27d909d00ba414c3198745003a00c403487e911e21fdc3ff818f14f20174829804505da02ec09b4a7983ee097405f4a73a0fe414c0c78eb7214203ac1e58a7315160ed40c94745a0fe3f8c8588045001e006c00c84fb00e242743f9805d03da217c43b92fd217e1d1499590b48e8b3f8c03887ed11d6205c3f588f310d242848298653216200c429885350ed21c5438e90bd0c020fec1fc84cb08c2417c075818f079606940bd80ab025240fc1718087071a0e4c54b431b9fc642c48598a7920fe011427d909d0c660c6c85a86610c121d1485e431b808a41fc27d909d0c6600c403487eb0fe623cc42f886910ee4bf485f86610be2175c1fd84bf063513ee314928e863741fc75b805d20a6063c18d84fb032a2eda18dc7690a721d8c18d8597032e2eda53cc167008a42c483f8fe3006201b43f888a110564db484e805d20a61fcc42f887725fa42fc75b936b01d613ec0c7819514f14db6178933ea6d741fc75b805d03da414c0758767031e29e42d28194a6d30edc8db532d80b24cb499f53618366483a271d2a70e261d4c9b0882c89bf137c2a284e2a65b4cb4416413d827a3f8a9b2c6090e0a49ca9b1c57f030d4d7e2aa854f0a154d660f1829d107720ec412534387620c7c1ac83d8a64723c43ff531785e2079298ac45709314a9e0d592a686270bcc1788313217d4bae334868ea38f111c331485189ca1d9a3a8c0f102751abe01e91c48b9b18c41f2844325d5144e2f085e3004d141e17d92fd267e0cc6991887486330f94317844310a107f63108402827b42dc0fe813c8613053c0b341fd8b9a171c9b2850706324d8c9b2863103660c2485890a100e21fc44508853108207f42e485c70be24d8c9b28331216a18c418c8309216201c43f888a11082214c3f9885f11da1fac4798869217e428475d8eb70cba00c430090bd0d5e0bb490e825d0ea243041e68297066a089c15a85128ea300c403887f310be224c3f588f310d247a48e384bf07ee149423085a70d361f1433785a10f491abe2e585c70ea20ccc3c483c7079a1f1c86043198b8e4d942e683190a0f4274025934286334d9431881b321424d7c9b1936500e2) (q (ReplayFast.packedGroup 6 0x16499848df80924a42461c42d25f522f630e8c2883f717cc0fd48698c3a21a2412c175104922d60d9923091670e248f048b1808e4d5a426c04b109922be0258a8a8a0f016428348a980b24db2453c1a9117922863b89252913f16048fa47878ee21e1a0e2c1a9038906fe0d481be838706a40e1417f82da05fa44ec32d23a506460b7819083cf06ac0f341df8356077a0f1c1ab03c507860d581e08f231dcc3c848658ee2477a3c1c7710f051e163b887848f271dcc3c947f1886a1fc2425c865109520564328814901b219440648579152215a43dc8a9114d217e454887a8fe7217c3f947d991421f6243ac8a110e921e646f8878908b23bc42247f991f21fe23e7c8f90f9d03ce47c80f290b3241442c488191d6220240bc8eb102d1fd647987f4801b23c4006466d918619b2315c8b50c55174645985d0913722c42e84897915e17422a0c89f0a81225644d854090b322542a04857913a15023fcc8970a810d5642c83548f9f215c1aa40f38ff203ca006c7cf00191f663ec800ca41f183498c51e98bca1a728eec17326c5473e2bd92b0a35b018c976510180b24cfa27bc3e909ed43063ba92e4a17f016494f50bd876647e285dc633249942e60b991ac81ff05dc07f47218eee1c82112c1b504491e763ba879c8f431dd43d047a38eea1e8a0fcc1b303f107de0d981f6830b05cc0c2418782e6061a0edc1b103b507660d881d883ab06c40ea41d78362075a0fac1b303e919de3bc8676882f0f9420b42b3836e0aca25ec3e9097906560ba8194833705d40cd419382ea064a85ac38b239d214e030885291a3168446844e38c76138a529c06114a542ce1de9254815f1dd405750b180ca4872850c36906c60c8284ec0270bc207e244cc13f004d0b4e21a889884b70b4c1ba425584aa0d6c12d507f8a8e126282fc6dd0c85216e2a0835510b622723f8c0390fe1414e06880e89fc7150c75dc54709293ade1dc91dc9017202c1aa885b9152216a416c85f10593ad622b8480827b18d409e4c2983560994372928491db4a0c32348e98cde46923e8c61b0fa1230633785ee913300e492c91ff0fe121a695392830c91214e0d9831d245d20960d992d70325208e2d1880388ae124a3ffc1b326011fc62fb930a8faf18f418788228f3f22843f880708a4303dc2af43138bea19220f2c1ab03c907f60d5861d262d04f63ca8762817b01840d9831d2581000e00190a080eb183490a406f8c36100a001cfe300ea04f4189852100de110427281fd216602f43ff806f088206cc9078eb905da1e7c83f885f0fe6200c001452186263f8c03a813d09ca07f4859806f0c8208243eb907f0a1201bc85f861903fa42cc032830d243a110429087f790be1fcc038452180de3aec75b8893118214823ebc06f08821f5c03845218c92192c98f85210be217d436d86f5217212fc44c47d789ca07f4859806500de11043f9885f0f3e487412e87e911e21fdc4608049249242ec14080bf20a51e7e47688c100de0bb418790bf0c32491a189cfe300ea04f427281fd216601bc22086412162083c3cf907f0a1242fc3eb9361213a0c4c41247d780de13940fe90b321621e7c83f8509217e186422082ed0fad209630c87d78fae4d123cfc06f0882012443484e503fa42cc03784410366483c03882ed10a507f603784410c3601340fe8404827b01bc7f18075088223a409e8c29017a3ad483f8eb9213a1e7c41288f10fd229cc0ac905e9d7306cc9b94eb5817a01bc2208eb50ffd1e7e037861d0356078c9ab879e9d6b06cc907830f217e13ac6244c2991d20f9403780750a2e190410480650c7e113c20b4a73805a01b244cd0bd23d2430209ec06f00ea145c320844f0279222e06b80268fff42749a58070827b01d47f190b100de190410788e907ca1104614888b20fe018c3ff841720be18fc016909d009604f2445c3e500de11042758049217e18ec20b806510d3427430e928e8fff3f8c0378075088226144c380f5151a03ac076805b007a4402264c1ab263504f61f2806f00da1fcc3f8885f114223044159249027a42ec31b8416827b01bc032805f213a4d5c82940759fc601bc21c8fe3216a04f44748a7300ea417a05ec04b26f606cc84e407580ea41fc03887f310be230426490bf017a4d3498444c98fe6217c46092f6817b4d2c84e81b3063a483a03ac02d009201b43f9885f118201d497b90be80eb00b4037804900da1fa447887ff0fee1fcc42f88c10fd623cc43480f107fe3ae475a873f0c764d2c9a6909d20a606cc907806503f20bb412e813b026e163c2fb83fb017a12c4264807509df13bc2a0888b11de2262539d0b514e6057c85852f7a5ee30ba9a5c06f0c3a1fcc3f8885f11422304415934d26954dee0258049213a41fc9b9c30d241d4d5e30e8a8a94e723a485a813d1fc6056c0388a730fe6217c460934d80de123c92490baa6972a2c82948e991d242ca980c63d269523a67f1804d00de10b430d88e8827b01bc320820f027a057483f48e983fa100a46bc77b1b750cce8ff92dc827b3f8c024806f0c82083c104813d08320ccc032803100da1fcc42f88c111ae4bdc85f84fd11d14bde037861926014b16337869a91d306cc037830f25821d9c12e86d70f1242ec30b86e50d6d0cce09e84191fc601240378641041e0824859861b03fa4bf420290bf09ca) (ReplayFast.packedGroup 6 0x215414f829d232e08a41178267086618141fd81c307f212fc15a82b708d6118c39c885d0e2219b444d862b080212b42c384b10a81210636d905b222602fc955918b0e0a45c48cd80bf108244c431c936303f20974a129035008e4ff403587ed107e4dbe1e8829ca6c721048989035008e01948a89035084e50949b1806a908340d402383cd108201948a8842700e24d8e3f688812721210681a80bf0c723ed47d881f904ba0a744208327284200a4017936ea55702fc31c92ab26c54f8e19393e2a55740d4023806522a210b430d92aaa85f20fc14d542d8c3610b4017942b8bf213e233ac6750449506e36d864aa80f17e430b86e5275200ca8c9c02b008e01aa35cc1ff1d7113e635c806a89eb13e427a855e817f02fc8c590352326501621f9170a7934f240e153f988c20fe28c9d113232602fc8c5889520691e7e3cf88be912b01c419388bf249121e6302930a817f02fc8a893f9232602fc8a88621206a1ad601892a88d5f11dc43c8894817f02fc8899193206a3ed47d8805f22e21ad400080490096425487085cd230210f403887eb0fda484491f88810d5e431475b803f280e413a357d171206a17348c0843d0366017c1f29417280a413c83a80770d5d1ad68b890350866464c88990350d6a41d401680670fd2472426490e10fda22043f5923f242202fc8b8805f1f6a3ec4a03904f280a504e862803f1d6d501681a802d0c6218140e1930b27de0b248c09131232e110c10192f48d6b45c481a940500621ad2a02c43320691ad68899193017e45c4374805f07ca40d403587e90fda472441f8881099243840d99405209e01dc01e86b5004e03d484a536fa18a3ade1008eb68d6b04ac8c99113099243840d980bf22e21ba402f863107ca01dc01e86b5245a07e4013820101ee0ab4101936f06460d5c1b1825309521184058536f9f6a3ec40c1848d89121232264c62309911ad601e9113232602fc8b886e91f6a3ec412e829b044e1ad49b7827d28254dbe0c0803d00ee017c1f291f325b7042c01346b581a24b6a05fd113232640d482d82690d6a44c49b791c926ee506c8708a53017d50a6254942791021fb29b7c6b52262509481a804726dd509681a8029005e00b486290752847081430582d703b11ad681a80310d69506e31188ae90ab0b0ca0d46b78c12196a35ad113232609a481a804728421fb441f88550dd245c22e7c6b50b9e1adaa10c0672069507e230941d8c0a0fe2a0dc603038550661608c06a82f18149805415854e0c8a9e4d3c90211504e870862303c54f4e20c93d2a823188c0258271281f01aca06d28d03c5502e3058660a81310dc8c054078dd2501623784a8a80718c42218660a8031b6c32e53f7a7ee45429ffc43d22e14ff681a843322e14fee31f81f8a4ff1884026802b24fd4fe681a93f7884e45c29fac6f7084a191a9f9c88109514e7e9cf83f8a7e34e148704033806608c40e053ef80720b040e153ed80aa0bc40f253eb8c22076245dc29b1176192a9f4c09f08fd4f9e0a180fea7cb182c0eb53a9a47e4ea29f1c8bf0c954b2625992c8a7c315342de53df8076181498582c127bb21c43ee81c2a7b70f2c0d353d980b218a4264484f909e0cd29ebc6db0cb54f56274842308094d2e316934aa7a718140e0920507f53ade319860b10de07e40ec8eb703ad4f461c783d9279f0d8c12b40bf817e42525d0d30917414f362d18196a79710c48b853c98ffa207a9e3c117072a16048d352ef8c3a4bba242c7cd0f8a0f543d2447f88fe151c24253c58c520164132921ca71f00e49c753c38c7e03440fc53c195ea2be49dfc51915d90cce2fb833325214ef691b84570a86124a9ddc2810c7248b28efc28123bd4ee697d9290826f03c409b53b7867a0f62124c2490ce601e29dac3b107b513ee01a846f09f54ece419835489f712a443f887d242249a427d53b18dee1b8c85453af854e0b829d6c63d03f1088611085eea75747fc32553a99172190a97bd26925ed4e9e2a9855d09294e962ee869a80f301e411240bf809e02fa9d1d29108de19329d0c46310b14e7e8ff8642a73b0edc1ef539b876a0f7a9ccc3b512094e5e31686070e0219729cac60924e54e4e236925ca72316cc256464d8c9a12a29c7c4c507ed4e36303865ca717128c57d5389877a0dd2977d2e50dee4bba9c3c5af09594e1693490bea63b186c20185f726394e0e2d291c2a70315e423d5291806a4a429bfc60107f50cc60f2833108094dee85184eb21594dce2a785c0a6db18bc33053638d9207e29abc391234d01ee03d80aaa69b0aa407f534b8e0a196a18dc62f06354d160d98026a67f0ab407f53318b8e0fe298fc54f0b791936440886a8c9719342e3864aa63735a409a8d1aa63316940cd53179d623acc2af53098b460652980c46f07f113ee27d83f8a5f747fc960523ba58217dc01c923aa5ef22dc96052ed88ba1262972c05126ad4b5e30e81e2a58317dc323529f8c6e105a948c46f24b9487690e90bea50b17d432652838a9a155424a52558116009a929c7c307c149362cc91c2a48f15ec0c3523180a648be85f862904c6487643b882d03c547d63828662a3c3496c2ca907ea3bf18e40fc51d38aee239a75dc5950e7930a62d183c3238524162d191c291f3181c32d48f38c7e105a478c631082d02de05b87d291df496c2ca8eba91d7)))) (q (q (ReplayFast.packedGroup 6 0xa8c1c28729020a0b3442388450fca23ec0bf8787010219e412b53cb8e9636a28fed1fd05994eee174836904a54e561ec939186c6094a9bfc08102fd4df61db87c107bd049609291a6a6df053401353638d122d929a8d1fb0f054cbe1d983dea6470ecc14452ab899e157a93ec57b26ad477e3a58790a38b153426c519b854620028cbc3810ad6021c8c5c10502fd4606066924ca2e314cc2bb85bea2a30d1c1f05131a3f61e42446c88d1215444e30881d4a1c3026c0c550c58c1a4d6c39a509589ae1a92840c3af03221e44095873f064541d60f48282a0b7182c0ea504f8af6481a81ac57b03153f561d8833d07b93ed67da903500b2015c7ea50359f6a3f9402a8fd69f6b0124025804d21013ece025842b0c5201b493e8404806718140194fb1808e019a2a0d3ef098f206c0384183807a04a40b981830abd09fe02d91c4801740d4018827f017e002c2479151206a45c421384c700d509fe05f800b091e454481a9171084e122c24884c70a8209fc7da8fb10fd61fa4908923f24d242fc20190e10b8e06cc02e82010406444c8629131006600bc0e081c3209e089c160807720ea00f41fc84610162060c8f2855f01ee009a7d7c62903c5216e258885a97434a2401948a98b8e078a263c0bf0016131c81a4541801602fc81a8541098f01342634541801602fc263918b0c3640d42168403206a462c21688770fe6150241cc05d27750d56017928908d509d630e804b25ae079415183a504ea20e41aa48418c3a17e437b864684ff002c05f903504fe123c9fb427f817e002c13f84c7891e4542198c03f01d90be6265937e84ff02fc81a800b034a4384025827f0fd24c1a17bc4e505da0cc213fc0bf001606949f841fd8062230a0d2c05d23bd002e0fe93fd206a416c023803100d61fa48e4800b034a438413f90c50082508c263427fa06a00c49fe905b008e01ac3f5921103fa002c0af9181262609fc0ac9095065648fc08081a521c23ebc7d981c103860e048898229265e0bdc17c880110860b3238cc61d0c910a5e30e925883fb44c49fe903520b6011c018806b0fd247240d290e1052e425419288a905e207f48a8918b031e059c2218ba0852f44c49fe903520b6011c018806b0fda205c3f59211001603d40ad91812626465c13f8719052e21048cd93db2225466e005817b233604a238cc27f27fa40d482d8047006201ac3f5923f00160ad438c519ba06a00c49fe905b008e01ac3f5921107f248fc0058041007a43148278087038121062d7917084ff4ff481a905b008e00c403587e92392069487085c704fd1c660e182df218909be09687d284d717e4017861d008e1fac3f4923f2392229c0e188b125ae0794151838104d609bc315c801105e08fa263d18b1162444a09bc02d086e4c2a05bc03f03ad002e83a9035034a4384016905b008e019c3f491c904fe416c81a8047034a438483a802d001644c48b88067016e42543f592110b8e18a430e9151231617348c0843d261502de3f4932323921fac0d582f101e2077c05b813684ff2a2c889400ba0ea002c8c59113034a438481a802d20b6011c972882b064e5014035400ba06a00b482d804700ce0694870903500164314016905b008e1fac3f487ed2422472441f911304c62a2c13c85c70c52465c8a88609098e46049ff827e898f02fc31684430cb64d2c36d936f233509fe81a802d2615002e889905b034a43841319035040a182c016804700ce1fac3f491c926ee2a2c31491512806460400587fb206a00b40d290e10356416c02387d300e6413c01f81d9056a0b6408484c7232d09e630182c900ce206c0e1422f8082508a0d2c62b231608bc81a905b008e02fc01881a5232e180413c913104fe431403387eb242248fc0e182c920ea057c8c08437262509fe101860b24e509e681a8031017e50843f5923f10aa4d420d2c62b231608bc82d92ab040243149b190350062416c0239113017e18e4117862b23161c6403487eb242209e491f92ab0402431430283f908c221048988033209e070411387ed102e4254160907504fe00f400c80b102f6063c1e581a4a5574e5405f48418c12080c939427f8c56462c7da8fb104fe1814a09427fa06a00c482d8047017e18e4117862b23161c6403487ed102e1fac91f921107f21184315918b0c1208bc05f9273040243140e0822704fe209607580108e33182420c865a852f40d401884bf09ae50241fd427fa22618ac8c58279212a08bc82d80bf0c7205ec412818f034a0f2c14a913104062dd213cc62b231640d482d9113017e18e40238fb51f6201845299131255621bc916820104ba09fc13c90c5005e019c3f587ed242248fc41f8855232e4d8c15a82c120ea056c07a918107960a5c0de8231209e10dc1fd84bf10820dd438c82b2866b0f3419a5351a18a182c9a85363a06a011c01780670fd648fc30281c2a6a3080493952ab8c56462c81a905b2226011c176903514a64df48984841807a4d42388c0410c220b7c0ec466d95b6102457944ef8b0e12c4277462ba2264f2c8b886f70c5508be82d9113108208bc9e586db0c574f8c2a0c071206911ae2fc803288034f8c0354267876246d2117c6db206a077402380bf0d4e3ebc7d9918b0caa1c14100820322e2466c8629131035200bc1e694210fd61fa43f68327242248fc934883f1102) (ReplayFast.packedGroup 6 0x151ca3a4c8786f60a3c64341eb86b60d5c0f5944285171b5c143c28b06c60a1a98dc11923b9234e1ca88d2a12f03443648288914315949fb88a0990f084c11f42ff834e0bfc69b48478f7a0f26363940485ff2b745db81a7288e0bfc6ba8847176e0bfc1e4857b0742165c99b85bd0a6635cc64390971ad90f262bd942326de0f2c1e783c91aea165c99b85bd0a2e14cc6778c851ad235cc6b68d670d0a15b425887290f0a23ec47e88851066133408082c12636061aa51c8570f094ffe3af93fea8e333bc1968d1aa87b1a9488e51318232136a850c1e921420a1217fc2ff1ad215ae29792bc85ff2edc56e82ff0ad6359c08c8533287915ae272936f19de16441d084b122621cfc3a58d1b0ad6358404e90351ae60d641ab87ad0ada51a419188f5025646f40c880b501c915ae9b78cef257a145c6b9856b0b221dcc2bd816f0f5a1ca4a3488f511f646ec42c888526b6114426686a70202165424991a709320d641ab805f28e144c69b78cef226235caa50c7a711cd44c63d6856d226251a2a4ec60b03b550f617f8168a80b0f043d142ff834e2edc17f944726df15ec8eb42ff85fe0cfc617531b8102027412186891ac14b8e299945285ff069c5db8847288e34dc17f857b24b64b8c19585331ae60e8484bcc850f6e0a5434283d310c246fc3c2856d1acd0bfe5db81a705fe35b26bbc101248d35c604e818685ff0bfc2bd944685ff508c17f853302ba1a946b38cef1ae6346c98d8d690e524cdc6ba87670e96425a17fc32b266e170c2de87a70b0a34dc6778d1b263635a46ba83a105460bfa661c3b70f820f72599c7c30b85069e4238bb7034e2cca0fbc63d03ed2cce6178c85198635c46bb8391071a2cca6bbc34707b20d8467794050312045ca1b818505c206c40e681cf0e6617ac56e808b02d2058429c814326dd330e6618d71a2a21f0c6b642cd8e520b32661c34719861e9c1f04cc39ad652741a394a11ae2330c1cd83d89ae335c468ec3b707b1330ea4d932b276e35dc661943d1a3952866b5949d075e526c9db8d731982346ca1ec213054650f2a4fc4bb01fd52761c89404a9370ecc8fb5499882a1cf2a4bc391276d069e0d38adca92b164c297850f0a8a16f2a49c5bf0a8a143a1eec38d06860f72a48c29104261a1c043823ea91f4d8424b547b89c651c64798320a84351c447d53ff829e0c8a9adc3af0b221e4a676c5970b7d2cce599819f19d9069e5db8847034e50141c892091ad635842518c850d0e4d6c1db93ff07b14d6e6b58d730f6a162c36d8d750f8a0ebc37e932f1981234e08b81848c57183c0eb41a7976e211c0d38c85168a35cc31580871ac215e44698d75075e16443d4886511ea46ec3c986a70d524d6a315c685070e18ac6b0857911a635d41d785910f52219447a88fd237620cc3c9947d0d4e4d6e660859501a24c52315c62b19de205ca10462b8d0a15d43b8838702de0e341a1948d19820eac109829128fa18ac41a883305421f9447e817f28f604049ad548d876646d240bc387232e1ca4406890128f5069e2d386db078e05ec1c88189241215ec82781a7234e022c04a88170216045c3f68d61190a1a1c3508a151426359c6b086a519de35cc0138729008a40cc1f98068a643177c990548b8ae21e12a44c2130c55521e38d84bca90b15ec46946fd85221bf2469c7c111a520be400882f0475520e15e817ea90315ec473453f8af24cda23bc4770a7e16d2a3fc1e90509482604e9208a8fb084c148823ea8f71a242b88786a8f315c4450547788ae11ea8fec72923f951d636480d1093151ce1a28168a8e32214266545988ba5162a37c1ef25a91a4e34b86930bdd51b61d18790a76f0ec49db546b81a20a0aa34c3850e521e0a423c847176d519e19d83d8a8cb071c15482e0a8c71b1438554618af216f2a2dc09728b5517e10c80d10dae0f04144545d8d521e4aa2dc08d004d5166062807ea8af071c10354558a9e1202a29c5c30b7a165c3e3485790ae23faa28d1eb0f05513e0af925aa89b1a0ca25c3d323b21e1217fc74b05fe4ae695c8790a893027c07650b98af642e296dc7bd0b8542e685c91a7007a024496d5441854647f61c291fd0f05211e4238adca8770e5ca1d543fa3761e4a423c847288234dc1cb943ea88f50fc69b5441908e4df4a208d36a88b12dc07f544381920a0aa20d43b287f06745a2543b8af643829becd6b034234da423c38f15ba211c1db937d07b20f7c8da833d068e1e9c68d8d6b287e501404d943aa87f084467783a7054635cca1ec16f0ee2159c1c2880111ea1e0c39494050312359aa1dc18504ae094408a860f03b150e61c7937c908f211c6ba5437822e0b92a1ac1c705c550ce1c7932ea86312cc2864847908e501456e9425813603b2a02cd6b033e2d129adc72305c9211e9ad9405071e3f541ef83e106c60d0c2e1832b0a662d1468d8d7319de359c2ba8846a80b4d6ca0254238a5e496aa02c7c30f4e16441d7838f1ada2d146b9838b0aea2b749ff83d9217a0d8c66086a9280950866b394138aee5026299925aa80b1e4c48391bf0f0a19e43418257013e35829ffc347185d4ff602e8026a6b7413c04d8adc8dfb1aa437e42fd8bae4d6a12fc25f05f94f8e2bd93e2a7ef23fc43d85b4a7e31a6404f82568dfb1bf43c953e38f86239a9edc599239546061df9180908f)) (q (ReplayFast.packedGroup 6 0x144c787835d06de06c412885e90012181c70d855d0aa60d942a58f0b08fa11bc34f87070e023c9c78d87a314521e2c79183190925144e0d8835d06de09442f4813b0a260024303897f13161964a70d2670d3d262e303865b1e16145c2a9854b0e0e3c9c2dd85ad147925fe70d81b106ba0dbc128817312fe24f404392671315144e0bb81790a25537e33388aaa9bb16b46c254018c0e500427d4d638f16358aa6cc5dd0d4530262628c32827704ec7878e1b1bbe10dc785846f181239a49a2938e981310dc01480411d564d14a0b413b805204ec30a86311e0e53246ef413b8052002470d836f06ba04ec0208ddf04a23aac6048f1b1e1610cc93f94171e0e21c42e687f31d16012403554d38832110c93f8f069813181c2ae854b0e0219bc58bc47d0d3d04ee01480090c0e386c0b98e6902761c0433794cd0832110c7838f0b24ce377c021804d08de1a7c03581d103921fac6048b17242204141fb413b9cd200a400486071c363c6c0218ddf1e1610cc93f8f070886198409d82011db1534668487ad1a15533630394c78e02196a81fc629084e4aa209dc04b0b9a23c418c8e8b09ca3c8c07894cf05f602ec09d4fb382ee0d941b5817502ae057419044e789ce3eca27cc81b00cd00260048e1b1e2e13e42fe8475207d4d163fb8870a07f377c01487fb07f221c43f980711bbd1fee2198f0a83ab05d40d34009a68a37dc9a2835d06de095c27c8e2f0052534c762804100123e4421c81d529963d442478fa50dca185c9dc8f6a83ab4d141ae836f04ae13e40148e2f29a63b1402080091f2210e472a91930fd648449488f6a80135344a698ec50c1639e4a6687eb0fd248443fd91c924d200240ea8f51217e3bbc10086330cba1b6c27d8f6a83ab182c31881d508860c64330800b0402081477792a71e71075673c8f83298e4e3a004c60b0012013402580491ea23bbc74d82010b9a07547c182b5207d5336a6694cf00d63e0c74d804d0b9a3d42a69c03310424904a6894171ed553462198f6aa99f012403354cd80e210f47b554bb883201c29a2c35d06de095ca5d9344a97312046f5847129714d166e4854b0aba120c11a9344a97752ec27c80291c4a1bcca6085fd0866530e32683f8a97f10fc2478f4ca97715742a58481046a0d741b78257298252e60768a98a68b11d4647522f8d620fe241ed23f1079273e2198e249393012c264475180921d424e3c4331edd267631981f889f30d741b782570aba05dc1b2854b02f248bc4ce81b10372534ca61802709060f949a289c9046a13e47198e211c2e52ec14286e104ca38ac4e786591b9210844e349c987ca152c2ae848306de05cc1b28e2f1f4a3d44a5c82851dde09944e48087128152e63108035040237dc7c88421009a01ac37290b725814d161ae836f04ae26740bc81770362009c2ec81db29a605cc1b2817512b224fc8db819d13452676917835d06de095c0bb836502f25334a6894b9133a0a140d989b5004d2676a5c94cf02ee05e44ce94d9268a3e9476282651dde06cca5f8026a68b2674a67855d02ee154c0bc84711ede124c13283e5268a3b8aa6cd4c11c5d52e6a6c94b91c5d536611882351d89395e72b826904c63bca72bc55d0aa6152c2ac8e4504ca395aa66c35d06de095c2ae854b1e2e533470d522f86ba0dbc12b855d0a9648bc78b8e1b298653362408eab046e533c2388f0aa987386c78b817702f206c401383e508ea17f401a8f0729860fe44388ddf0fe65312a61c4211bbd48be1ae836f04ae15740bb854b02f2530ca6694d929ba06c4013848307ca537c70b8e0b1c42014491784211b91537e11a94dea9bb0d941ae836f04ae530ca6c8283299a15742a594dd046a120ca6fc475299d537670b8e0b1c26098c119899ca9b70f9424a54d382ee05e4a6954d9a99a0d741b782570aba152c24094d9046a536aa6cce250de65364709823329b75304a6754d9891e3884712817702f206c401394c10836263450f8a0d29af196422454d5a51a01aaa69c1d70362176401354cf82ee05e44d489ab004d53360bb8179299a533c01354d18aba152c24054cf86ba0dbc12b81b11d8a38bc118855d0a96120ca6389a8a99b0d741b78257298638bc77783e51ea218a401a8df72993108495454c38aba05dc2a581790366009c1f285d90906530c7178f51006a532476281d7040237dc7c894cb8872186c95454c9846226aca63c46f1ed552fe302803507ca3d446fb8421297d5316026806aa987152c2ae8483298613e29d4d3a9114d530e2a5855d090608cc4d594c188ea11b471254bf809a2e82a5ec8a7247e22e432244f98bb20f9427c823508ea26aa27cce211c2617f40eb82011b9238ac0188439009a1bb430d84f8a97738cc71785f306ba0dbc12b8e1b02ee0d940bc8e17050a09944ce82331c2606c401383e51c42016420f88bc933b05dc0bc899d1336009aa5cc2331c251a560f4833f04191a4634886950bdd52de30684d8a96b087c14454b387ce11ea0a9c3bb0b3e054c0cb54b18bbe174c39c54af8776051c0c9434d8b3e05240ca42438b3e05240cb423d84860d3411e54ad8a5644c2532ca65033e29daa55d015084244e2a54c41b08663ff2a53c433086240c2a52c1e9050d528e2e985dd26fb1a8c38442ff8ee21edca5141a7834e2edc17f937ca88f045c17354438a86) (q (ReplayFast.packedGroup 6 0x154c2ac850f0aba152c23e8dc91bd6374c6f78e0308de13ac57041278012181c32f863f024e1064493865f024e154c2ae829d0a9611f409d835d06ca1e8c1ed8c1b1bd637ec6f18e07085e11bc1e68def1a7a0c644574c1b86ca154c3d1855d093218fc4e389cf06322c5c91680d108663cbc7bd8f77079a1e2c56b49cf886e10cc7b1429d939e3722093c17902ee0f9432f81b3004e04ec004835d0aa60d942a581d5088632f409386db0e0e19641ed85bb27f6097414e8e251c3e38a471f83cd0b5a307a14ec55d0a9611f4662829d1ec63e3423783cd18350a7603887eb0fda370c908883f053a0f347bd8ed508de01049c78e80998b152c2a985bb1e5e3d0c799846f29b9049e65e81d5088615742a5847d02f205dc1f2865f0366009c01480090ab2331471480710fd648449898e372466431409384da998b32f400486070cbe18fc09d8cc500e21fac91f80330dea000a662ccbd03aa110c2ae854b08fa05e40bb83e50cbe06cc013813b06de0d742378cc51f0e1ba461b820104a23af41188c8c998b11bc014813b1b121ba403887eb2422505c9c78ec9008239f265ec55d0a9611f4004813b1b9237ac6fd86e908de36246f1835d06ca1c1c7038cad87b60f3469d4c09829e059258bc36506d60c642e68322924f1c1c32d48af8f16380a32fc13b06de0d9445789271bb62c5c32f82851bf609946ed8deb1b9215741b2854b06d611f4217846f1bde0c642e68e030652374c17d8cac8cbf2c5c20c88af0c620f94933865e962f249c6f58dc9115e18c4004860707ca15740bb854b0ab205e465e866f0e022c5c0d8802708fa010432f869f08de374422181c91bde136c6044b17801222bc65e87010cde181c2ae836f06ba152c1288b16997b249c6ed8deb115e04ec1b78365050a37ec13286e91bd637242ae854b08fa11bc5fe8cbd0cb23312493c13b115e002430383e50aba0dbc0bb835d0a9605e44938e170096538c23e803100d61fa48e484c9283638caa72c06b251a1322a71c9cf124f22bc31883e5124e10642ae836f0aa60d942a5817902ea11f432f828508d61262a16c4331dc550a602593710991197e004860706de05dc1ae81790cde1c0434f865f04a207240d88026924f04ec45780090c0e0f942ae836f02ee0d742a5817908fa249ca0dc66f0e021a7c12881b1004e07249cb4927805618c41f2817702f2249c0d880270082506c025806b0fd61fa43f69211239222042648f6f1cfa11bc17c938f1f723e1c22186b70db612a2a0dcee31de61ba4237935da85201c2493c02b124e3b8c7538f7380664814a0b49278056012c03587eb0fd248fc8e484c900663b22457c2df027638ac6f98f671dd63dcc7ca804b005611bc219806b0fd61fa490891c907f2171c45789269ee7012c01584c910560c9c219806a9ebb18cc5794e1398f22c840cf8b7c95a30d741b283d8952b2a547098a9705222b42709c28f05262a7254aca95155a0a545534e0d8c424aa26e1c7eb247e00ca579c2030cb9249e2478e50924b249c28c89248deb080432e42df85be13be21c84311bd511ae07680e088c749247c3435588c24d7216fcf7302761bd416f800902d611ac6e18e291c4a1bdc7ae8e0d07fe384c2fc802f00e21fac3f683272422220445f86470c2e1864719835509fa123c25684a901ce0fec2b1846309de2bca92cc449034d11ae2ae854b08d611f4004860f1ee64b1409d86f528361bdc92c541b9ede1b9492c446b82761bd423580030dea01c4a03c7eb24224a427b9cf730de94e8e2f286a2a4b31e7c92493a31edd11ae263846a9ee701c419388bf283538367ae83e502ee05e40d8860f004e00a40208e0d00e21fac1939211117e0be492492c11c6e38cc30c861d0cde38ec70b871525253d76710861b009a00c47acd2f925812306026942c8deb1bd46fd813b0dca37249d18dea8faf15742a984928deb002437a87031b92190409d855d0a9637ac23e86f708de357c5718449091e039a37acdc90276381c6f586f52745144e27e87d686ab38ec7688355280e01340238fbd1eba123c72e42df827600242fb817702e6144c32482d3117222fc908923f064e01c46e48dd1006a00cc1fd93131bae12fc6ff804105be04a2289c5130fd622e4038864b0dee37aa289c61d0c3605dc0bc9211247e1fc4289864b117e0c9c0388dc91bce376c6e880330366375c02083e5004d144e30c86170bee1b6c37b8deb00624d3c1fc83fb08c212fc7b9860d00ea4b147de444b8cde4a4a220cf5d00ea3d6214bc44b142904ee0048e1b02763c4c2898ddf0056110403887eb064e484445f829707ca3c1c30d9258852f17dc989829724b24b4c78f8ed90c2a185c791860d0e2a06cc4608f1a88970f942254a298812069a4c5c4c51cd1144e09d8f130a2610c4785451382763c4c28980291e1e386c6ef898b145201aa99dd21100524cea969c6190c9148ce1b7835d241e1a940e8825094531fac90892911e15262e0bb8175009a012c0248f071db23a2c27f8157063a3c2c791846f246525fe0bb81790bd64b4a289c13b1e2600241b7817706ba05e42898027036206cc2ed85e904a23b6430e8f0b1c3615742a5847d08624ee436d869e8a273c2c70d855d0a9625fa257c19f095d04ee70d855d02ee152c0bc813b0a26009c785897f88fa11bc07689228a27) (ReplayFast.packedGroup 6 0x4bd43808f1b0fae110c787850f09d61e2c6d847db8fb64de24fbca291ecd2526307824d03ad250e4a1819d034225224a1c943033e27da5b8c9631276068c4b64a2988363d3246fc607280500260048f6a907f4a1c53947d38c060b249e4466d8056464c03984fb801a1fa2202c62711bd079613182f11f624a340ef40bf8842100a01ac17702f206cc0328026801302fc0758035001238bc1b7835d04a6079214dc605025f00ec94481c0817f3c5c01a8ec5001238bc1b7817706ba05e412980b91bee00bc05f805f025e009c0d98eef091e50a47d2412f817e00d476280091c5e37dc0ba803d1cf210cc30281a700e21fac1939211117e04dc7c184431f22123c9248fa4817f00d476280091c5e0dbc1ae82531bee00bc05c817702f205d47a88427034e04bc026806b1dde1fa40d9805d24d2009c01e84491cf218142a08f3914a6080c74d81a50ffe4bf405f41e58aba05cc2a5847b002104be01a8ec51bee00bc81f40b982e6152c0bc8017296602c201ac0091c5e05dc0bc81b1007e00d4777866d0172009c1f28f51267237da05cc12f008a19b401a81751e2e079474d80b91bee13ec0d38205089107960978f510cda00d4777805b2462395205cc0091c5e00fc09780450cda00d40ba812b1bee13ec0d384490c1602e40ec412f808a19b401a8eef001238bc01f855d02e6152c0bc805f00c637dc72a8e9b08f600c405882271e2e098c977806b1f221fa43f6860b0c62472441f81df05360bc436d8f39040a197201acdf7086615742a99265006902e6018822f05b239e47d586b105f100d60048e2f007e06c42ae81770aa605e401383e5092a00247178179007e15740bb81b1004e0f942a98175034e112401a84928013020405c8e550cda002451440858c621972004c1e51bee02e472a80811c7e3e44004802b009601ac3f4926923921fac0ee81ab0aba152c040848102e605d402f805b1ea23a6c27d8629220210141028135025e2dc458280850fa538fe6fb802b0096501c0354e3b8a6a1132514ceef00ba020a0f2c1e51d8919b62198df683cb37dc015866d1e2d02e66fb80b50aba02042a980b924be020a05cc43300e6011c77780b91d3600ac8c987e9001a098c78b40b99dde00ac0238a2923261fac3f492111c7647240f282ed017138ee2e393009453109c21f843d1ea23e442e68f8281731fa4934817702ea42fc7a880631452055a006c1ab26ee47240ef80b9025a003271bc43f0c3a50aa719c263155138a621394be9753067c5d44dc98be6191a6e1c4ef1eb12dce0b981751633307c58c819d16e534f63d98ad299d73c2c7b784c91dc533162ba838b0f0932f603293fa983746ac5364ba19e1616cc793462b8aba154c24c44fb9dde3a6c7a88f391ed618a4213928e824f377c1ae836f024e095c6e48df7046a15742a594b8824f377c27d81271bf61ba46f541278cde306c27d86db0c0e020c5d08dcd06de0d740939397040a094434e412780b6374c02e8ddb00be379c6f182f1024e4cb227dcc1b01062e846e6805f1bce01746ed862900b6374c6e48ddf008a003c1b2836b197a08c43158dd7040a378c18f82f109f6376c6ef836f06ca37ec142826526b232c41e687071c0d32f60418ba11b9a01746ed8ddf008a32b46fd84fb9836197c20c84fa995b09949b584c889f737ac0418ba11b9a017c6f38dc9008a13ea60dc0831742373402f8de700ba376c3148dc91bbe37cc6f586f7084a4ee25d0c0831836379c0318dd31bbe01946ed826306ca02d41b782831741306e05a88d48c57089c3154ba1816a05d4071818f14e918ae118862b1bad00ce01d8605006648141fc481da85e20725a1c3e50925001e237800695ef1c1c32e4ae19ca2098c7754a099d4e098c721492794f2126246ac55d07fe4a72457c36f06ca05e40ba80e1091e0a1216fc3ff0fad04ee1618be8824f106432f4083801204ec16f81270106181c2ae854b08fa1f5c3fac66f01131c0434d403584020692003c41b006a12a427d887f000e1fd4044469f868a081a32fc6070e024982220c06b0fd648449b383f883a301ac3f587e9242247241fc83f7254e180425f844082071ba425440838aba05dc0b9854b02f238ac6f98f671e9a00ac213804d08de07441188ec1036211f42248b43141228340418027008239dc46a92110fa6040c1fb41d19c5637cc7b38f4d08de0134213802b0aba05dc0b9854b02f2197c76081b108fa11245a18c81141a009c02081d11cee33ac0828069250e0fda32fc04d084e00ac9b38ba0824f04ec16f81271ece197c7ca86e91be638ac7b3846f08664d7232fc13b05be049c6f98f671c5605e40bb83e50cbe06cc0138029001215740b9854b08fa11bc3368ec1008239dc34f81a501ce05f4534469f8cde183c1ae836503fe072434f8f350e0632b47d0466d88663dca093c65f00120dbc1ae8607024e19bc380939704020944a70429d84064e5a093c0090c0e05e40bb83e50cbe06cc01380290c7e04ec2ae836f0aa60d942a5855908fa049c1018eb927f6500c3ff82890f4a143c47893c3053a19b47b78f631d263ddc2758af70f1619743838f7a8cdb154c2ac850f0cda38a42378ae48cdb10641b285530f4a19b471d8fbd1d4211bc37480490952509c034466d88322b942378e331c221ba4275866d15ee1c1c3c58e3e853b))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc600780830012003405282de8ccf18cc101874f0ffe199a289d28910811006200800f0106002400680a50fad12be314921c8803003c0418029001a00243188401095e110ca6681d52852271a257c04b007e00f40148009139e12bc730806b05361fac3f4822724224724a0e84c908c229e473e44af939e012c01f8029001229cc3f587e92422472426484af026e0fe475e8f8708c20a6c1138a78895f00fc00486051d920296303866f0e021a6c052869c880300340078083007e100425785130052209414e893d00e21fac908923f0fe221e475747f1801e020c01e803f0fe20d741b582e10ab2152c26d80290012210426282f9271e3b342308a290e0e4312514c35d0aa60d942a583db0b763b541e685ad1a7d255e383920e927b3af479988b18c0a1502420c60527dd0a762ac854b001e020c01e84db00120dbc0b9836504060a749b08cbd05124f0c5478a63020a0ce45434825801a003c0418401007a144c73a800f010600fc01e8e610c0a39c4014800d001201c43f587ed242248fc440941d038211841138a791cfa1ba49c347f19ce2000c79793df1ec5144e22181d4895f1004006800f010600fc01e802902ea3994753860500e21fac908930b1dce110c0d34401a85a00340078083007e00f401480090c0e10cc4e78e710006173400a86051d263cbca67881b27dd00561019402801b0034277800d08663d9a006c015095e3bac2898f4d001a18a4200400d802a12bc775804b001a00c4004827500d63b043f5860f0f1609340ed9211041a0b5c16c8e7705f23e62289c015095e3bac025800d1e2600c4004817302f2144c007805f04ea39440358ec10fd61fa41269211239202c454584612661144e1f28015001a05dc0bc85131d8219b60d8803f004d144e00684af002a3bac789804b006201ac3f491c909923e543f5921102e60a6ca0e822708c24d5400844af802a003451483e5006a00f401f8e771d8218142a084af1e6a012474b815d00e23dfc3f59211026d12be00a800d14520f9401a803f1d82181401e8e77006201ac3f59211247e0fec17c81c3097e05ac7cc42758c0a00c40b9817904d701ac14d87eb044e48449fc80b0802b00c41358015145209d4771804b1e16123c72694d5116109d6135801504ea3c2a231c04b117909d67b786170dca3b8c0258dc284d728a41f28035001a00fc3cf801502e601c43f59211247e2bcc135848f0006229c113882484d73dbc9248f0a802b28a40068031095e00f401f801504d61bdc13a848f0bee1e7c92492c11d9239f430c85411f7a3cec9a2924905f21fc47dc851308c5131e3cf864684eb1bdc01f803d07ca00240b9934524ba11840758011044e01c43f58327247e22fc45392492582398430c82f91d923b44766866f0e2a1834949426b895e17dc006803f1d5600c401e8e6900e21fac908923f26760be40e18f1f02d70ad4352401580e20034257803f007a00540188a2901020c9c45f84c704d6012c0b5426b864e22fc3f5921107ca002476c866d1cca1bdc337863705f24b0477b86190c1a3bec38a85ee82d717e43f5923f0386229c1c08327117e1fa48e4816b108238dc96b8dc50dc6084c1358274898f3aac75385f70dee187432344af806228a41f28035098e11842578957127a01aa4abc17702f20114025802703623a9a257c031098e118451483e5006a06e41048957095e01aa4abc461127b1fac908925c895f05dc0b9817902ea011402580271db224f44ab86f724ba21ac44084ae898f28a4018800d02e605e4058822715ee131c4534af7801205e40b980b1049a0f9401a8eab1d4e1bdc025861d1eb12bce2308ae0945305d492c498b844e02c235ac6b51e0d100601492a8801b020c006898b00ba10045148af31c2e3b7c93f8ef295e7020c4c5805d080200345148af300621874041804500d61fa48e492d715ee09949548f0695ef18749548f5495e7020c0228f131c563bac7ca802b29c91006041898b00ba003457984011e9a38ac775802b24951006006898b15e6100430d86b48803003404180451e0e3d1c37b840095e738a47b3842d1e8d10067a68e211e8e00ac21f840095c317dc1fc4a378cde1e5438186d8945328a421684271ecd28a67a6843f1e8d262e9d3800d8106019402f800d0412039c54849498c4613240f182711c8d19b677592491de50036041806500be018c02289490cda0034728843f1c9900364c5843f1d263894771802b00e6098c006498b9c563a5c7758ae1005601cc006c00d0fd2533a336c05f00c60194022898b1c563a5c7288eeb15c219b24c5c04500ca018c02f84fb0aba154c4c5849889f739347498e251dc601c4015807304c613ea4c5c01d001219bc307801f0c6e17bc02f806300ca011437b898b1c8a3904705861d005601ac3f48327239222fc98286471cba17d438a8e5a9317019403887eb0fd248448e492e52522385a4a4c08300be391c7898e1b1e1610fca0391928f1700fc4a4474f8c0e2bda333c3650aa64e5c3d18f271e36294c74581a90c6606cc303836b0ab23c8c4c58a290c3e1e2c78385151e3e1c8427687130c061d3c51b86670bdd262e79383650aa61e845148f2314a63a2c303854b0ab20f940329403006a020c787850f007a3c2c4c584eb0b5a16ec26c8d9294533c8c5298e8b0c66181c2a9855915e6) (ReplayFast.packedGroup 6 0x37ec45e826500aa07842048dd305da055a00ec02b001a07546f985cd0c620024303801d1bbe0d941b5827500be123c18c8dfb27ae034416f8015064642c216fce030c3e374c0b9836506d605d46ed832900aa099417d9359171606745964275801a00240ea8df30aba154c32f849883ab13bc0ea401d83aa0034004802b003a13bc6f9401d824e181c3188275003a196a13ac607024e003c32f803d007e0c647018dd71ba217346e9855d06ba154c1b58499115e00546f18b1705c20bd41608ab480eb378c093835d06d600f401f8dd105c2375c1079418805700ac03a8175034e09be218841f1e8d00ae015807502ea27dc0d3426b80b212ba0f2c03b0d69060e17c82c927b901d6224802b801215742a9802b0e02124a015c00d03ca379c6ef84190012181c03a8ddb005619bc31681830cba08146eb803b270a206443381d106aa50720c1c62d001219bc00681270c0e1974103824d0d3901d600681e51bd6379c09384190012181c2ae855305023d74135818309261c54337929304de04f4294807484df378c6ef835d06ca0f6c70386f9079a27ea0c1cde31bae00ec30283730aba05dc1ae855306d615641718dff10aa208492083fb05f212fc0c18dd084d700243038f5d001a380c312800d0012049c1408dd70076181431981b31bd610643038de304d609bc13a88710fba074442082271ba2135c4ab427580761814a0e83fb08c212fc33e426f9bc6377c1ae836507b6381c37c83cd1aa909ae6f18e031bae06a41ae836b0ab20b8c6ff87210e260b0c42a89e11032537c2f741e58012197c3eb41d1807618140e0402b9bce37ac6fd8ddb08364f1200ec17302f202a434c80aa801b0024006802b0832197c00e87d681cf09bc24c407380be22ba00ec02b07ca100401a801d06de05dc1b2817900e6017c247942d138e009c142826513a101ce0158419001200343188607298e18aa015c07304d60024006802b01ce0a04758840102ea181413a80491d22294c79581a70a82111c0ad8e6e81cf09ac039802b08020024006817302f23b7c02580e70f16093410280b100623cac23081d081cf01cc1358edf009600ac20082751d6101ce015801d080200340bb817907ca00d416f802700e60fdc1f2803502f205dc01381b101ce00c403587e92392132424781e487ef06c40b985530a9605d402580491dc63a1c2e68ee70b7a16bc4c8894712d6081c0ce834713e901ce1f28401006a01cc02580471c8901ce1f28401006a00740bc817705be009c0d8897f0056003400480730e0206c41f28401006a0074018806b0fd61fa490891c901ce0fdc230941d07f2282445443f788020f9401a800d001206c4073803100d61fa48e48631003a181c0b981790162089c32d829b081228240f181df0c4e0bb43b48ed081cf05cc0bc8ea701ce144c14d42df8056003400483e5080200d400e817302f2011402f826f1cae01cc12680b108c200c403587eb0fd248448e488cd07ee0fe467582df097e171c4ab81e31dfe3bcc2e486f90d650b7e01883f90b8e18040f18ef684df18c43038701081a196a039c1e500e633ac01894d483cb05cc0bc8ec9005e0a6c03582270fd602c4908941e80e705cc0bc86e900e6089c058846101ce13249f9882881cf3a9c01786b1283901ce656829b1d4d00ae004800d0aba154c04192670056017c0399295124d00ae00e826b0106499c0228009001a181c710802b00d61fa48e493a700ba3b7c26487f51ea901ce200801d04d6020c16f9267008a007c006836f06ca00d4031805f0506039c018806b0fd61fc40398e171c22382c0f28e1e80e70dac1b2831f02ea11047438e4508de01cc4908a7b04de2b02220c667088213ec72047f1801208149cb862a8ccf392c27dc46f1c6511061b2836b06560bc418f846f15810b7e022801f1e8e00d4031805f09f509ae018826b05bd0a06100878a84d7002400686070cde1c0434d8461009a1102036c01f25410076333806d1e0e09ac0068031003a18bc3fd401d8fe20034018806d1e0e09ac2ae85530ffe0a04249801d003e0024303866f0e0217bc38a869b0d3a3c7c2308227049a180475586b587f248140e042818ffe00c4200806d1e0e09ac026855d0aa625fc03587e9239249a44758ed9092a05e40bb84010366009c03680091e0e09ac00682811e36188435a428186ba05cc1b2854b02ea4e5c1408203146e239c1ed8ba1128625b23ffc06d1e0e09ac01887fba6823c8a3f8c00d0fe200c4785800900da3c1c135804d0c0e15741b7835d0a96020c70d847d003e007403594d308de1fac3f48f1b24224724337862d14f20fe42f7940104a2180410282011e3e3c0c76c8715254e3c8a3f8c06d088d199e0368f0703aa09ae2138f0a80db1fec135805f1c8e0f9420080351db20034004806d1e1e110c32f8f1b00625042036c26b07ca100401a805f1db2012c0068631001200c403687eb0fd248448e4931312923c7c78d8701081a1ada135c3e5080200d476c804b02ee05cc0bc8083004e00c40d88eab0c0a1fec135451388c2262a200c4010ff6003c041803d080239a401f8eab0052003400487f11e0e1ffc3338f0327be144c78780490b9a3a2a3ffc4010fe23c1c0078083007e3aac302803d1cd200a400681751db2012c03587eb034e484422181371e1d029600780a50105)) (q (ReplayFast.packedGroup 6 0x48405081849cd323d4732d1bb0ccd398606d81929c970e4c7254e5d8e660b8a72dc6510bdd395e31787a49cab1024728c59b0925393639982e89acb166c6b24e4b83a618241714e47920e199a722c62f0ec9390e25e855e9c43168c0cb8e2123850b7e42482de9c8316344a3498b8d2e262a71fc6c50e1911c62b884710f0938de941850c83ef07dc85881f500c21442543ca871b6d38ce94c872c916b16941e188b481eb0aa407a82e09c5f0dfc3c14e2b8ebe1e92714c6c50f49389606d91c29c4304fc06d4d659aca1432139c21304e5387e20484469c3707341704e17839a0b9a6f3c6c51bcd38462d093149c17046c1704e078b421b141b54e0382ba065a6ffc409092d37ee0a684110a2137363638dcc9bef168c36480df262937ce0f8890291db0d84476419b8292066a6f7c54328a922660a288989bd71a14109823a861700fc05640db81b60c2a6f3c5a10f45222e29584b325cd197e98a845701b6197a06cc0dd1115034e06c80d29bc706e41704ddfa596003c9634ddb80c207e26ebc5a52395374e39982e49ba3044409080269b9b05cc2d084570b021c6c2494dc9899648ea6e2c39f07422e3245ac8b500ba4e0a110c36906b60dbc1104dc386d20d6c17140d381a6009a6cbc10d004d1c8615587208fb71f6c17c4a3b85c60b9402081d6947328e451d85ee99171a146454d9388b619da6b3c45706d528de3ae8a369acb15542494289850a21bc1444ceb8c761da238dc775249e157c31d871b0a061da25b9d1a716e6062a110d1f304420dd25d0c03f27c921be02e886e96e700f40564b438316469c01e92c6965b071c1044b1785560dd257bc5d70ba61da2579c3e716852ad638d85ee951f16843ce4a8b80fa0892167c2cf06e92a1e3db8db294f316941e187a494c715b434287848da71b4c2f74a378eae17ba514c535226128264198c8693ef155423d49cf8d06522a168c2d104b11aee35d86c10bdd271e1ca91a69323166c24c498b8726074c361c21904a51af635e86c30bdd1bf61d686fc84f300dc13c47d188361f423ebc6b50fad25fe30e8dc8885710aca624333884a0cca4b6c61b27e925ae21893b89293107c98e4947875a5172277c58709dd09d630b8274927b17d496940e78c06039a137c26f13ed02fe02680be924f0ef49ff4921896652b2479c02d299d23b61ca943691d70e4ca1a417180a22a2a079c17101e519f62c8867c8ccf0ea433348d58b2a4c52461c5791d6922f601d941c915f01647d748a98ada51a244fc437269d0be601c82f890f30e5c87041258afe0492412c3b524991ffe8f592628ff705cc44f47f5872206220cdc5a303350d3e307834e8fe3019447947d78b4a02bc25791cb0c6a1da235ac3b5048516fe2cc85330b7d19f61d787908cdb07a496a46678b1a477a0cdc3bf01be066a32fc4930abe18ae31d8503082d17ce1cb90b88b93026c46945ad8f9a487a2aec09d2635154e1b1835704a515061ca81888a27168c27dc0cf238513be28c91e289d30ee483a44af8b4a0f0c3d044418d8a02ba211d1c3034d10361b48359038e094a200c285051201dc9fe436b86d612621fbc58103150dae965805f09250d561e19318869f00fc12681da8607183422543018062532a16fc303069e0c0214ec02f0bf2230a140c04b25ad09d62f9905e83cb15f422b92c883c705dc0bc866c824f13f43b340e78592070a052c06309fe3eca03ac8ed03c500d62618d66803b067469c400d801215741b781770aa60d940bc800d003a377c6f781e51b9a37ac03a82751bce0f9421780351bb60a0c13180a5024e27140738026824f003413a8de700ea00240f280351bbe37346ed8263014a0f94206836506de0a0c0bb8179004e03ac48b40a58aba154c0528498806b00740068def1bd601d4093800904ea379c21783e5006a0a0401e8dd71ba24f7c14e8de284eb079446a4075801a37ac0f28dcd003a37bc6ef8df30dee10ec03a8de700a6186c97b840280eb00740068def1bd637cc21d8ddf03ca37341f28075006a4bbc6ed40759bde37ac6f9843b1bbe1bdc093854b0ab2003c01e844f1ba2136c9778075098a376c6b2923b0c32185c7018dfb0d920c3c96141e5801a079402f8de7003a37bc02d8dd309d201746ed86290aa6156428680451bbe00242a58deb08464f149ea85071bf621dc701882d0c6a3ebc12e8a370b76381c2d68da483cb00740068def024e00242a9854b02ea37ac2de85af085e069c223844f07ca18c413a81e5006a0804101803d1bae378c9ef8dd084eb00241ae836516e61d3c1ef41e587ca05d46f7842f034e16bc0bb817302f2196413a8027128e25ac0ce81e484eb37bc6ef81270a96156401e80a51ba2136c6fd84c50dd2365a0f2c1b113ea07561a38206830718140f2402b8c0a00ec0c1401d80560f94006800902e6049c6ef801d0832110c6f58df30dee17dc0ea8035005200f401f8dd11bae060c6ff860d04ea0b7c45c92490c8e37ec30c866f25261c5470142dfa42248fc92e81d108c2089c0084275801a007420c802b088637cc2fb83e503aa00d40148127007a374401f8dd7030637fc6ef8deb0dee09d46fd8617249248ec45c84bf247e05ac0e14275a6aa00aa0eac4431be617dc6ef8deb0dee10646ed861d25de4b046e688b72392123c02f8ddb0c3a10646ef817702ea) (q (ReplayFast.packedGroup 6 0x13fc29c47fb8b4e4f022f2c5df0ba61cca088c1b1036e179206bc0d716de04440b98775131504461ca87fb01ae04448ea85471c0e234a088ce6f072a1b142d0809b0196031457981850222374495681b104a1262e1e08f2b23b6262c0e392f3068a511a34fcbd10a322f2a083c1c70d3d035e5b787fb0f7e1b142d080d706c20f0408389c687ef02741fb45e58bda176c72e410795e60314065839502f60ad408b88d323aa02542a28547092642c45b98f0f19d6009c07f815d028617942d7810716da3b2460e4107a0c23fbc866804b020e10dc0d345e58bca30845b6c1a116d933ae0d885ed0bb639322f2c39523aa151c08b817b056a179483190cf1fe2012c0838ceb034d041e01684191caa01a40ab87eb01de041a675d0fb08663fc25b9c34502d208342e68160938f4f1c06b83c10ff6377a185c2fb1749035e5b7839502e61b142d0877523e61e9418580d68bcb045c0b1430b872a034406580c515e617946e889c7030a15142a3809519d6124c01384e326990aae0d08a8081bb105c24940d78d8a16843d283950eea05cc8f98b6f1ace373406e80d7061617ac155430b8b421b145b783950eea05cc8f987a51ace373406e80d706160e545b9854715e6124c6e8863b09c61da427e816286170e545b9854719d62bcc155c2ab0e2a3744174830b0309359e3fd8d669bbf377c4694d67872a1b146b388d28bcb0e540b985e515162c5a93acd430a3e34da939c58b114149964b2895928f225da675ce5519d6124a931c5670aca158c6be52618b0e2f42764c5191a852dbe1ca8125077a1b142d087a5054e0e5408b83391d912db65b7828f16d93b2617287151ba73b246e9525f8b0e2282925c7bf15a51fee6eb8c2901aa0e543ba83c30ff616840cb81990d8a29e40b991f3243a492c73781491c4217ac2f08768a4970f0c0cb8a79072a1dd40b991f316e6052446991a915ee02b41128017162e17bc31d85c4a46715fc43c5231819e0d32911c58f026a06421ddc3bb0a2548760678c28a41f0cf41f0423d8d0e021c11e520ba4e618b49675205928e47ec4e744fb8b460ed427d51f7a3f61e126dac2a31b69478e1c8939ca3bf184439a49218afe24821a0c33b06820aca39dc6110e7546ae0ed860f08f503e607c8374a327028418bc115030903e618b80f88f4716743d1518b8042006c0704ab5a3ca2ad42af5131891e1112870c59d280903e607c90b8a18b0d140e68206a1731c74159507f8256064283ac3830ade462a586c16d02de2c32051c581022a028a336c1410cd9218e4318666a0bf0dfc19688a9207f47649374fbd87c20d1c6264809826a217211cc16d101208e40bf4781876a4f32115c38104560b0c15b87808147028c0c34fb986fe1e126afc46d1abd3a1e06d8e87004d3ece25d80ff06da157a712c63b24e934be1d383af1a5d36d610983810f9d360e1c8939a857f482c3e782bf0475326646c866f1ecd322e6458d87193a1a1c6da4c8b99321a0c6454c999b0632623fdc5a302e647cc2c087fb08ae479c7124e5b8caa396a7d7c6c514f13eae307869a9f4b15f42704fa1874a466a7ccc75f261d3d566a78f551a553e56157832085970a8c1654f918a8641fa7c6c1e90772240a7c3c2430ecd0ac63bb82b106e93e0e010801301553dfe3e294329ef70ec4a334f77881211327b9c385139d3dbe46d88a89ed71c9c4564f678ba61b627b1c3b523ed3d7615683229eb30e3c1ef4f55865a3402715c3bd1c553d4631885ee85730d64191423985820ae49d9823890130e04404466d855a19b233ac4b7096a0aca13dc27b0ce920264028809100220cc1a9c353056e08e27a6c147268521761d4874b2576199a3c0c85d12021e027a3c03f1e87182c0ec4f3b8c1219742ef87349e73182c12a42cd820a0b3279ac63310dd3cce2ba810523f93cae10c8e790dae240a793c6090e691cbe01f803d05c11cae6958db90e96369224ec6d70939172e39785cb0e553c8e0ab81608da71b343694f1f8cb2083a78dc5f9038508fe1bd823e906320c41204f178046005c0544e0b839a382a205c64f08161122789c3951e1f045c05b88d29b071a246c14f0b8b4a037c783c457244538de2cd8e369e07523c1434eff8bca17743b44efb8d0a1e1a77bc60d0d393bce31e87689ddf06d40d982849dd74b7c3c04ee78b3a1e92771c2e11d92075a76fd2df04811b56307869c8d9f1b3c36a85ee9db3181c32e871b8bba1a7224ec71b09392c5e3bb8b169dab00f401f82e6950f2a1c6a74d678b42359c1b5854708ba2dca33ac07d0ce93b467688db68cbf29e42d287750cbd3b466dc87ad1a9d3b3638a86650e65386e25d855e82430e540908e1a9c4b168c8f28e248e2f0b9476487170e6502de76480b705c13b26170861105c9359e2d086c51acd1e1e1c4823f25be1e1a762c7a708813b0630788d89c2f046c70b4e93876e3a4a75ec21304713ae623688bc9d6b0ed48e14eb18afa11ea757c63b0ec93aae2d191ca9d4f18f43b24ea1876a46d25edc3ab075a2f6a74dca8b06e93a5e2ab854909b53a4e3df8de69d2316948f24e578c5a395a745c4bb0a193a1e0a293089d03052ca374a378b421e8c3d086cb146d153e2a7809100fd364e3498d930bdd39f63e283e09cf31b5c468863d051139de20f90029ceb123c2884e71832e016c8e14e6f8726) (ReplayFast.packedGroup 6 0x4f56343868515cd4b762fb841f25b91cb61c881848c7318b431c8208880f130c300872c80af015c2768406a79b106c23685fd080600041fc53c9858a1f6a03ac61d00e94f0e2bc88e6a783065c0d353bb8b320ed40cb48e388ae238a41dc6e919590a6602c8265099220ec14c535d813a11fa9a0c02f00d54c2e025806aa53718a494d528f8076130c161928f10a94a6694c81c2a5cf2b6c24f8ae295b3129456c52bb800645ec161912e97ef1a1c5fb528fa532172a3ffc379052a1a143ff528987c20edc3e25223871e4eda8f9c29507a5427619683d2a1031b442d08492a04322a43949420933b01744ce4f4d875e0642787c33d1e9928a62bf8a28885700bc2154bb586fa2ed2771c3a7244519b619f866c9c2f0d1470b45bf8aee16fa073c03701cd0dbe1b7800d0cf20d7412b4eb58b224202200ceef08010bfe1bf82fe9477018ca3d4a2b875232aa158c1770561258e06780ea89a70eb44ae449189fe4e1a205c431204102de06b85a709a63ad420580b71456123c24880c50196033c06b85a712c647340b487c9071a4edc08891f32682365a4b1c0ed1d6902de205870501ae169c51580b7068a083441c82670f911cbe2d389628e2f0d5c19140b781ae169c05b84d386861f2205bca2b081612442458eb5018a032c06787030b4e02dc26985c91609134e1c9932d0b9246d49e8836106ca0d9c04f84d30b0647946cb871689a70d9c1b28361023e134a05bc40b1456122c75a80c501961c0c06b85a70f920e348da80ed06c21cbc78780b7251e3ac40868111004e17ac2ec8a3a98ff0f9ca6d4bb5870e31fa5cfcb9f0cce2ed2515c0eb1d69283e5158a110a32283a5eac019001e02c2515c51d0a3e28aa5c9c1b321392b2e5a2851d16b5262e08692888817102c95d49639286258c0d1893a9063068c5d9440b9d6a0e341a184fb01da099c07580770196102c8e6816923e604449ae8d9688170e3475a80ed06860f641b0872f01d6032c05a839b06c601dc040826709f6523406b87a70b4e102c904845727e220c40888bd5245a2b2c2cd853115e6124c6cb898a959714e45658707041a112497383e51b2d2b2e22b87090886171423d4831823e14ac758816105c20b9433c812b03721c8c5658ee316262e245d38bd317ca2e4c1c38667042620c2771d26b11fa20cc588838b17222e1c109824095972db40c88811237e49ac964440b871a3ad4076834307b20d8439780eb0196099ca4685a71596045c2a085c91dc6102c9854acb871a3ad4076834307b20d8439780eb019601dc13384fb291a02c45658bd5245a515c95053b992a24cee0cf8972a5932da40cf8be0a5432ddc0cf8b1c97ab04442ef85e11b2e374a565ceb501d60e341a183d906c2145c05a839b09f6035c3d3811f0a5614d40b082e502561c8c5658b6d8b12162c2c38bd49597069c56592a10b6a127c9648b6d11ea46f40c88bc0a5932d3c0cf8bc296db42d45b652a1914622948de91bf03222c4485a8be09d6b035c2d387c925923ad4364870525420d0c8eb82671fc642c499d52ef8b12162c54244d389a60b9275aceb525423e4497753b3a8f22a5a9d1c7f1092d4e768678660a73715442ad8498a71f1c1424b53898b3614329c3c063082d4e0e00c800f0151214e31f85ee8cef214c2854223844619da6c9c5ef043a364a9bcc86107a54c768a2931d20414dde1b091c2a6d70d841ab82e2a663045c0b44eb58b4e4a842d18eb526614cb60d8932ca5434dac95087052576099c41c933aa6d70d0c95d4ed59daa4aba9b3c5510ab6124a9aec59b15e531fe1c58c7ea69f1714a59534d9246127c48f534187d217ac2f087650a154cee1068a90a663035c3e45145887210848a2532d836a094a98ec41f20094c6630786a2a51312ec9444139817604e298ac1a315a54c2e1a191d7022e262c2e25301846608c48234a3b8e6628ea97ec65124594bde304860b05c50c161d48304a5731d2c6a44305a5720c12979c1a314d94bbe8eb92c6a5434a8496452e79dc605841548156a5434a842e291d6a5af067c54052cf85e63052950d2a125934aec8da83b5258f2a040cf8a6ca577035c2d387c8a557175c9d152a988da17f4a6152a180be035c2d38395022e06143e491b5076a0ecc965529d8b0211ea05ec0bd0a15433e0d890cea52b127c5724917922e0a3c48a52919dfe2bdc351528f8e5e02c2946c099004d4a2615493e6a507174ca6c527f833e06845a04acb8ace15a42b28b4e89a7134c9554a679596068c533524b8b4229e41e184e3032d2dce1a28b73040e06c46cb51f382d2059c0868156a3b7159c2b4856316ad47561ab87a496db2d1424f8b4c81af2db406b87bf243a3b226cbc03d1b2d433e0d9820688171964106840b24592ea672e8bb2967b53040044b0996122ea459e4b098342068c5844b059e5606840d18b04a0c70e4c9dd4ec99d923cae5d9819f16813b260d08e5d83462c423abc2a905d10b561de87571f290b3e16a82ce9c9b1dd415393889c0f046c08680da9bbf185c3234dd1881a0d144754dcd9d9235226b3c4170bbe12f2675c10d0236036260ec2a91839140e281848c983b043407f4b6f829214c42864b6d81ae29b40d1924a94cb182c9b6412594ca068c0d08a6081af0e5409280d6938f127c45040d78d8a168406b84990a8e475a4c5c16902c2)))) (q (q (ReplayFast.packedGroup 6 0x173c03787790ab60dcc2a885490362112c37b86191e123c9478c83e50c1e3892225c06f00ae08043bb8f151e9e3e4c37483e50c1e112c7cb442d885a1bcc3758f148b9f1e7c325442d8b8e00c423694c2860301bc02b82010ef2156c3bb8549036237d46f08de907ca18fc2f785f10c1e18440e581cf1bf23804376864b117223149088ded08f611b41fa83010d161ca467943019b1a1ca43408c6684d7136401a406f84d637b402b820104d637d42fb83010c36378437b896d12d622e445b8dcb242249a49e6806f0c1e37e2037c61b0ef201bc9e680011bf22b84126842c8603015c100826b1bea0ffc3ef426b80ae0804180826b0b9d040e23081028b9f015c1008301009a00c4033804d0fd249a42e78f9f0c4a100a2e7c04d267a049a216c4610d450b5e28081278eee1dd431e876280af049c2e78ddd00ae3b6c16b83011dc10b5e21c82d71dd227a477c84291dfa24f445c921105f2057c73344298eee1dd474742d787ca10e43bc855b06e615442a481b105ae3bf4712860f0c223bc477c86ed2756227a188c8b90c950b5e21c85f700621ddc30c92d305a622e4733921105ae34a498984bf0e763be2175c34f01d9049e2e7861d085a015c6f08645116e47249728dcf05d60bb493488b913d238042fa81271be210a46f48311087637b2188ce0105da2144702871307ca37c490881ab0ef21ddc2a4855703620c442f784d90c1e130c6fc88ad1b4219fc1fa431185da21447028de106e20d9c31b82851bfa0c44132840f198121463bb87751d5d10a63ba805908524ca494d88511c09049e2e7842d00ae378432288b72392049c702930502ba37523efd27b1bd90c466f0837106ce1dd41428dfd04ca33743a58cd085d7078488082651e8237a2093c12705da0c441758dd4824f1ddc3ba81270fbe37a49ec8dfc8c8b10b402b8de10b9e18747a586450bea27a47004f4b8dee37b2747c63b18ff13f43b1442d885a20ac1938c7f0b9d34a62fb8439266931fe21c8c7e89930934351442d8096173c694843f085a3c3497284c91ee23d24744c48f1c9d34a62e793d5117e0c9c63fc031261527a63bb89e89433191c85b930a93d30b648ef48298c6e3d3a2e7c9e900ae08146fa8eed00963c547b48a190b9e3e5c24793391e9d173e3ba862304ca1324374935910520f1c4409375095a173c2d387b30f923e8a50cc057040a3c547768f690ef20dc42ad87770aa20d9c2a481b10506394c9cd849518fe098c31b85ef0c1e3e4ca3b846d198d27a602b820513c732bc6fa46f9a78a3e5a329c6e1195909ae2138f6880af0834744805706be15441b3836d0aae06c43058f5104d61944317865306421be44f4850b14220f6c4f1877706be0db4295815b1ba527a650887751a3635cc6ba8d6d1ad21ea43a58fc693c751c469b46f98362182c7a8836d06ce0c841af86f9143228441ed89e305ef279c7b0426b8362182c7a882f71d12015c3bc877706ce0db42f7826b1dc200c46948f4b1d1e0c844f48f5e9d1f1ddc3ba93029a531ddc3ba8d291dc2012c7af94d5266509ae2108fb504d60db41b3832113d23a3c3ba8a5b14ae29243d48a111e0109ae7928efd142a196413593c51f7d3ed63bb87751a531d8c0a7876485ef34a47448057036237d430582f71bba37841b8836706da18bc31683211c0a0a149f38dfc85ef3d446f48ddd0ef21ddc3ba85ef1f6a381417b8f4b260714043b142f78c5201643bb87750ec60bdc3b24fb59bba0d9c1b6873f05e60c844f64f518ef21ddc1f28f509e83123c6fe4f3d87ca389277ac7770e653b7698193329d4718c41064e89841a37947448f2d08423b740d8860b1e0a3a8c3168ef49d473c1476e87790eee17bc7518ef5a78a3cf2751c26b1d1f196450a426b8ef21dd436c825d04d53a263bc877703620f946948f370c163d42694c641041932be2198f6890eb10c46f64507a4d201ba02bc36d06ce0c7c1b885510aae083472285070c2a19443168631050a145402b8f411dfa3c947518fbf05e24f7a02bcfb506ce0db418f8caf00ae0dc41b382851e123b849f38f5680af0dc41b382850eea015c7448ef505ea13b46598d290d52349202bd2a705e620ac43a80571d3e32cc1328e8c995f0dc41b3828506da0c7c7828edd1d1e3cb479e82fb09da32ba4f1c2f313c5279e2108e0893c71dd46898d330f5a34d2283c1b106da0d9c18f820d0c1639143bc87770bde08341f2836d06ce0c7c28389e70df2278c50cce0508423d7a4f1c9ed05e60bec74746f99bba1084770450787ca0db41b3831f06be106432c850714220f6c37c8f011db63a2477e83cd05ea278a37cc6f913d30bcc4f646f99e4a3a8c7bc8fc705e21be44f44a1186be0d9c3ba83d90f8d141e76e8e8f1e5a141c7a049e78aa2155c1f2851506da0d9c18f877513ce284450c874b1e823bf41788ea29e974fcc6f884211e954fce20e84371bd139163bb87751c89135e26b8732995f099465753f195a6067453653ef886a10c47b253e785e64f7e1328cb2a7bb10c420f8f48a7af184439950bfa17e3c2297fcf1d0dc63c32942c3e50ef21ddc0d892850bde185497f52858c1e18440fd861d1de23be4376928483f707ec1898faca7ab17dc38c483d9e9e10846fa41c18466070203ac05104c601d214fc83d053d0f761ee812895c74f5457e868915c5) (q (ReplayFast.packedGroup 6 0x2394263868d035a00140d7875308ce11cc3be885b07f501d60038f4900de3da433d8f750cf208d411385f7060215242ab81ab0c3a01d47b886690dba09d445c88c5115a1a3438987251ef210a438484d91b3901d60378f690bee0c0478686ed00ea3a22358c6ed1e1919ee0038f4900de3da41f287790ab61ddc1b985510a9206c430885f51c4a17bc30a86371ee21b744f48f791dca17dc7988edd1bd908d62e7867b1c4e1a3c11a8f6c8d1f1de498c423588ea323c11a8f0c8d031a0c3428c8e8cf7001c7a4806f1ed2015c01f81d70c223dd42e9878b1eda17dc2e783010cf6315c3bb87750d0231fc7bc4681927a1c4c30c88b70d022fbc4be867f11551a063408689131222aa33dcf750a92155c7b284d9098630cc5f8868918890f6e3bb877518fd02263bc808886671de47d543138ab64b320fec70526cd001e2e78057000e1c44189860b000e17f40fe80390b9e0c0402b81b106663bd425f83fb10e21fcca628dec866704043bc87770a92155c2708f75185e132c61c8c45131e1a0c2f7864f18810c4e00381fd007204042e7830100ae15242ab83130c221384199861b07b63dd42658c4518661a0c91d43dba72647fc41643339ed23e6c23684cb18650c4e00385fd03fa00e42e7830100ae1de43bb877503620c4c1998f6908da30ec4c68989187a0fe461b867b0bde219c36f861523923e5c45592930c6a3bb47cf874322010cce18980070b9e015c199846d0dd630da199c61b000e07f418087771e1a1bb41ed4313800e17f40fe803906021ddc36d83130c36191c91d88b9097e132c908939306650c4e00385cf07fe0c0402b8f6908da1124612400783fa173c18080570ef21ddc0d880071eda183c34d86db06263da430d83dba47612fc26583338e663dd2189c7790eee25b46174007800e1a3c0fe8101000e3a5c1ff830100ae0c4c3208445184e13142658f8a862707f408080071d2e173c1ff830100ae0ccc3fb84cb088e309a003c1fd0b9e0c0402b80070d620c4c19987f70c02132c613898f0d820f6c7c946c180ae1de43bb81b10f16183c71685ef0c9e1a6a199c05708de30cc2658fad13c64e5c7cd431383fa001c358830106664b7418987f68d631ddc9eb400783fa04042e783010a92155c27086b10aa2156c1ff8493036215443bb855b0ef2015c18083ff0c221b044f48495034a015c1b3877506da001c6248c590e7e1d2c1908c148d8314a42938987184a30ac2f784a3185a1b0424940078c220c0402b87790fa21e2c34d86a30db6089c37c80071c791be63bb87750636049c3b18f151dda18d437c47d18eea3e4c18d800a8d6312fc01c85f707f6484445c92dc83fb173c02b86b103fa11bc61c41fd8d62015c44181fd0b9e1c443e8482d8c361bac96047d180ae1f4425f8301105a1e2c716861b247a2522416c8751f251fde02b8fad0f1638e23e8c0570082047c7a143db8602015c3e8878b07b637e2388c46d18711ac602b88830e2207f425f83011eea18046f683db809a00c4358933483fb220c2e7830103fa37b402680310fee389c1ed8f6925f24b721edc057045e0f6c4168f6c87b7182c02b877907b61a6a3fbc0570e223dd430085cf06021de41b8877706ce06c43c58f6d1e1a1fdc305822f185e260c4cc85ef0c6618b477282851ee2099460149838ef21ddc3bd8f7d142225b63278a728fef0ffc7b484490c361bb461389831862309432387250cfe46c21edcf311e1a0d7c1b387071efa0f6c3fb41fd8b9e25b4236846f03fa015c30583010ef21ddc0d887d10f1637e40188e0d1f4e18b4539c9970bdd1f4630583010ef2372c71880310d361c047068e3483fb11bc2368057060229cc61383f103fa38b46e5804d0fa24b720fec0570f163e4c0fe8df894e70ffc2244949929238b24f1c3ff26cd220e739888312db173c02b8c389107015c236846f1cf61e2c70748758c3648f44a4485389b200d601a8f9a905b11d461c47f7879a30823efc04d14e518f63bb87750c7a0c3c3b2468f8c22015c3bb87110d1d1e7e28981a68e7709945fd468f9d2e1cca180c3010d17108420d8dec86030c046f484331e9119166f48f571e123d4c2e8c04b0ca5173e02b855b0a9211f43c5847a898f19a436e868e860307ec18044a9887237b2216c1ab0e260bec2e8882d03cd0c064f1806f8362182c7a8405780ae080403789e303f710e443a406f83f601bc7a481fb1e1a06c402b85f50c1e07ec18082011ed23db437685ce862747fc17c41fb860201bc02b8201036207ec30885f51e9e3c2416bc6f70b9d07fe9a283f883f70c0402b81ff040206c4216831303f617d42f882d709521bac26344a99d3200c42368049245d0b5e032863f0992191416b84a91e6e3cfc73686eb1b9112a634586f30e7611b4254473b8fee220a345cf251e4239ac38993c88c8b18fc03281690993155c0ad844f09c6105c97481a683f70c4c33c842d060201bc02b82011e9e07ec784444b80624e4a189c44b085a0c04189860f1e3207ee3cf81fa8627112c216830100de015c3bc81b10bea3c247ad86f7062600c44b588b91c46484492e846109923d4a2fac7790eee0f94429444b80de015c10087790eee06c47a78f9307ca18fc2fa442d860201bc02b82010ef21ddc0d88615085a112c7a78f9307ca17d630785ee8897015c1008301085a) (ReplayFast.packedGroup 6 0x179c36c83e507ce190c2ca849501a224ca321c5e10bce1b643218a3f01be4d4c2f085d9122625fc1c8949b0cb9190e32185e10bce1b6406f83e524b1190e3588a3f15e6190c3e28b0587ca450c20f916a95e7129424f8a1e907b4f7441e4ae1800a0dc41af8252814f0f9c2c080a708f9037e1f283e70b46037c24a4ad98b124d6c492867a92ff25fc48e47118fa21c424f9c5e70bb23c5c34e847e925b27cc4964913921e067c4894a7387220f62528c9ff0f762922522c3e5089127ce251892293b315942c581a10b6a22844f988a5134646fc2e488a913b1290e4f881a112c928e64bb81a1140528664b7819f129527a62d083e5003e0f9c01192770925278e49684a5123d26ae97384a315b1263e1f2898f083e52aa4c9c3e5201e10e48a6498f87ca173c89c498987ce1c0494e49838f7238ba4bfc1a1122525f606b8de6910712bc8e5888291cb05d4472496d8ace1594513494982e616048f2494387d23e92225c3e507ce168422548eb8ad215944a248e58eea3a42462c3e70b02027423e48bb8bb217ac39a4337866e4ed2441c5e10bd61da43b288758786090a435c5811ae121a61b08dd290b70d0c1f0482d86fe51423fbc38523d622a23c6c59f16dd103620688ea85d30ba40af82e28cf749442da42978f1a0a5c33d85c28fa30f94223478f8f6e27fa3c6c2970bc217641f284470cb51df63e085c28edf05cc2bd840e8ea700248f24727a35e1a7238cc719143e1a244d847198d061a144d5429789920a5a388c4c914290bc61c7939481670bc405945ff876649e20e0c5ff03811be611981d08dbb150c8d346c1a6d646da35cc38f26551a3621b91448993132434646b18bce17842ec85eb0d6228e452187a914891ac635887af0f562932358ca510f6a297a347c435200d1a361f2868d200a106c809468d88660f9421091368cff0efc8e1467b8e0a1932327c579296519362ca8af28c9716542af4643883218462f085d90cb5132621b83e50991173e21c8e76899310bc20e9002898f0f94a6b44738b7216dc8f2446787ca0f9c2d180cf0929118e52d83e507ce288c25185a11492112e3628492881f1dd42cb91e4880f132c1fe43fb8c0600ec94c840687b701249a0412f809a04ba199c5f90c8d0c3e1c8932e86030e2434285670f090b5e9ed8f86806711bc0194275a41a16d211ac5770b7907865828b1883a7250c5b841af8cde3d9c34d41ad80760fea037c0cf034d013e3539366800f099466440058362001c0d685f50be2013c03781d3000a0c040d78f15006211b41fc86f30c9906be02781d3000a0c04225921111721bac32541ad800a013c18081d3000e01bc0d686eb0896484445c897f250a3b6a0d6ceed006217f42368075835a0fe202bc61d0dee2862027c04f000e074c0378f93000a0c0416b8f18809f013c003806f07ca074c00285cf0602015c3bb81b10f16183c199868f0d2617d431b846f1c5a38d470e8e190bee118a027c00700de0f940e985cf06021ddc0d88031009e3e4c30783330d1e1a4c2fa8f150c2a18dc7768f9704ca01d2027c1d30062001c0378005035e113c2e783010bee497490888b9009e0ccc0f086db1bbd013e2fb8301009e1c64778404f800e0c040d885f50c223eb449e804e835f173c18080571849001e00285cf000e0c0402b81af089208d47a9878b1c4611bc6124235835e001422485cf0602015c2368c24835f074c0038031000a173c18081b10c1608d47a985fd08da0fe443588c7035e089c17c82751ead0be636f92ea835f001c00282351ea611b40e98031060217f41fc88672392182c02b87790eee06c482d93e5002e17bc3178633035e3d7c7708f5b26660b6479641d3800a173c00381b103a6182c03782351ea611b49b382758ef21ddc3168a230bdd08d6003806f0c1600142e7830100ae1de43bb877503621e2c19980891c461c1c7ab846f1ec2288c2f7862f0c9e358c7af41d3800e37a400285cf00ae074c6fa8df90f160ccc0f08dcb0db6185c4b541e187ca00142e780570ef21ddc0d8878b0c1e0ccc2f786db0c2a18dc4b58e3483a700142e780570e2106be30a862d0c5e18cc7ab8f5f1dc219a438981ab115506b6943930a80eb012ca07404f8852002a002c0070602015c3bc83710ab61ddc1b9855106ce15243ba81b10b9e3d241f2806f1ed208d40028f6d0c1e1a6c34985f51c4a3c3430a86371dca0a147bc8f7104ca49246028bfb116e103c8e48bff0e960782002c235044e001c7a4806f1ed217dc1f2830100ae1de42ad83730aa215240d886790cf63dd40028f710cd21b7430b8275117222dc462868d0e12264c45587130e4e3de460781d31c4900160038f4900de3da4358823503621ddc3bc80071e920f9431b85ef03a601bc7b4804f0cf6089c18080570c9622e445b8f0d000a18747728cbd04ba22ea002cf7524220be47398f690bee15242ab807507b63d9426c9313098600141fa8c45181619fc7b540759e623da47ba85f71ef21c4c03a93611dca06ac43482f31156480433f8c1680eb0d9c1b6832106460194264404f800e3d240378f690cf63dd411a82270bee371c18080570ede01d477293610d720bb41878e951ef218640d68f71034a3c3472786ed009e190c45f8327260e37b20d6c6190e2617dc33486dd04ea4b8445c88b70f1e1e344629211115a))) (q (ReplayFast.packedGroup 6 0xf944c787050c36450a137c38d066d02e61c793911eb1016648e87b31271000605c826f08c2029c36d83e507ce01644c4929d0e0600020e9c3dd20210166053826f00b21c144c780a700b21c1413789510a0e11fca5985ab07ca074c224898683a7074c48986431e2e1c461c78f6283a7067c0d180a708961c442c481d280b309bc1f2914300b2186e210901e80b309bc88380a70a0e1c3c8b994b30a9615242308059000608cc0c1405987ca450c00f80171d6e436c02c8629080621dc3f98071203d141e23080a70db60f9438187010003450c8b58b050bee186c960939f116e0004283472f8bee00ec9cf45ab84de118405386db07ca12fc2d587030e02450c8b58b050bee186c97d83f48b570f9c758426f87ce09bc23d8eb1253a11fc05c8951126616ac0e9c0a70896150c0d1819f0e2202042d386a703a6119c397896712ba0eb43c98907100e41d44af8753816e216a0e9c75303a619fe066867e8ea70ecca46875312ee259c4af8f6f20e91d4e06691c28e23281c27d897a84df09bc05cc0b9081f029c2258a5a84df103c13780a70d3219e422586a70e2223142c08939126a1d4c48391bf0ace1e141c2838923ae267a3a9c589014e1a9c9ad8793075a1b244ae471192aa254c49f893b0ace0e2420fd1f726b5103e233826f014e1c0c34c86790896103c6c1841f0907120c52f87b9140d120e3d987ab1405107e05386790d3209bc20787031b06120c49a8567083e1e12241c3e7014e19e434c826f081e160423e80810e06360c22588f511fa46ec41984831376281c6438df713a9120e05386a70b121e4c1d183ad0d92270a20fc37f0712268a207c0a708961a9c4aa8953127e16243d5856707121b243c2894111ea0eb4a1f426f814e1c0c33c844b0d4e4cec06f826f198a16ac47a91bb081e24e4321879307c20ea419e8918881f119c99d426f88ce24d206fc44b14b602e63d58a56814f02e406f87750e22029c2cb826f02ea11cc441426f84de103c2bb877508e6107c32785970ede17ac29b81a709060edc66187a116320e3c3a9894b149a26c450f8a2d102e27723a9c4a11445120e24184a1128a25940ce89f08907252c4fd819d12dd09be2f085d907ca14dc32d826f034d107e2f385d90cf21a6c2bc800d081d029e06f8a3f01721dd4053879b0f321f3420f8949125a2bcc90e8c03034d107e20f80df147e029c3e687990f3602e438884830ea627cc27d93b88ea728fc3ba8753125a2bcc90e8535034d120e51f85e10bb20e3c241892d15e6487452281a689074fa4499441f81be029c3e685e70bb21a7434d841f08c713ec499441fa89227a2053ca3f0bce1764231841f0d3a029c34d446381be28fc05c85e10bb20f94231848309f628648a884a50cba4962241cb7103a5118e51f8b711225107e05c80df0f120f9c94e84628173037c3ba87110a2e0f9c3c780b9116223944ac841f147e074c528897f02e625a48f285851372027424149b99472159c2da88a5237e290c93288a10342268a4b4ca3912fe29442c0857f148627644b9441f8bc217641f285970a6e196c0d385c10af21c6489d841f22c9256606f8b7111cb22c405c878f01be1c443cc88e50b721f32472c77523ca0024a59871891631e3c2f385d90d390f7620f903081731e3c2f385d90d3a2dbc05c8a3f11ca13ec458878f149228644ac9172817322c405c8b6f01be0edc3c785e70bb2009400b802307ba1a744738579016225a2472c8b101722dbc3c780df1e2e2cf451f89e9076e005c01283dd0bce176434e88e50af225a638c904720de05f44a848b196de037c3e08a3f1162286427d8968916322c44b4c78f01be1dd45b780b90f321f044f987538bce176434e85830e321d4a458c78f16de02e427d85e70bb2037c34e87c1147e0edc2f083e5004a005c4b48419089219748db834703b604a40018959224e41bc458901692b325640cf893f0d0a254a4acc9590d0a25da4b4c5e10bb2196c5fd40b996de037c3c787750e22179c2ec83e7181602e43d387c10d3a24cc27d896923ca002423d871892d328fc28b857d12d224fc49d894524e6254a4b4c57d147e25a40cf897692d328fc28b819f0a5625644b2925f12d11c6638c8a4d13721a1c51340b996de037c38880b9167a14cc51f4b3d8bd61f5c48940b98f1e179c2ec869d0e22178427d80b90aee28fc52485350cb62c140d340b98f1e302c06f877523ca0f9c75880b9167a288a605c5a101bd30160af84e0980717842ec83e5089219745f8c34714e52dbe06f80230bce1e3c3ba8173076e0e445b783750dae08925b7c0df07220edc5f84a4996de29245264bf1804a17ac9db91b505651e3e06f8bf1076e1e3c38885a1284a27a47018a7297ff4e1437cc8190df129263da8a4897e3037c3c7876f0f9a28fc5288bf1014e179c2ec89e901361a6c825917308ea288a5f8c0df0f1e1dbc3e68b718b4a220a3c7c93308ce1e3a1a0c34106e91e3e06f878f0bc217645b8865b17e12fee4c78a1497e3263c0d34b7183a60edc1c785e10bb229161ec83470cba29125b7c7b514ad1e3e4998a4901be1c4423394390eea17842ec83e50a6e1e3c32d81a704de11cc582478f8f1e295a58cc52f1faa4c92321c1a31239037e32185e10bce1b6449980df07ca0f9c0688fe3092a11f42ca809d0d634ee451f46438bc2) (q (ReplayFast.packedGroup 6 0x1de41b8877706be0db41388fa30c6617bc304860725ee3f144f38fb71e52094c161823318c909c60028ed7053a38220f9c2ed1e8a001476b8e09005e0d9c3ba836d1e020c8418f84e31ec24404413882b247e0c9c42a842b1f8a3e3c235850103860c6c2fc8fa280db3d140028ed71c1200bc1b3877506da09c4176848300da3c0418f815500c63d848808827105648fc193885508563f147c7831b08d63c6c7d1406d84e2001476b8e09005e1de43bb81ed00ca07cc7b0806d098e532c7d144c79e8a001476b835f06da182497b8fc513ce0b0c603448386ce0db41908061064509c67a285510aae09c403280611ec23a942418fc70a2a0bd427689e71a31120e3bb87751d4d09c62418fc704e212564288f6084e33c047a2855b0aa20ffc314827110564fb4752805b092909c6780862909063f1c7a280051dae382401787770eea0c9c920842b1f1e131c7e288551032472445793ed1d4a016c2808e5f0eda09c431a8fc0898f1dd47668e45097e34a47d144839e8a001476b8e09005e3c040229371254d0f76002877706be0db41ee4479800a3b5c3bb82b505863c9c7e243dd8c120f74793446b800a3b5c15a82c305823f1484a8e8288cf174c3b1446386ce0db439f83211825112e2178f7c888b03dc8f38357234d0fa6259852709b10f9e362865e87cb000412b825300ee48d21efc3b71dcd03860708e13164e06745c142e98002023c94641e38002025492a40838002078c041401d96122ef400e8b4881c303840cf81a11641038658381a316f900060708a3f05d200040d0897285d3119c4994299819a52ba000c00113fd0a5e252867b128d07662bd94a08047165c3ce40178a9215442e0400181c228fc0ec819f12a224cc00080230bce176400b41d988c625ca0ebc38b02fd005e04d92090d36008c2ec801727a209541a3834303b1029e2c48946803f0ecc48140019266008c1c780010bc24edc00f83b30432526c144401f889617842f58023071e4edc3b2801f07d248b40eb83b50d6a3d8c1ec91b5014e22ec14b8543053211e460284d88533008c36d8227078e00041f29155233a439414c911a852f380c26487d1130d075e011800107ca11142e28878815b026c128402581a20a1a011c5e10bb20f94012801f002e17ac01180ad052e10644999209088e14c429a83df0896131c399876303ae0ba422283e717263c3c053846b08f3295c4f08729146111ae00083e521ca446c8ce93c522a90ba61c684d705d1111607086b087bf0f9405680010bce17641ef43e7819a03aa1efc69d269d0ae690888bc852f285405682970c22263c0708a3f00020f944f184a52412208c50c4297815a00041f2934f015a0f9c33c80e1147e285400684c9089602b422285e10bb217ac23c91e50b360f7c05b87070a721d8c39a82971286029c0af815b07620ae49db43e780020f949de43df800217842ec870d22a21982056c0e1147e02b41ef934d07ce00041f284930b36005c0118a15099214e407687f501610f7e1ef846b07ca44ec056901708422852235c5e70bb21a8a1efc46b0cf202b40708a3f0002134c38587a707be132428b848289a702b4308446b88d61c62241c00107ca0f9c52b8a23136a22842c2849281bf08dc11890fe815b0f9400085c5015a0e441f384930b4239543e885e70bc217642f58483098e1d8c35193b7014e037c0054483a6ae03840af8e7c815b02b400b802308e702c407640ad87ca00041f384930b46171400b8023015a038451f9207122511ae00085e70bb24df2222c00107ca4d9a207c0051d7e130c76743df941a269c3448a16866f001400182331e190a5e4c9841b131d0386000864c81731c9c34d40a793da296c3a58a348003029c0008a3f052e14dc50a40a781c202e40008a3f02e60a5c05383e50e0a20f423940e1800228fca4080b9800228fc05c8579014e193c38188e68173029c0008a3f01c21f0c2f0801f07be50cc7ac83b1245a0cdc05c870f049a08244cb40b987be03840008a3f014e1f0c1f082970bc2176438080b9040a14dc3304337803e008c0538001147e1f0ca198f59076a11ac19b43df802e008c05880ed1265038607089fe866f0f941f3928a81c324cc2338951033a25ca06fc98d13321a244c0405980b20f3c1e5910680b344bc1e890ea8003029c353844b0002103c283833701be16241f283e91246016448e856507461e4c4bf81a31216243c43d85b50a2e132448f8a290f1a249206fc0a70d92029c06f83370a0e103c2c480010d4e038447589130b46472c2698793121621ec2da851709921f4448f40e18d4e0004283840f0b120e443fa896d01c20ed435a8eab0c36029c1f28517141e111438283de81c300044b687f50d4e141c20783370b120f9400f83e70046120c070890b092a21ec2cd85b515b21a7a30dc5b5114646ec3c984d3875a0ea44df4483a6b6134c3c94337932e119c053844b098e0cdc3d3915109050cde2838337034d16ae19e90bc8a0f24cc23389730a0e127c0d385ab0a6a1f422d5c5b3081e1a9c9ad8907237e067c0d08507093e069c49980a707ca112438280ed14ae51e44a8809b135a51e445489a310b6267a283c5b3081e000435385eb12ca290c9ad819f120e25148df83910312289c50d88a913b60d0c8da811710d1135e1b091b487bb135c1704337814e) (ReplayFast.packedGroup 6 0x22e445f931724220c9c31f85f5266a01ac306840f00921244742416b88620d9c3cf8ada80570054027806f08621bdc6b686f7118210c43818895000206cc2ad855106ce3d5c2fa84990c1a01dc7dd802b1cfe00f413f93c080df10c437b80050ab615441048c2d151a1c0c037849880db15242ad847b009e001403685fd02d6184c0d481ad0dda0a740018337007652f214ec1ad08da10c46b041ad800200141b8835f04a61de43bb8ec31ed208cc23686f3190232344d4841b0e1220a42f741a9800215242ad847b000a0dc41af82530ef21ddc30a85ef03523b0c7b4823308da26a20d4c1b30c3218740d68ee508da282a0b5c04f00da15242ad847b000a0dc41af8253035205ac30c861d035a07f42368c8104663b4c31e8ea883fb3de431e8ee4835b10c49ee93ef08523de20d4c00506e20d7c129804f1d860b4c7b4416b83f61bb42fe800502d6000c23680050c8e4e7c45c80392422398c1fa82db0ed505ae37685fd007608cc9d4406d800a3db47638f930dee00ec302843100da06a496088b9242248fc0d681c3097e05aa0d4c6190c3a002c31e8ef080db00047c980050ef21ddc3098fad00da185430e85ef03663bc2036c0051d8e181496088b900af02246b9404f80020054002877906e21ddc1af855106ce013c0d986330406294c31e85ef0cc61d3c97a85f10e0a094c02b899d00da4f0400085490ab611ec3bb8779036617bc2f8863d03fa3db47ba8f790e263dc40028003035219a430f88ab0df107f62198df9000a156c2a8846d1bb208cca3a8a9880db00147868ead1e3a3c647908f25035219a430f87131136490475c84331bc1015e00a804f0406198c382939a809f00543bc837106ce1dd402b806d009d07ce1b38551084501b6318848f0e0a0a0c36c404f8c62156c2a48557009e01b43a792f509b211ec0f98f111e1a3c64790846d085e130c6ae41f386e20d9c142800506be094c0f981fd053a3d942198df0853b10dc2178dec83fb2fb40fe82330e763bc20fec5570a9213640028ea9081e099465f41f3800a0dc41af82531bfa3e247b881f3087a2fb2036c04f000a0dc41af855106ce15243ba806d050a094c17b81fd1bfa3e247b88fa703e610f437989a5053a320a0fec005080a0c4c75f8ee91be207f47c24405800a000c7728f6d0466099437084048627001437483131bba37646fc826504661016630899b05390c4e002843d06263bc476382650c460f76025940d26810c4e374855b0a920c4c7a8865508f6357a189c005134a271411982651d510bde7888f0d1e3a378478c843d0dbe284c14e8d6c809f00141b8836708521734027828505ee3b6c7568f251d1a0f746f042f786da0d9c2e683290aa20bdc1898ee51bba10cc9e04313880a0c4c7df83fb1c0910162e68e9f1baa0fee017942886270c4c6fe83dd805e1012189c2fb27bd0bde1b683670652001476580031d523b4c74282650dd20bec4de8cb1053b19547a8404f88520db41b385cd065218c4002837106be1d3c97a86610512094c2f8829d009e3b2c7548ec71da63a1476782650c4619a402a842c809f15242ad847b06da0d9c194804f1dca3bc4169c23308da323a027c2d3009e015417d800b1f7e08cc329404f9d3e013c74e42d397f22fac13281f2853b15242ad847b06da0d9c1948edb1e1a3c647928e8d08da0bec69041fd8466174202bc01503fa015c3bc855b0aa21dd4249862d0db21a2c138c199034d09ae0fe866283e7001476582331f4d01b638385bd0f89015e77087791e9237a4784804b00ae181c383934b0d3a3d5c113883a80af3d2478480051d661de41b8835f0eea094c7a986f304661914382862d0db22a740688312809f09941198be6802b013c00a82f6809f015c7d1806d009e4d1c780404f800200547b080571f461de43bb804f1f8218b479482d3000a3b5c3038bff1f6d013e00a804e811300ec908923f035a1ca40e14057802a09c47b040159c120a740028ed70c0a00ec1358f8f1e52015c7d185cd1d4a0124035829b0fd608cc9088fb707f211841358f8f00da18c43bc86070cb6005404486a30db63c047e082271959015e7048f7d1e520a740028ed70c0a00ec1358f8f03e63f1c30c80570dee4b0478088bf0fe20c9c27f806b00923a9214ece0908663df2135c1f31f8e15441b3836d0aae145c1358ea50a1e13ac3f88f0106520bec2258d1884d7112c00081f31f8e0a747d186310ef21ddc13582d3942617ba135c5170a92155c304826b1f890a76036861905a6056474141f38aa20d9c27193c10852112c7c7406d9c1201b40f98fa307ba1254002829d1dad0f767e381f31f4601b470480051dae0a747b083dd041e4d821eecf45000a3c0410592ce83e73d140028ed703e63e3c1ee8fc708563f14161871307f510ae00083dd1f8e38240f98f8f000a3b5c01787790eee182421585ef1ea218cc7b084e71e0110ae1ee8fc71c123d140f98f8f00da06cc78082f3086e27921eec06d1c8907ce03681f31c8a3f1a0f9cf4508f201b4002835f06da0f741718cef19c20bcc17a8f011d4a18cc24882f680db38240368fa303e610ac7b084390fe215441b3814f278101b60f981b308563d842fa863f00da3d140028ed71c1200bc1b3836d0c123f1442a88212482227c7c7831909220c8a215c00103e606cc7a280051dae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ec075891688831ef422046358b2e211a088c2e1023e0442311c52d0b85187e11a8577238918762b389828c371b1c1424283836606d41df82828c3316243c9461394aa1edc52346118cb6082226cc4d91479039e07390668c1b246c48a8295125517e62fc899b13820a544e645f98bea268414989ae8beb0a3c14889f88be71c048544261a376200413087928bdf1ea44a345eb842649c22f3c80b232d17862f685e30eca2884344800b14b227ac3a58a328bb317644db89af0d0626a22ecc5d914961a1c51245d98d121a1450e4585a19e26522add11d0466432a283ca5506a30d444ef41d583aa2652141c0cd05050d463948a2e83ab06cc0d881d4847f23f448088330fce08fc1a883d289db13b42838a5c8aaf28044fc87a914091546095885c8a4f17a42ed91af072e1a6c99645078f62292a280c3a1074625e2276c7ad0f6e293a275c4eb084210cc83544eb9f9e106c7e844e78f5a295226dc9fd09b31ee452a44d78392081a269c6c70f49018e02d80631fc513265718a99153a1a0c55044c78032003c05544a98b36102439e444b8032003c22544958ee215b43fc44838b320cca23dc3bf249911e6067930888d70efc066819288c70a3c937444b8b320a6c06381948877182490a4429872215ec81a8429234d10ae3ad8755025d10a69dd84011049109620493888847165c3e083b70f41103e2bd8cec880b18bc38e812e80eb00c4219807483ff17f421981fe880301dc01e800087eb10dc03843dba3860d5c0c543378cde18dc09743338af21702189c14102960ba2188c5a108b61b2c24c427f8ed239343b14001800209fa185c0011b250c0e0008b7285ef000470342d3800233aa15cc0011b2d0a760008e868537000444c428180021b3a135c0010da5088600086ba83fb000473041fb800238820fac001146d036600080d881b7000406d40d38002034a0f9c001044106be0008400835b00042f941a980021a4a0c1c0010d7905ae00092288277000434841138002044a09cc00128b504de00092ac825f00042f740278002009a081c20514c9022602480f102720f6a037c77b099635f2015c83f026d005600a81fb005501b6258806b8ada408202bd3ad064607d2015c0150c8200ac0029310809f47ec33e403589b61a92019c033006a319c3418c68806b1a243428cf0806733d463686871a0d0056027802b002a00143bc83710eee0d7c0358f2714221c1c129806f00ae00d4019806d00063cc41618f7480db10cc6174033800a0dc41af8253180e2fa4219803280af015c6f0806d1e1901be00090cf1cb501b62198c06806b00146f28dd9006a04ec700406b800200143bc877706be0db497b806b1ea217bc319806d040e198a036c65104d501ae2f1939c80af00147828ead05863c82027c02b000a3b0c79b835f06da37d4107804f05c63e6c1618caf180d013e002820f1bea3cdc78a80571ed210cc546806b1dda013c2318f9e80d726142ad85510bea32f430694751f261bcc6164057800a083c79b8f1506be0d9c41e83d907963062027c77706ce1dd41b684e30c760c7c3b2402b800a00ac037804f0bf23ab2027c0890056015c027806b00da01bc76d8103117e0c9c025800526823ab2081c61d25fe191a044c02b1bc101be027802b1e2901b6027802b1e2a00ac037406b8aa20d9c1b68f151db63c34036806b0876123c31b8f111c9210a424891c31e4a0ca4746818f061501b678a8edb000a3ab42fc861d0c9222dc93481f3091e42fa02bc02b009e015c2a883671e2a3c34044806d084502262a88367091e20e4035830d2781015e015804f00ae4bfc78a4057809e00ac9b38f1d1e2a185c7868089036617d40028ead066622e42fc803b273e11b478c860d00ae3c82044cf1500df3c34036c43f1bc101ae78a8f0d084a3c2201ac0051bb208cc6fc4033866e3db2015c001009e00143bb806d00563b0c7b486050066089c6fa8433053604bc02280470092012c7a78e531d323bb4247830d036618fc9168f970d2603443748ada8067013c0158f69006610cc6fa4033809e00ac0028ec30c0a00ec7b4806d002a1de43bb85490aae00cc7c080350d46118445e88710fba070c15a873510a500d60278f810a92155c30694b7006900ce3ba81a700661b6c3748f9703323262019c3670aa24f040d380051d8600ec3ba806f1f2e00cc0358461057221fa037c703193219fc56d406b820600ce94184911bea38347a7402b80da005400287790056000c30280331ee2185c372806b0952492439788b908c21a8c30680571ee901ae00280030076089c453923f117212a49244033800a000c3bc87750e0637b421c806b044e1a8464c8ef708c209747ba88bd10ce48448e488b9050200ca035c4390e060014001803b0ef21dd40c188a708c2206491f81af0d36472445c825d0c1a0a047ba8033927a07f2015c01500da10c42fb86f7000a1de41b8855b06be1524015847d04a21a8c350860d0e0600cc30b924912d622e470a80571c7100ce0028ecb006638d2015c001002a013c03684310bee1bdc002877700de00ac6ec806b1bfa1c0c1818d6f1c020224188406b800a37642fb87790c2e492439788b908c248fc0e882270d46183402b8e0080570054027806d00de06cc21885f70dee00142ad85510a92155c018802b02d61c0c76592491c1a) (ReplayFast.packedGroup 6 0x1eac6ad444b84320d64156825323e200fc0134445887210848a741138afe044c270443f80be23c206fd30101bd10ae08581e2885334046cc87291b6d10061bd91f287f70ee419d90a086bf168c22b858101b60fec1b3835f032e00048d343fb82e611142af43e5854647f2146c36105190dbe04f8dee83bf1654401405184c601440ef4071887e01c20e1ce33038501d603a836e87bb01d421543d380ea1a4a1bec07508010d4603a844a862701d4189433780ea0cda185c07508510bde03a83e483c701d40f142e980ea0ba2000c07500010b4e03a8f50857b01d418542b980ea2ad214ec07505ed0a6e03a82d2850701d415c428180ea3cf2135c075053908a603a829a844301d414041ff80ea09aa0fec075044107ee03a81fc83eb01d40fd41d580ea07d206cc07501b1036e03a80da81a701d406941a980ea06a20c1c075030505ae03a816a827701d409d411380ea044a09cc075027106b603a81ac825f01d4097402780ea009a0dacacd14d2067453d41b3830a061c1ab81b18a86065a0c0c597022315ec2de40e78af64cda01bc0370da501d603a893101ce075414181b506a1039e0c085a700ea07540ff85db0bda2654321818102221cd42d381d509b206cc0d890af21a63fec88e802f0096019c28387eb023248fc07341ff8f921a443e641b593fa0a3c4e8418180ea26543218a3d0af606041ab91a7219e057c8e741818b3206cc0d892b11c06081a03ac075132a190c2f185db036617b40d881810452044439a81ff0afe062408c888b06ae433c19f82090ed21c140da87a483ff26543218075030208a43de81d50c9226543218075030208a408885070bb617b439a87bd0c3607540d981b104121c14383935d057a42ac8888ff9220600bc23681fe857b06cc0d88351057a437c861903307f6464215ec76f051e1cca114c1d50f9a15ec3089452830306040c483570bb617b40888735111604642bf85e3036606c4103833f0ed21e840dac54d09c106062ed85ed02221cd40ea85e90362141c0c085270d3a184c8cc90cb0f1a44720c0c1110a0e176c2f6873503aa06cc0d8948109b208a41044075932a433c2ed89950c860f4c0c085ed02221cd40ea837d0bd206cc0da81b1067e01d432480ad041208a428389b31116157435185e10e762802114c1b30362439c865911d20720d4401794290ab6467c380919880eb265432181810bb617b4088873503aa0df42f481b3036208a428390e721960d44113855b23321a8c230917b00ea40e20c0c995219e265432181d507a6176c2f683450f921cd42bd82290302513c8d342298af614cc08c93e109b9060649881d5068a141c1cb83570bda176c39a832b0f4e06cc0d880ed0a02082404e870503023bbc4e889df145e26cc52a828f0fed06064b08a0502de1dcc1ca89d7140226841bb85e90bb606c435189ef0ede51e488890c311ea08c41148801209a0af40c0907287a707543e38995036606c410485e30bb6196c20c85db0bd2190c293869d03aa13b41e991150bb20f742fac09d01d90f769e1864887a7176c2f486430a4e1a740ea84ed0bc606cc2f681b106a217d42fc860d07a60d5c1dc83f70eca176400590c721c640dc31383dc8f1b08cc1a846918bc617b42d2887523961da47d746438c861a42326c533046914063c683a30a02193414189368f1b246c50283af075a258414189c08edf280434489ee8edb0e541fb476ba94e45ac21c901e8e7729040d089748e67256c0d089ca814f46ec053437d86fa27f2397c6c51c211c9e2b393f71151136e15187ce82230e5408844d989b613644fa46c383961b0a38cc04109bd19de9b086768cdf1c34337870e8dbb1b740cb4703855a527a37cc4210fbd1b660e0823310391b4e07887d2896b12d447146cf867a1d9a16cc2d927d50dbe0bb813906dd1b2e082806c8d7b308458e819d16ed1ac62ce86b081bf037c82043e782ea0f9a203c039080d173e21885ce8d63053c7cc440585221ac2053c7af014d06de0db840489a70f0426943e98aee0fa2180c5911e9907ce1b181f2857f1ed4180423787020afa115c237045508e61c382388d770f0473c430b84420c2a166c38b05990d4e1a583528d630e246f542cf800a0b3a1b8c3451c1507d61de81f483e70dc40f9469383ca4e9c0bb841505d2499a215c59d08561e822c2c4b30a5210921a8c1b1036a26cc49880ad06a216143484351936624c40d881b5015a0d44348c1d513f91a2e1ab85128cff0f041ba4111868a0442056c3970159155e1db92b289db13b42ab46138c2627f233dc53724b5197e151880880eb181403a46118bc6176c0d981b10a6e1842329d29f0e79193e29b85c28c3706cc0da861a8c9b0e8c1cf89d28c93244449481a11235186e1e0861a8c8b1eac333464386a216164a781a31479139e73a8a7886fb139c52c43518b0a0d4429785930bc617b41be93db02921d94287854525610df61be894e8c7b020483a4585929e0d4443a837c86a3253c0ce897106a2487449843d3836606d42fc946b0c190d464a7835127b60df60ce8970822306dc0d8811086a30d44195858486a3296427383511466199c4f5435189ce253c0ce8971121a1f9c48391bf0746253c1be83d314aa0d4423dc5770c790d464a78931216a0d440d881b5198a19e48d980cf08f518f629992b088f7)) (q (ReplayFast.packedGroup 6 0x21ec42f84768f5f1ebc5b149438a3e1c9a49fc59b081239546ff85c5127d25064e381a6927f155405a907f0c7d24f62518aac92771a1c9b149398d1236fa49bcdbd0f6a370249ac7af0f5636ea499c213233524c61d687731b6924b610982911df51cc639884de92573a4c5b5492997be51e45c24927a6d21f12492c6830d0e2e22491d2d12695247e3d492048a5305dc7d944a98a5212a2200c7b708010c5e00983168bc304542f0474580721d12216c05508590fc63db83f0866f4c8419b46ed8de61bb2168c39305a106f61dc81bc923b0e4ca3244b58eee12d248dc8b3150d24662bd867a8c03086427444078c02101a115c771045508fe1bd823e885b189c21647ff8f6e1ffa015c4370055245e2138e0c922b0e7c1d08b9087e71ee46c643f18d063ee21afc3f307e20d7a489cd1528f231ba38cc0970e320952488c28f153d179e10985e688c70dec231460d86fe18322f3c38702da0a8c2f3475b99421a0c653445fa3860d8c3ad83da8447117c1114337a5a20cda0f7c21903dd243e4878659216238ea487c659055d02f685880bd27112436318850a84f3012413c40bda16202f2485c38f1ef523ae5ee87af17c523963bb81a915c1238e62c87ab18ad2356386870b092e181c20484130cc1231e17d8cb0884b028421246d38caa04ba225d07121261b4c8bd42af868e08320f7c1ef055e020c1ba42af855e07c422548c582d605a2460c6071e7104de1b480ff026d19962eb86648e0742c4460415182a21c0a460cea3114f083445382068c730834103860b269513761048639245900d601a84dc8397072c10448bd882618b472848bb8ba64e9245cd0fd0dda4594372916c8ddb1b8437691668ce319c44c8451189fe3f8a12bd2cb00b61442128c2570c1e094245bcad30f722bfa212c531084922ce45987bb0f7236ea459cd550f6a35621e4c59d079122c62a289f6915f169c2d648ab873a0e7c6594897912e2f82453c60b0cb5121e24384f4909b45ec89790db22fa41c4426901e913705dc70d467f8eea086433f4899872e469a44bc289179505560aa8151004d225629886591eed222e6748d590e52350a441cacf15aa22a455b4869957622a4576485195da2bfc3948aba85a30da416848478b9e52aa415c3a3075a28aa222c48d2711074e22281d28eb7151c03f463f891a1452050c14d10d1024604880a08b571b247c645639b1a35cc1f58da0862b158c2b28bb8857b14c46fd40a78e522ee200fc75b033e29b40538397003e1e9ca1988511a7a2b5c15e887e803f0e5c05385a7003e211ca19949b0b560c52288c4150a210c5618a87c485131ca45cd401f95fe029c1cb82bd1602029c423948d072e062441582bd15da4bbc540801f11ea22a455d401f875e16ac1cb949b217a0ecc10c91bd237619f49ad873f0d4e489c00f8289016a18fc0c8812b0a22057c2e293568fab0684569475b90562a02363c49f0fa90af610c859d07821b1c2698e2b0eaa1d6c14481a90d860af2434c143004d029e053884710d221fe57f87b515f521de5f087b517b921a635c885396021eac57f483d97c61eac5f040a7908e1e3c42980a6882314c420840a7955e211c3fa8aed107a029c4348b0090e34e2c5724869908e0edc5f88a90814f2aec57f88a911ea029c57d483d908e1fd45768aaf1056211c54083ab0d7220f45808aff10562a041d5858b235e2aec45488f52376219c94a81a690cf14c4283483d96022aec41e8afe90a7045c1a1898b11a60244013814d02c1214641582aa908f20ac41fc2ab15a520f62c488a90e4e23d428b851f2376141c0d3482b9056207441dc24306c20d340a480d504d61784a4f482b8d6a20a69798ad2837b07a419f8f948143028401341bb837606f41af46dd868e312235dc34724a5153e1dc947e862b086435d4193862a1c7477940d3877e08641cb881d0dba064c06982290a9e470a36ec13f02161b7216fc2df1211208e2eb91e8903b0e5c8c9476f8ede4baa405c8650fbf4b7c45947d9a3f622a23e9c0910a8a09ac11480fe8fa333f43948d948d771b5c35d801e86bf1f6444d40a3878225f2049c5a3014616041af930901260f6a3cfc57d28ed1e6e1da878f03e91e66341868519111e3e08a80a10e5902a605492388f1b1ddc92146538ca623523b7c8c7112d1cee3d68db08e6b10fc8d247338f824f0a390c38914c514ee3de8de6846f46fc3b88fb924da14ec11b427f962e09fa34ec7b51b51100643291d90801112e0d4844a836339bc8eb88d3022e1514048822903620d8407f826a86770ec419d8a728127024c11446938f82487a18bc1e3062d0d5653c848f06a91a461de875f0c2112e625c87208c23168430844e789ce0d52254c4b30952115c912837d24ad104620884468d1710549c4464983120d5c12146438d16062230dc1171316234c0f1814d02c5141e3c887930e7e1a9c283435f81aa0d7a309c3b70f7e486a308c7a10f4a1b143e6460da8f20a3c81f414b8282052c0f140c1818e030401345f9876a07d20c9c3bf01a6064a2f6ce570cb517a6614848f2495178e09584788bc3042c13545db8a5a17663e385c28ab70a9c19c89268a9b10246b28e370e0a44c2293c7c31eb1141e204935f1ca914063418cc489db168471444d99da213643dc87b31b81136676884d91ab10b3e12282ce89b3) (q (ReplayFast.packedGroup 6 0x4861a282a703d219b474090c5004e030c10f84e8800b0e541a28121000a4eba502c51d1689280e45188a5237646fc501947917462eec3338bc494072e9c5f2866717a50b7606882dc82f31a243428bbe82430d141ca82a70cda05e47408121004d268ea2191d68eb71d6c648494f8672268a3dac199176516b664b851919250b7636b8f908147169c05185ac82f305e44a7425b85ba096a3a2c407242e1d12116c22d19891a3e5b187b516d1116610f80c308b2023c03f468da63a1a3420e868e94032a243338a9288fb15f422b847c89371dd42d0849a93ff2f2415f8b8093fb067c5b449fb8686169c73e49f9822e234c0458095014205824edc9db0ea60d0c2d392f11cf91bfe37f82be93bb14c44ee447d81960ba423e49dd93ba03b407589f786fa059a3efc21305221f7c15f424191ea23f440088330542378c12049db93b606c44f881a117a127c64ed8d4893bf02044c049db93b606844ed89df13e2067c5a088b71316169c8eb88d30a8e13640f186c5082a39424f8c9db0b1627c40d8819f168227a61ca8117030a27a469d89f915a631f430d85170a6225024f4c395022e06144c58ad503c605340b083451845276e0d889f313d227c44ed81b103462f845888395022e06145e089f713f3026c00f49f7872a045c0c2808113022e1a4fac09d246d27c64f881b1033e06840928b4093e72ecc3dc8be093e306c45d981251cb927be2b38569162527b62988e1e93af02044eb41258eda4f1c092497d8d0a0e244be49df916606c44ef89ed03422f444f681a10346169c3e681d316211ade2f286b693db35242d387cd1e56074e4c5811711a6186c04a808b03c614c405081a702c20d14331841503a527ae04f8254870f0e1c3438087106927a60d88bb293cf166ca4c49e593ca0a4c1478b8493cb2ec41488b7c93bf06c42d38af5003e2a5409293c70d421f34264911493b71724654485f8f6a217a49ec93d155117260d88cdb13b60d0c5c8858b033e2cc45579209022e17243a989df198e318c66c84a31142145c0b449e38ace0afc25293f693c302dc1f049df8f4e216a4eec53102d1276e0d88b91034232e24a3c2e901d916164a38cf28363161427d81b08b0b161455d49d98f8a3f5238fc71f056506c62c281b119d109ee61485a507862a2c13d91a914f105f60be906e8b0b258c2c249139a92147469b458583623a8456944a99226343a18bc74b158907960f2801509521612135c0cf0b46144c23c8357027e05140f1831708be09aa4ebc37b051e3af24eac7b303462daa0d8c9630361274e0678479027e05144e8c2e901c906c60d88aae939b1ee468441b183622aea4e5cc930a3e32120d8d2f303620f1c45b93c711a6020457f89c5953e260457249c38f722da2446c74b0cce223427749c195e2199c56144bd8f1a12f23b7c6690edd26fe04f869908fd12be1c083ab045503e60ba8775078602bc2578c2901f24c9a182c74b0609231629588c49363030c07542858aea1dc41c08087136251e447a88ff10021f94a4141f383e60a12189c313055a0ba24d8c689010e3b7ca3c482f8f4e0ef46f3891a892f208c25e42bb906623f443242b782823d7211dc6791bdd08ae10986850ee208ec15b822b136108ee3b8882f05763bac11d4283850e0a0a21ac05d092d102e009800f02ad03e613d80f8850f10bc21a89768507102c809405780ae0c7a110c0d104420a1a07fc16705b6058a063c2290a8a150c0cb819506c2031c060828301fd26f604080ec804b1b2401242ad855a043ca224299853233524ddc28f180126e6174847e936f14d40b449b59262241a4d9c387292126c61489488935f03b495182e89137115c39e889b082a0ba491b49ad8b4203447834069883201a24d4c16b02c5265619c8994934f0dfc196823726f1269606580269347234c08b814b02c1218e1d1886293430a8c1968808933f2f5c235c479019e267a066c46b019a267e09f81450272039226bc1e90cda180419f84d6933b086c08580270196038a4cdc429287926661e88998932f265c88a4999879e43b24cbc3cb226526561538f1289af032406184d7004d264e90e898f833a2f5a4c6c10d0236009a42bd2a30855086e10d945890270e1420f427984f2405a238c8131dc51196238846510ad018e23c80cf00c63e4494f8fe2931304e407649878f7a4cdc96d86c521823e442e2870d01960c624c0c689130251e24c2ce6928f1260e3449479010e260650488fc92ff4c8425e497d8d52107a4bdc0b501d525e621f849891bf1c2c38688df0b8903a606780e892ef456421b901492eb113c318844689b70e1426d497382e60e5c33f43f18ae20fc21f9c3f31a750c3e3e2830e8f5f1ebc5b54971a74223d23d5cb690f562daa4b7c29315f525b65c7829516f525ae06881e90515253e10f894e92cf259c62e40f381e60d7a4b4d1bb12c1259ea3c8cd292cb4ae468949618cce2e924afc4fb1a91257627d8b4092b713ec6ad49598d0e355a49bc6550d4524d649a893692ab2e143448bde841707a41054953a7662b524a8c8a117c1253e1dc92969297128c5ee4251877205cc1cb8219013647c4128878d0352060c6f949498186032401341ef800a07ba4a3cd0928f231aa4a2c0d10d923c0a46ac0d10d92529446a485f8946228241ac4a308ee20d4a3e44778aca) (ReplayFast.packedGroup 6 0x14d42f484930c722a42049c089012605d40f280890afa07ec1e185a50eea03cc0ba80a30b4e3c2c24d84b5036212dc1cc83bb0c220e6c3e680af0da21e7c91b87690492051c183816487371dd4397839b28ee1d7409d43e78f9a441a1ddc1750afa126c78583c30b4a14d470184cf09a20f9c3e68a9521e2419c162911c87373bfc85c8e9a83f702240fd80f315ea14ac25981490d160d3406a89a883f70e6c1dd81fb01e602240c483570fea168c755834b032e13c40958ac50b530a8c196885c8a0f065c151832d0aa113c656689531cd22afa1cdc3bb03f6022498d80810fea03cc5518ae916062b5c4c0839a8777024c0fd4387870e03cc98a41fb877603cc54f416583f604740b243bb81e62c041a580f314da0eec0b680f30cce241c498845383322aba1ddceab15890e6e0cc8ab2870f03cc53641b381462cda0cdd127046643aa079d21d01e5063628e89e281e703cc0cd8199031a0e1c229839b077606c427d81b318dd0e6e4e980f30735114e1dd84fb1a2d0e1e0d1818c836705b44158453195506361c380f38336274c04492310c8603cc0cc81b1031a2c945a38b2f09f606cc59f44a9998e084c6474285842605b4142445384260a121d2cb4d28f22caa0cdc19b077634ca1cdc3bb1a410e1e044864307762cea0cdc0892462190c0798b5d031b068c4af40f381e606343b983a90cce241c0cd816d033206c415183830f9e13ec65c821318f9066e07980890c8625720c6c95b01e703cc3a58667121221240cc81b10bc62272079c1a30112190c5b540d786f203ca044c0d7011221d46eb8093031a066c57a8587069606646d08d7b070e3a4c54d87fb10be2baa1c3caab15862a6c56781b3865a18320c6c0d70112024c993813f025630a46eb83c310ea06640d8819b15ea161c28c818d01b604540d98e930e5a02041c388710e4d0e1e28c8ae71542132457e8381106906ce2d386110e7e13bc444888f237e212c4548ad5113a2b1a0c6c5190b0e06c4095818d1d26336c49e8726831b06c41e185a70c221cfc2778889237e22a4558408983362bb40cd80d7031a028c2d383870b1206640d8839b15ea1ad40a486a50f9220ec08a81b3007e058c28b8aff0e521c9c83d9099219640e42198088873706c47558ac50cce241c8df88a915fd0e1e580819b84d6035a092c32d1675035e06b8963024a375c1c38a9b033206c40cd816d15be2b0c5558213074a0a145774387824a21d44b180d7033206c40cd81a3020a2bd428c84b100d60e6c5588ae715420e1c7498afc873714640d88105096201ac56a412592c6028c1cd8a9b14d605b40d18ab9159e1ad457a819902490e6e4b180d703363aac1cd86b515ea0ed458085a3032e04ac4468ac48737068c05184f1152e2adc56687730b4606648e58aa7157e20ac2f3419b92c629b20a9c28f01e70cb443140d793a62bb44e980f301ae21d457a84b10a3206640d8810500d62bfa06bc0f313a6035c57685a90a2e068c0b680a30a32147c57a815304861ad40cd8abf073613c454b8ab714ce2a9c49889070a0d035e4e980d715d904965558eab15e22b0c4da89c081af03cc0b689d3024a1ad457a84b1033206c4082806b15422c0c5588eab01ae2b1a092c1a302da028c2788883152e2adc5da8ad50ee623d4082806b09622bd40a9819b157e20ac4998aa681e7274c536406d8a3201b206bc9311c8d028e051856123ae15a42b38b6881470ad41a581250e9a4f1c5e081250e9a15049e38453129e234c40780f3170e028c04084a928f21a2447f8477093e035c0d344a9824a1d342a0845301e6028c5e684a907d6069a254c94f278e035e06b85310c35028e09284530e9a1504469880f01e64f1c35084a9024a2e1c5e085a70f9a020415a81d328f21a2447f84770946028c5d889810b91074e5ef87db0d0e45ca079c0f303a61d34469808123ae151c2a18453129e4f1c0928be1178212a409282b528f223d48dd94750b92276c4c08b9e83a71d342a08453024a074c407c5170c361a7a0e9c4a90e9a169c3e58453129e4f1c09281d316da2e1c50185b512962f023edcbdf09462f0a3a6c12509522ea2392cb0f03462ec2357c40b17aa203c05840c382ce038c06180a088a70ad41a5845289e329c40d18ad685bf0b7c33344a9856a0d2c3a9812517ba04942548453170e0ad4a4685c9137a1f7a254c2b5069604945f04453824a2a021a5c199036103ce0928b8680a704d425887710b1605bc25186830b6a11dc35788a3114a23fc22a8453237a221c4e7926b1dc613bc27883eb06961c943ed874d00a603ca092c1a1134627840c684a915a627c44a7812513d2139406bc6c501ae4304948870a93d306844d189e9095127c60d089e1134612a446989f101020ad463e80a30b921f7c6aa49f1934606846ac49e9856a028c4f849e18342067c5a089a3a5e212a23eac19f16551e464f181a68953281c2a0818d13c204940d0858b056a1f544a78a0b075e268c4ed89e912ca1e4448391bf0952087c6a149a393c2281c3ea8a0b1346253c2d387c90a82063409281a10d42074c4b28767141a002c6a08c770d0a3512506c6a1075e162c4b287670f22002c48391bf0952087c6a587991a8d282e4f081a11ab5282607580c9128d281e4f0927e93f702d477149e1868627844fd44e996d62cec10fc1351119)))) (q (q (ReplayFast.packedGroup 6 0x169445080eb016a10443e88d9501d602d4a3c88f5237646f40b784e9098236c469383010cfa0bd4a204411a8f223d48de816f1dc6104469145a59b5e36846e0821f1a651486290947911ea46f407580b519fa3b8c670452199f633fc686821f19c5134603683e5033e162c0b7856516d222845aa8b5b082312c427443e5812609d4036804301460f94309949717c251e447a91bb05132f8c4b08bd084eb01b42b2809304ea0a240b7858b08220edc5f884d11b7622846ce84e90962311a268c09304ea10441db8bf1051201b42c5885f18ad1046144858b082209d403685650126169c18784d10a4222846ce947911ea1dc40b7838109d212c46d68ccf075e084c40082a31a4a0cec623452189a2169c049827505120e446df8dab1b3e087c4ec8d3089a3169c0498275061e0a242c5839100da159434384a310be16d445291bf0f8a45447ea8521199a13444b345218dfa316a268ccb5043e337a144c06d0086498405186a508c21a842b284d112522f7c5e788f50d1222845e48771051212c47d493a089a3217c5f0441180da010c05184110b16341442f8d0884eb01b402180a309a209d40b7858b033e1694290885f16d116965a9885f16ad14862b28b65114213a42588b5889d351e447a8771274109d613a858716162f1c40b8bd284eb09d4587885f162509d62b2846109d21f6c13a8bcc89d3205c42f8bc889a310442c5819f1672217c59a4411972e161c5ce885f173109d613a919680db024c0218411241201b43099497178236042688d7a80db024c20892091b02028c04984e9241235ec04992091b1a362403681010e5a02043ef84f1a6a6331a274d20919e513466c7821f1a41133e3df83e0896b1b7c88844118126010c051841107ca126c4fe819f16aa22a447a91bd237612d419e920f07624edc3df835916d625ec75a44b587ae1e24495449b81460c1a208c04301460f940cf80a300860f9418389fd0126104419e8b4d16aa2d6c036810102c211de0a089ae882327f40cf8771070205bc5a68b6307ae2cec15f83a7054623d44008213135a2cc21f2cb9b17962f445888be1020a01b21ebcb5509d22d6a183c19f166d029e1a38b768127029c0498c7c855b350c1f58d368127029c56980a7060e024c02180a30b4e12d42678689055a0f5c29889210d4a222c1f285af082245bc8bd8707089d0f96490888b0d4a14c41f2917f230e126c383810b01d603b4226805f03c50f5e0d383d7124249d21ebd47911fe1a241f5849f114211dc2c5808126362eaa156c4cf096a029c04980430146134415684ed1b9a0f5a276c11923ba14d44db816302960d2432c844e87af010c04980a7096a1dc42b384cf28f223d41eb84d1114246f45d98d4902de13b408c91dd0a6a058c0a58d1313f603aa276cd4309624e82156c043014e12d426783d70d120c1c2d386a10f9a0ab442f8d5489a30f5c0d38913138d126e298849b02c50f9635087cd0226460c29583e4899f029c1838d3a896b029c6ac43e58d4a222c8cc43d78b0e162c5d641138d122562053c1a10226068405383bb80862a02053c1a10126029c02184b507ae2f2c05384b500860eec05783e716ee15941f580ed034e0204298898123a2059c0b1832b02020f949a98b8a896b024c053849b828605340f180ec88231a843e6919887cf010c5f043d7823214ac0b143c387d633ba1cdc41108550c563948d8c814f06840218a8101260c5408c91dd01020eec02180a707362f821ddc307008606845e040a781260c5405383c103120d6c84b88af014d0c560d08043060e2f0434f8bd100862a0418a804326a62f84237839b93022e4218ac0430b0e25420e9c39d2139029e0538043055505e63428d90814f024c1838043034205e40538119031247741ab835b01022f845e08981212e2e42053c1a100862db418380a30b4e0c543e486a50d3e074c2da8bc117c2029c47a8bcb0ee20a247e193a109622f420e9c8a5237e2f84053d4790c3a029c5ca41798342010c5b683070b4e05e43e586a103a62f741cd85170a6a1e421cdc68523060ab62d7917283a7074c5e141798342010c5b683070146169c18a87cb0d420e6c15686a50d3e16d43ed828902f24662156c31506f622948df82ad17c10e6e5dc8bc90d0e128c8b9420b867e082a1c3c6670e464d42183c30715a6010c15583078bea024a156c0a3057e1e0c4ff8729173109ee1d783ab1975092606280cb08fa05ac29a84b7244907ee3368a0882fb059c0b085350251059629590fa828f0504156411380862e1a079c0a318d503564f2896c815f010c0518b9a8127010c7644089825205dc29040438146022407981fb012603543fa8e930bf200440898043135602ba021c11d0086051c22740af81e6024c0fd80d51d2602243fa85f9023a02ba089c0d503f603cc74980890bf2047404987f50a6a26ac05740d583f60f0c2d28775011205d4051816509da0e1c324857f239630a473891a915ee035496c81130aaa0ae4140908082cb024c079887101e6169c0cc8a9507cd051e0b4820509be444c02140af8d42004453684c902fa411a049c1fb078616943ba808902ea028c2be80931bae3c2c24d84b50bf209ec33a811d0fae0dd41eb8169012607ec0ba85a5011212d40798f0b0fae0f0c3ba80a31bae15f424d867504f60dd41eb88b508ae) (ReplayFast.packedGroup 6 0x10c14380b7243a048e35c812285bf0d144c6891c82470b7c5a040b7968a010c14389bf169a2dac24f856500860a1c23580af0b122c7407592a3016a2c440d08b4124460d1c8a88b3b016e2da459b894316aa23145658b5b0b6a048c7714261875a1dcc13042df83422c42143c1eb00860e3c143809b030a1e3c4ce42bf815e2692143c04303d60a1c1db922116390a1e0f585a70f8a454458e427b8976109213ac46b162107ae0f594250085092607692a30271086e1bf944c83d73b240e9c46b0085070e3a582de83671ea44be41b193862d02093c4e512c9028e09380a2835f0de40e94005822e00120c9c3a104f506361c892a4823b032c4f340e5856a276a06fc0fd0e3d02be046821a814f166c31f40a386d2064a049c6030385013e06681b08087013c0518043033e2e1a027c0a30126013c3fa8b2a8147029c0cf804f015e013c051853501261fd402180eb01da04c419e8249025902be05780928147029c0cf80a28187037c00140a38146024c02780af8fea29b2051c0a7033e06343b880e50702024c06180af22a21efc1a380a702de013c3fa80a316d60ebc0d78517140a05a40b38b5b023a053c0508b3b054626c45988213100223d40f583a4835f024c061804f0fea02bc0c68347014e162c02180a3128207ac5a6418d860e024a072c093009e1fd40d940c3814e067c049804f0fea2d14049804f0fea2d8c049818d04ea0edc1a383d906b64544053858b009e1fd42528287041e19041828685057e03944f186ff11fa145c14887e302d22d6c59886fb023a043c06186a7035d0a1e0518093009e1fd4053858b076e0d1c1ec835900860c3c5b489e30a2e0a1a187c3b70c1642ec47b934b03b60c841ef8013001e04747914307809e0c163fa8b6884eb024c2d38275031b029c0cf80af8126013c3fa8b1c814f0eec049804f008602bc29a80eb01da029c09840af812602bc749818c83d703b404c80eb0afa115c4d792a301a246ac0a3820725fa083a0c6c04301262f845f1858908220d1c0c68bc11282145c10b418d81260d1c2c4804301462e6c027857d01d603b4047818d040e077402e816b118a0c4c0b08bd1174a04ac1518304831b0d3ca3b40af808602bc54040e58b0e0632057c04317ba02bc0498411068e013c02183e701ca06e410782070c8207ac0d3853502d2059c08e810f00c2009c159c0c501d507ae25286ff05222e42072c2bf11fa20cc2028b90815f010c5ee8411012613041a3804f0fea010c4f780af07022f8415f88ff0fca21ec0f5853502d2040408e810f12920394040817f162107ae04983b7068e0f640f5804f0fea010c4f781a7094a0acc0b4811d021e05ac4a486d729690ace28b852b24c216d213ac7c522a103ce0ed8013135d013e0278c93056609d402780f3139616b410a87d481e7024c079804f04ea028c3ea94970c2648242c58c6b1946323c6528c730e4e127c10f8c85042a325a079c0f30567013c54f40f3809e327c159809324121a84079804f01461a946518c8f0e52128c341916e81e7013c07942b384ea067c0278b2a84eb010c5c3804f809e2bb404982750146013c0218abb060e0e04540816f115223d43b882b3155e084c1d5880105460b2a159c39105650c1e0278afe8597525c56242b3a9362a4213ac04f00864b1a0ddca831606087c563406d8286053c159404f8126013c28b806d012606ec02785170a3209d4075821501da1b740984275809e147c02181a680db03ac076806d0261085e076813101d506ee049804f0a2e010c07580ed02620d1c950413193ee05a2096c0eb01da01dc058803d02c6387c205406d868e310a027c04f01263a4c0968093009e0edc021806d24122fc45bb858b18a2217c61c406d825a024c027806d00860c3c1a381310376162c076819f01022d8c3ef885f166226b45a641bb97ba2c445e5810500d6277429e87908263010c0518274825b024c02783b7025a2fc462b412d80864b22027c1bb0ee2024c0368307009e482410a8131070204b42c5816f292e0e440218217075e25046908d7b054622a447a88010952526c4a242179b1e271c6ba42158a6203ac0768077012a02841cd8162837704c4096858b02de024c0279209292e0e440b9806d1b1a37046998da1075e315c5f8949b06ce336c49889071022229433e935b0d8e1cfc353893f1ae504c60968093009e482403680a31a12162c0518d0b19e616141d788a111ea127c8dd886719dd04b6049804f292e4824036804317c22f04a3c88f523762f8c5e58ba50b120fac1d48867176d013e049806d23b60c3c1a38521009e053c1d88f7b06b20ddc191873f07ca126a027c521033e148424d89fd23b603ac05a83810e6e1e0c47d884511ea46f43b8816f1676013c4a68b6b074e0a8c3a4874306022004098812d05ea085410b81bb0595126e24d85218086028c5cd804316222f84274cbcb09a322a447f87e50c7a03b21f2c9fd033e013e39b8b6b009e1e0a187c04325410c1e04980430b4e0c1c904830f0f8a45445bb858b18ae314415f885f11ea30f45fe91bb0bdd0c1e051806d0126169c3e2915109820c1c2c586a509a2461c0cf853107c913460cf873713f9130604985a70f8a4544208c04316ed0f9658d8b1f13c62c5213ac307173501b604980a300da159413a83e50b16134430994970a42)) (q (ReplayFast.packedGroup 6 0x46ec33e874126b61ab435591bd0b1e05bc1308269054a0c04099835e84932a040d1829704922bfc5808aaf0f5a0aac299922b26362a7c0408981257e2b92155caff04920a5c58087ad0b1e05bc0d18771056a21a457688f511f612c4394856d2376221442c89190b2a4d6c2288add0d4e146c1b58d7709990a5e54081a301ce09240d1857b15fe246414b853324564c6c95f840f01021e9c4e28aae852f0e840b78afb15da2abc56e87b7052612c428d87f700d612bc0808899153d092656981a327c60922146c01f0e5509b6342868318e909260d18aff049229dc53a8a7f0fea521453e8a850b1a17bc3d487d884932abc0d18aff15a652143fa858f049246bc57d8b0115da2a7c2b681b284930e1457d8b01123e2b9210fc01f19a906ee00f8d988347007c57c41a192fe0daa05bc01f1f79014e00f8db8809f007c6db40439a9e007e00f80b7009e068c5368297003e02dc02782aa803f007c124826d016e013c96b401f851a0a5c05b8043235e0924027801f15ea014ca4b81bb03422ba453d821f158106ee05b80432456013c57641a185be092405b80430376525c027801f15ea161c2b381a1061e0b2c48391bf06261c8c55d834311da46d2189c46d0efd0c3e25888a903ea23d40b7896885bf02dc021922b0492013c0dd801f15ea161c2b393bf0b6a228c8dd82cb816e010c027801f15ea014c1658645160107d63b88971115106ee05b81bb05bd07be1ab8196837707bc0dd80b70f36010a0ddc1f500a602dc02187f5003e2bbc57a949703750b7e0278a6e83e303442cd889a83df02dc16f41a984320ee43c6818304320ee43c6890303e207bc0d48252860b13ec57d41a1816e013c0d041e583ca05dc1b9847d07a506860298b0082ab05542874053834202dc0278053107d06860d0834a8147036446886d701450a5e05b80e50085092605b804f15a5068614b838504920ad402980b7009e0c1418781a101ca2a02187d1af072e062405b804f003e2bd42c385670ee23734445878311ea23fc43d85b501ca2b3c56684b1274205bc53b4305816e014c0278828852f092418280b7009e06840d1829715050c1605b805305bf013c56a429781ca29ba029c05304db092438880b7009e2a42029c249052e3a4c13680b7009e0b7c54080b7009e007c3fa87fb235e498c57a858715ca24bc4388aed0e4e2aeca4b88d3158a020402942df816e013c57d4297816e013c963428d816e013c536426d816e013c57f4249816e010a0fac0b7009d028e051828c83d718cc19240e583d6042c2f080e5003202420f5c81d03ea0d841cb81850fa6469a072c5a3022a042c2f080db08bd02de07280b6836351dc1a79236833f0c5c58040b7816e214a072c0e5016e21fa072ce93116e02de3d380e522a202da07cc7730ee2370205bc0e501f21e9c49a83b724361a3c05b86b5062502de05b869d016e36ba07cc8e31d26039607285a709b1039645980e50f7202dc6d788750491039605b80f90f4e0c146a483c901c903e615a87a7033e26fc0f58399036203e414b41eb8f4e067c16f859d013a0fdc1ab87a30f421afc3aa813b08fd067e15a85b30b621e9c90e8de706ae0b7c4f983f3033e06c40c4888b0d4a350c0f583eb04d90b7e05b8d4883d714c48af40b786a602dc16f81eb0f5e13ec187435383d60b7c90e868f0627067c43b430f833e23aa183c3590e2d02de16f81eb016e1eec3d981a303421c9490e8b6685bf0c1c0f587ab05be067c41e42df89f60b7a183ce9305bf0b7c0f589d5016d049e0938d5a816f07ac5a08963016d06561148194804b1b2401280d127450c164e68ce885bf07ac0d88ec5052f067c4f94287a40e215c9ab41eb83d624d43d391e3116607ae3d385a703d613641f0834711c507ae2fa81ea84db34dc3dc8d7283d7184c0f5826b049306844f941eb8c260fcc2b287a70b4e07ac124882f04d6168436290c11a2627cc39f8d5902de04d42c387711a8612c42778889111e1fe440a84511dc602d424c42498a8213b20f5c61307e61e9c6f3835703120ab20e9c08106a5033627d81a6811b438436683dc809f02340cf8043015e11ac12492a3009e0b7c5bb404f819a010c05781eb0492004c13d80ed010211ac9519223011a15a402781d3076e48845bb41d3974a0a8c1c18bd117c60a24483880720ea05fc5e58101136e0c14195855082cb05240b14123a43a069a066c08d033e03340918043076e488427d8b768247048c066404f809e2e6a091c08d243a02da066c1d3019a02340d18d36819b010c0b281230b4e3dfc0218165019a02dc046416582ca074e091808d0b4e13ec3e29151033e2dda0b2c08d02ca068c6ad4165811a02dc091808d034616240468569197235540b282968247048c0e981a682cb48c44894123a6a602340cf804308d626fc09180b70ea62e6a091c04308d602bc046819f0ad205b41c180b724462f0424f8b9117c22f8c5d287710b120a8c4a18bcb0246145c28e8bd10b3612cc05e816511ea1e0c3c287230cf21c640509431261a1a2c209876502d6009c38e949e82cb16241d691bb1002098430c826d2199048e5f185890b6a228c8dd826102ca0a2205bc19f10610236021942500860a1c2358123016e010c14380ed012e0234124827b26a611ac58881a11682488c1eb890f16390c1629a89a8816f) (q (ReplayFast.packedGroup 6 0x2cc44b58b1c82a71a143db839f051e084c4d38237167621849ed8463162205bc25740f98b2e1ef429f864d0c9e2d345aa83eb1689035e09980d71b622d6c67e816d033a2f449ed91811a4e3344498828f10c206bc39d8dae81af074c8c093db02660dec07c847b03f605b406b8d0b1b82337469a8da304260cb41518fa10599035e09981d327b646040fd847b0472166406b87a70c9e018c2e040d7a30216649ed837b0476518428b825f02a6035c66d425f9a661b2c691423ba7b611e409585a91a4234cc40b8d2284734f6ca688d0919c226144e98cf283f70dec5b58b3716d22cec59887ad02a507d65e081fb16ed074e09981d326a607d2115c22b080107d648a831301f2504c0ce8be117c62e4444b85750f5a0a3c109882d137a08e20e9c0f902662dac5888b3716d2074c9a98b3083a705bc3d683a306f60a3c10985950c9a2d543fb88a911ea23f4400883303a603b2099c1f5003e04cc11d8b5f132636e211dc23b02660c2c12f827508d6328a13ad181243a1edc9ed88ab0db61f1c69a8cdd0b7e0cb414987f71b45097e099823b061609d412f813304760c2c13a830f0b2e1edc326819d09d109d65958b6b04ea165c18b945f16610c5e5b487b70526163c0b78b690ee21934352873716aa15b425888a911ea512488193a116990c2e099830b062e48742358ca4859b210c1664317861e06744c38bdc86172d8c4c38b6a85ff027c461423b82662cdc685819d243a2e6a099c13303eb325c5ad819d08d62f42099c13303ea1e2436d87c705fe08ec651846b04bd08ee00f87890db61f1c11d830b08d6326a185c58d06f21ec49ed9181090616fc06b8cb3123e348211dc01f0f121b6c3e3898f0b1a0de43d8878904760c2c0ce8b87062e23d48dd828909ae2dda18bc8a91ee633145e58bc10cf20dbc8b8430b833a2e4211dc7b10bde247c483819d237e2e1c5e08cc50666027c11d42ff96562da42358b1d06f21ec458882ff0616135c59842ff803e2d7c2c6891f27862d32099c01f02662d7c64d819d133d04ce09981f5966e0c5c63541338266325c5958ca303ea06745c341f58f5a4f6c2cc918118e6193406b4133864211ac17f9413137e11ac35281330f5a2f840ce8b6882674d4c2c683790ee60d2c4a68b5516222d345988b690ada1ca425888a902de23d442c8455026607d4881434b8b1a1dcc12f819d0aea05b45e58bc1096222a447a88ff10b21f94234907484bf06745f040d782da0de41d18773065a0a8c3a580d70cce3ccc483890919961f3c424825e86432d8c235819d17b90c5e2358313833a2e6a187c19d17c50c2e59d81250cbd0bfe5e8819d16b50aae5e4819d16a5090e0148af5069a0aac12142df95ba2bb41f58ae485ab164ca3042cb8ad6068a141c283087210cc4bb4297803e1a94214913484e3007c60f4269803e35aa12ed0b1086a48b20dec3b717e209820d6c7d90cf906060d1857b0052508c57a413d803e266a069c7ad0ccd00a6014936f03450016002899480532aec01487a72902068a051c0a301a61edc3d68dbc81a735543d48d5a814736ec6e087b11ab100a60d1802901460e443fa949b290a034c62b8c59070a30541348c4281a7525c051c1a30052028c31a80d315a604f45628b01150216641df8506827b00a431a813c81a7068c05193db15a62a040d1857b281224bc01481a315fe06041d0858f02de18d407c8aed10d212c42b688f5237621643c9946d0cd61d043a380d2830318d458040d38db6097448c86b304e2233c1f788ac814700a405180d3035a06640c041ad81a62bfc3e380a3034635546898d5b0cce241c8df8f73278634ea0c0ca81027b2b144d08b0081a7068c2bd92e30346165c051857b00522bfc09e81ad15da1ca45628a81073a034c0c041ad95da0e842c7816f0ee21dd40b984b10e5215b445488f510b211442af80df12e606065628afb153e0cb43ff413d8346028c57f87710b2e15ec01481731a8612c42b688a911ea1ed48de8d1302de163c7718859016a114424e40a3834615ec014817327b6028c09e8aff0f8e1a945408aed1602163c0b7877109ca12c4394856d11523f1447a91bb10b219f4228873f1522165433681bd1c8504f62bd85330f8e21ca051c1a327b62a040d185970af617040d180a315a6163c57f802909ca2a7c57d81ad06b20d6c09e8533030104f61d0886911ea46f409e8a90835b1a1414a858f02de165c3ba8029077215ec2728173206a06248d3808115da042c25887290ada0bfc3c38451042212f42af413d877207a419f82d5063e0c84095813d23de0642051c1a3005213940b98397035a207433f801b014509a6394856d01b5098600f8c4c8493007c69541d9803e326a072c01f17ad00a60d1936f00522aea06dce690f0501e603c88d280d7007c6804029805201ac0d18249239e14cc66540298346076412481a3097e2bfc39480e5056a1a94014806b27b60982014c30b27b64c9c61488b5088204fc54a891901b617a4014829684c322a447a8cdd1cca32ca035c1a300d615ec92d853315d901ae57f826901ca09240d193db03b212c42bd925b0a2e01ac48888a911fa20cc1cf905f0fee098463942ab86ae2d0a152c53302d2137c1a488dd04110a5e7fc90d121ee18a4a6440e581ca0922134c24903460c2c569426182020b044eb81868267) (ReplayFast.packedGroup 6 0x33e417f945287870ea444588510af2508c4fa80d685ff14dc1e141b395764d4c0bd88971a120ea465481b319f215b4a1d9439166e342c1c584b31a0a1aa423487a919e6107c33c82fe896733e459989bf0a6e0f0c67941b399520ea468481b30f8612ca0d9cc6b0752342467c856d1a0a06cc68587c109674544259417b82f613ec55d43af8f86193a0bdc17b166e09ac0c0417b82f6222c1d788508713067444543339a0a36ec3948d9c83ff0dfc1c482cc826b04d419941f3878207fc0f9436d86720db2283c34702d113be6de93cb1a61102e005840b0dc21b7c88244ed8966315a274c73716d1119e2eb846689af0cf492941ad96ea315462081ad18a5134629b8216899b076434281a889831c143e244bda2161b7c88644b398861ca460844af8af2115c32544ad8d0e3632255c4ab095a2fdc61d44ad8d0a1a0c5f744ab9b122fd43448c5283d307a413044a98d420e7c89344a78c62528a252cd371ae61eb46ba44a38ca21b4a24fc5c511cd127689084211ffd126e26c801489330a3c0ec42dfa4620b7c29781a285bf127424c849b24624afc16f449d893221d40a486b50bb61534311449b8b3e193224cd23103450a5e26c87c9052d122e021943b1681120e32e89750cc511f63ba80a3002911ee213837888e315149f044418b9e1102234c591123d118e7e884311fa5117e27a8d6688b735e468f874b1afd11563318282888b2d6c6a4819d17a1110642384330836401a0c9c767051a46820c8c193032110d619c8c088853151c9b9442581ae222a208c547263d103e4cc899687b714cc95e438382722302093c127059a0a4c1c14351880223e211cc32105260dea093c291052a072208ac965024e3532031d21d04d213ec36d87c70472018a060c3510b3215ec215811501820f6a205d1190de645da11cc2390b850c4e682830b0e420c4a19bc4570b2a3aec19b84988803174c38d43f78af251da0bcc75b07ee1a1c0bc43f79272362a1f9cb230d0a2d3a1f7c92516fe1a145e143e792aa2efa1f2cb2912762d2a128c68523822192014c02915e90016128800486db00a408b8af5029e058211fc659041908f613882b1052a08f209dc13b137102ee47980bb0ea1029e053823e84f70f2c021410f92361f341cd8296814f09ec08780a702c25094057827b014e0f941f087a701d6032c4c6806b0266013c26881ba84f7488c124838f014e0f641db83e124460a343d384fb01ca0d2c02980eb0cfa02d42384253868e098211fd42508d60f4a0dbc5e525e9029e0db80a704c20d1ca1280f884771bb445c86e90dee46220dbc34504c10546319886f01d505363848205281504de38492b50e1d029e053810f829a050c4c440a78b36512407680eb0476025c04d80d10196262403a898b0976043c0af852b293e05442c1836d0a52029c22d848b258606dc3848137040a3d0a0dbc697049a06dc1048260821f03ac065823b131212ec03a80ed013651240b19389021e104c472423ba462512405780ed01d6025c04d80cb004e01d413d823b15c2043c09b8261068e246c3e682050ed6069a087c4bb021e057c2c18444826f12eca4f813706b2094a11dc0ed012e02bc07580cb004e09ec06894491176093411d833f245a23e4104423b81d603b404b80af0196009c13d92312892198c0d382830a5608fc11d83eb04bd0f96295816686e70dcc19043df803e0f761bf944a86e7060c0ce837287af17d44e983d380860f2609983bf833a03921ddc43325510ebe91880d6803f007c6e243ad803e26ea1d4c01f08510e9600f8b0c8747007c697439f803e322a1cdc01f1ea90e1600f8bda8707007c62f4381803e2e321bdc01f19ad0de600f84a686ef007c6c34373803e2d821b7c01f1b090dae00f852286d3007c2564367803e14921afc01f1a210d6e00f8d2c86a7007c69f434d803e366a1a5c01f1b490cce00f8da6865b007c5d74321803e354218bc01f1a710c4e00f8cf6861f007c673430b803e340a17bc01f18e10b5600f8c9c859b007c63c42c1803e3032158c01f17e50a6600f8c4e84eb007c5a8425f803e30fa11fc01f186908f600f8c4a8477007c615420b803e12aa0e4c01f196d06a600f8db28307007c5ec40d9803e354a03bc0771f1a16ac300818303ea09540e480d88307082c0e4860101b319b406c407780ee026c0c040ab8f8e49f43e2407780ee092c0f4833f040d01de30080771f1a08641dc823b0352094c361803f030602ac1588948835319e434b800d035108ee7c6860103d2086406884c71f064abc17b81c9258a181c10442398b2611e406785110b8107ee386870b08b624da031c59900c607ea11bc7a723a505563af8154845714b416a41fb8b8248743e341f58c0e4b12097c7770ef204ba0e9c60b0de9054e1ab93ce8267007c5af4125891213d207cc04301af007c09980d516be36944c9801f1b7213640ce8bd701ae274c6c240d7803e36dc043898513020a6469540d581ae04cc90e80f90626049406a819d17c22f742ba87b7052a1a1443289010fce06bc5d281f511fe1f9447e8833052a0dec043823d02fe0b0411f40d582da0dec1138915033a2e445f080d517ba1edc11541258b2e14fc326819d17c22f0440b8bca81f3165c59b8b6901f22d8c0a98b3123022c441d081d3024a1ffc326873683a72cdc5b48b6302a6))))) (q (q (q (ReplayFast.packedGroup 6 0x406a1dcc3b90fe228ec96a44bb91fe1f940eb8b40896710cc81944ada0b2063c13744a58d06328a250c15b0296491a24ed165086640aa23bc4310872405a21ac43322d1104e0c7908887e70fcc804841d20450fce05e8421228d022602f80c509122634013810b01110f9601d800283eb10cc0fa437187ce06741ab436d808e31221abc3e516561a1c1f941139ab209b463d868502263622137d15b2276124484741fd83fa458c219902883fb0eb405e901e823f047c2978339061104ee01890fb08663fc208fc1a308ee156c13387c9029e262c19c826f054e151c2098415023e1c3438589910c0e0314330898d004e10d41b884fd06ae505208fc477082a09bc0a7898b06da150c247811f261e27442c1411f882a104c4c5875909fa07f409d8583023e1cc223bc14f131609bc1b685430a8a145428687610eb214ac2c1811d027509be130847704de262c09080a7135e0c8223bc2670f9911be210900086a70d4c0668316864309f419081a88893010c6eb83c886430e7c350812722290b36190850111fa20cc05389b3059910f61df8042885f1a841cf911488334a8c159898d08ee0ce40b04403a1f210847fd40a9a03e10848a140218042004c054437980be0e821b5c2130522202a170c4211fe106b60d68d04855f46d41c6836126d60b8408f86b680f701ec15743678836403a16dd141084240720fad00d0836406a05fc20d00f71fc407440718b2a1cf403d928a80d314bc9014047982a1d2c62c4031875a02f47f7402d805a01c40238166805b3f7c03890a30832011c83e803120ba3f7c016804900e2428c2628068806301c4141807121463f7c20c8fdf008e41f40248071214600c405f90ab0c1207d425f806980d20d9a0fac2db1fbe011c83e804900e2428c39c871526f60dac034c8930fe601a2023c0710006011c81e846f01da068c208921315c9011e20190a503ea3f7c0188071214602f403480470096414484d837d14a605a20fac07121463f7c05e8403214a000c3f687ef110222441b384c520ba0df407583790346118423691e103ea429a20cc43d0005100e3208071050502fe261889f10da22441b34071880614dc7ef80bf214a000c20c88bf064e01c220cc3eb085e427c05f90a50bee000c201848f276242a430b8418885f02fc1ff80e8880702fc852843100050eee0dd80cd06dd02fe7ef8003093a427c2138537017d0136018804d085e01a42e387eb24220fe205fc0bf04fa42bc24e909f084e00c40268069122e1fa48549269089242b43128402817f127484f86db077602fc85386210be5079e8e481e6817f1b6c2138369250202fa24ec443000610cc7ef449b89fa1e92165c2cb0f9a42ba241cae5153e1a2457f415589760552235c637270d11a60ce813281ab14bc06a4405880a29f2232c1b5019a29f2231cc1d267e0d2222ac46726d9113e0f191dc886f439c84c82fb2345106620c864686f310641bc436b88320daa1b4c41906d10fe620c83f886cf10641b344038832100a05ec437017910e621c80bc886710cc05e4431886202f21f6c3ed017910f621e80bc884f109c05e4421884202f220ec41d0179106e20d80bc81ab0f1c06a444d8e0a248a0aac59d02a911263ca84c086db253c1b643bb80620eea060c10b0181035e1e380d683eb1c040fa41d38c66074a15cc57108c904be09782b8885f00c4a6440238f7a008a1d6c42f017909d62b6857504e90ac61d682b088830e2c3b885eb10c90f36682840d18f5055e1e686f11aa903d607a82e1275e4ddc0ab440594d60674567421984320e3c1d9837487df1a0425643e787de0f9a1f5c0eb034508ee11d88b907d612f215dc2bb08090fae45c86e30dd6443a1e1c0e9091e1c321d0c6310733049420b438989060a0a091c12301790a0e141844f01790e0622a80bc864712340928d66861b128405e42ad855a34ea17fc0d71aa9070e05e81c311e213aa165c6db04fb246c13bc7a7016d09a60cf8af4834f2bfc58087ad15a5048ea54849c81d3112422080bc819b0fac05ec0e91aea033405e8d36819b033456e40e982462b7205ec1a715ba02f44e98d60817b09a456e81a71ae6460466080bd08d603a44ef8c8483ef164ca4941c388c610e4219906c817b0f1c3c484a480db50ec0c0406380c20c3452980630386050c16580ed01d6078c09c82e91072113c14181f7068e0d1413494230b2611c42ec85490a9602f438492ab073209dc13e806d06e907de165806301d60c3406881f68597018c0a4830d0596068c2c984710cee0d1c15042cb8596018a150d3f11501070e031830d00c2070c91692c321624d7c84041c394a6018c7bb887511a2142434681a680c7294c031844f0fe1018e0e18a53089a0a840d3806315b90bbe33c906283870c34529844d0542077409582690b860cac0e142a194a61a320e1c7a71ada09a46b48d1b0f7a070c6ba41b38eea126a0c5c19d0701061e05381a282f7061c3d383a9290206cc445817b08d2225a0c3c1b302f6222c1d4889707122cdc1e18187013a48e20c3c3a9287631ac17f80e71a1615ec1d0816f1a120dfc3b88cf30b0a23d48dd867d0e7e4d4c654898104261834040880106564af40c5818705420bbc0ad8357064633821e1c8970712060459b42ff83660ea4445817b112e0f0c17f8469833a2cda17fc57b19e6) (ReplayFast.packedGroup 6 0x44842108ffe85c300c430586090d810abe3e682af07510b1e32a82a5899a013a137c02f09f22152131d0390842455a0e0c03b07f905c605e841d202104a6210914a80e7209461487c680a300bc131403180a200c40ae81288063195c0ee80310c16000c028815f02e218240fa83e50c0e0eac0e08821248210848358073080d05c602883ff02be145c30581dd0006181c30486570ba605c48b7826f006e41ba0b8c1dd040601442e6812902e2182c1f280030062098e27c81c082e3012c0249082825301440af860b03ba000c304901b1fa200dc7ec40518c1607741f280030062080c30386090cae175c2f8825700a2405c80981c10986208492083fd00e704a403981a280a30a2c05e90d722b6070440c91c913924574247905700a205c413182ed0c4e1bc48b092b703f90a2e14580bd084244da145d003083a404a13cc42121a900c60ee860b0c12195c0169103006243ec11b85cd210a00dc0af9060806f132c01b41f785c243d2061cad312de2aba039c12908c207743058607000601cc413923f03a2089c0618181002101ce13c81290cae03340ee86090caa0d1c0c080730aee07dc145840518521762145c5770b9a4c2420241f78aee080c247843f0a5e04ec15290d9203627248ba40738cae04a413c834704061954145807303ed0a2e09482790302118414581dd0c16181c32b82c71182030c54f42c7898e0f6a145c657025209e41a3859508c2080c0ee86090caa04ec2dd87c705162a5446084c711e20d141f4885104af406c05e915e83ef11f42ca848f087e123428183790a0a07dc09d87c7249e139c54a825711810a961a2885084f3195c0ee81290c1207d41a2885104f2400c20e8533202509e605e84210a6644da11bcfef084243ca094c345046e195c06683ed03ba182c30386090caa09e40018129054a0b1c1d484df2432150c18983ab09661a0c185431384fa13f42e6844b26aa1212163d10322de0c4c0fa42a58252077411b86070c12195c15282c7220645bc189c6e126aa45d2163c6570caa181c0ee82370c16000c0948101054a09e423083a907421a0c1cf830b058e0c4a1d0c27d002a002480b80bd22b603ac26a81248627195413e88c101360204099857302fe20344808f73009d0a961d083aa8253182c0ee800304f208dc32b80cd0c0e18242c983e906260eac0fa84750d061a1c1528cfb096600f464a809b025214bc0ac8e8a8967143c16484211fa10c4e304827907d2077411b8657019a181c18986830d0e03ac0678bcb096650ec64a44b3868e11fc5ab4313862643fc373935522d911fe0ce8d588627405c1d580bd06250eae89d83778842405a152cfc90842411213cc237068e0eac32b80cd0406077430586070c12195419f837b04f21a0c3438d5901ae50ec64a8119054909e61f9815d02be0ddc837800304f207d21d5c1dd0c0e195413e87cd22e60e86341804e86f74a8c47843779fba10848464237867e08da16ac34501ad08de11b86550352195c06681dd0c120ddc33282db05aa13ba1bbc2370c12195c0fa86550352165c3268655068a0cca049c71301250d3619981f4846f195432b80cd069a367432a823703510d3632a865707da080c0ee860b069a0ddc001826301d606a4297843e84c704ec80990d704661b642e8826322ba123c82b4377869a195c1f6820303ba182c05e803100063f9c36c826304ca3f2c2479018869b195c0ee8607069a02f480b434d8c0e195c32a81a903ba0c4e004801522e60c4c8ad41dd8c0e195432b8511002a07740d482731b122bec1d6846d086600241439023206e0c4e2dc80eb25460e8216ac3e91b3909ce32a81dd04e606a20eec6570a22182c30386090caa077416a8313116211fc9ae89eb01020d340998575099a331447f87e503ae04047d28377068a0b9a1bbc3a909650d3630383f706270b540ee8657061a182c303836f06261a14647855328762d342898bc1069a067469d434d8cae0c3418981dd0d0a323c303860b0aa64882189c657061a0dbc16a860b0c0e0c4c647855328762d342898bc1033a488469d4313861a0c4c14884f0862710cc7fa42d58cae0c3457281a304e7181c1fb41dd8cae0c3430381dd03460fdc57341dd8cae0c346c683770cae144430586070caa0fdc23f808113d64d7409982d528ee15f4189883709f6060c1a380eb26a6081c05a837b03ba0a441d5827286270d3440391bf20ea0c4c1a282ae86ef195c18686070a32068c4b1837726ba0dca28cc60707ee195c1868d8c8a2b0a1c37986df08663fda288c6550c0e182432b85110a3236ec13e83f70f4e0c3428a8ae68a33195c32a860704fa0fdc3d38519061a1edc8a88d3a8a33195c32a86090c0e144413e87a715f6145695185c307b60a1a288c27d0f4e1bbc57d8dbb0ef64a8c2e181f507b714bc4784287883610cc80440e781ce15ec14340e787b61b6c07387c729010f6e6d48daf26de15ec43c83db02321f4435280ed013a10ac07584a700be14dc22343db87b64dbc3e886a510d615ec43c867b094f03ac0fa805f091e129c20b40e78a2236bc2fa851526de15ec43c80e70d420f6c2bd88790f321f443529111052a0a4c9a98c5c8a2b52146a4451181ce36a2287d06b059244fa280d001086644ba275c421086644f2260c421211512f620d8433202107d60fa913f0842)) (q (ReplayFast.packedGroup 6 0xf3c20140058276024474985a10d8a00142698611077a098401285dd0622469412e80cb082e0d1411f4025804a0984036813b02de0f241a2813b0122098436287090cb214e4998402584c20014860870700da3a4c053813b0c220ef4072816f0b42134c36284690bea1a8c94181cf02a90016053813b0d8a1684048812f00f2024c0b98395004a001401940258d8a168472b865904fe00940cd87350621024e099809302dd01e60b7806d07921b140bc8709025e168472b80a7027602440b9839504fe06d477f894500f106d64a7813a82f3029c09d816f0d8a1684048806d0cf200341e48395000b05e472680050ce6066e1128a8b25d905e677f8af70d46115c4018581050104be0538e930b4202440368365077a1e5c77f8af71c7e518c351862f08ae04bc2c083d282df3a4c021413b814e013c048806d02f2184c09d93530bea010c0ff834b03b21a941d4877101ca06ec10f836f02de163c2b684b104260a3c34490ef22061e1c1e782b882f305e40cd87bf22a1066e03683d282f302440bc84cf01f105e67498449069104ee09d83a9014e024435280ed013a129c309833f0cb2055e07686c526a604dc941834f02ab0974104413b809e029c309832b00da0d249a9882f04e2007c15882c10fee097a060c0ed01d6058c21580af80be111a049c06d077d0246749806d07a60604076806d07a6060404e8073842a0eea036d21d034501968fa80312695016626486a100150126024806d0b3215ec12180c1248e469c04a808b045207ba028c2870755012613581a2806f210440d86f880671c2411d81a8806300cc01881dd0c0e182432a8037009244bc893912b0de2235a024c6550c12181c30581dd006200cc01b804907ee0f84001805122e645bc0cd82c3103e396419a405182ae000c11992bb00b201ca024c1dd0066181c32a827d034645cc05382c6806f077401986070caa43fc01b827d220d00de0ee803121d6181c1fb80330c12182c0ee80030062195c883910303361dec161881f0ac6238425f85ca806700c40ee860b0c12195432b85d3006600dc02485b900ca0142039cd59079a1a0c136840d19c9019695180030f4e005407588a701a2024c9168237062607d418582ed103e0b0c72c832e80a3182c0ee80370092000c2dc80330f821e2432b87a7002a00c430386090caa01cc02883ff062620644668237012201941d040918cd218849a440518cae182430381dd00621e9c00a8037009216e4305800300e60fdc01987c10caa0144049913f0a6606049f880af02b64c9c42883e71daa0242057d13f05ce2142049c5a106f210fc24783650935014601b8049006630a432b86090c0e077401887a7002a16e4305800300e60fdc3e0865515f60604028409185a2392a039c009224e45bc01d885510420c9c1bb913b06f241647d8901680cb1b5c0614051836a1a0c537847f1505012601b86090c0e00c40ee860b0caa195c00183f700920fa41f2825710aa20841938051027608cc64784a5193d01468ad83f5202d012602880330062077432a86570516105402480af28be0e0c381801302a9012632b860903ba095c30580510516105401880490c0e00cc01b83f70f8221446e1936b0726392c154825901223b5492682a080a300dc0ee865700a210fc14540518062195c2e988ef270e059a024c6090c3e00de0d180330caa1f341db80370062077430586070c121954001947723f212a41cf916f05860b840354037806219543e68033076e29cc09980370f4e077430586070c120b748fc800303520a9487f804904620762024d12722de456c94781d906d6087a01bc6550f9a00cc30581dd000600c430486550cae0124797912b06161734844803720d2081c1db85a10f4e00543f882af09fa135424387a48093182c0ee83e500ca000c32b860900e6406c0fa85cd21220124028910280e7182c0ee800310aa2084920860b03ba000c03286550352195c01885f1055e12fc027868303810196019860b03ba168401886070c12195432b85d322de0abc45383ab0fe201942e68319261d00ce30381dd006601cc1e38031224e182c001860922de0b0c01d884f10a901ce32a87c6806719543e381790c0e195430481dd0f8a0fdc305803107220e3c0198235183603b4019c6550c0e182c01880930cae07743e2860907ee05e41c68033071e0e441ae85b9000601cc3d3801500224d4c075844d06f20a7c153c6e1046d05e6303860b006219540ee87c50c121f1c9ca83f702f2000c03985d50ba60f6c1ec80330766155c14f86a907de318a14fd175058644a211ac7c70006412482182c30d8200ca049c6550c12181c3058031012608d41fb829f07b600ca14fc60b03ba000c30486570586095a11ac6550f89024e01881dd0cae0fa2019c7c705e200ca039c03103ba182c30386090caa195c14f80731a0a1f1c1c682e3054e19940d4800307ee44ac8968d89019a0fb404940738caa06a432b87a7002a00c40ee8607046a16e41fb8f2f1b12033418583790b9a01cc82a84130a662f2a11ac6550062077430482b50352165411a833322550fa689280bd1ffd0a7e32a86090c0e182c0ee803100060f6c68282c32206066c11983cb053d0f6e9b591b70f8d0e86275901884f309e47f3419b807607440cd8855220608cc8b7431380060f940fa88550617) (q (ReplayFast.packedGroup 6 0x14043804d00a603643314053800a1f3411281a300ee021c3b681e1009a06e4002818b0266001413e81a9044a068c1b980e105761a14049913321c6103c005812105e60d7a026c0db034601dc043876d08c2001413e81a9044a014c22180d90f9a0dcc0708685206e01348a940d9800a036206dc2170345036649383e0810f01dc30580f3034501de3058005034601dc04383e10f8a0edc1ec838d0662076a043c077000a068c3e69353064101de305800504fa06a406487cd06de01dc13882990d06265a03bc0c906de00140d187cd04fa06a4112945700ee0754087839b2466021c899407786de00143e6827d0352089403c804f00ee15c4341821f21c644541498265065a0c3c40980d88193001494491f8811707dc20e80bd1fd9021e341837280e7001476c405791764e32029c0ed013e2e82012c2eb04110016012800500a609dc03c405381163a4c0398025009e015c2ba838b02da01e43b881a3044a0394029824906de061c1d181d901b6043403582a30232241c33e935b051a1a9c09b817f100a203440089010422084c85a821f075211645049323019205ac0434137937a068a08cc57502da1dc440391bf09b608b40eb410d804a01e402b807306de0924029804f0aea0e2c0d1838d068646d41b089af131604341a5838705c9036e012807900ae01cc1b7824900a6013c2ba838b0346040408c838d068646d41b082e50e464a8c06d894713160d2a08cc22501ca068c0358105037604640f2834a82330a8c2ba838b01b60b144044087896e14ac9124073804a013c02b8575071605b403c8771044a03940298249030e0e8c0ec80870d1251e44c288ff06961f940eb810100e601ac40b81bb0a56141c1304073830e07641c6948d0686087c109824080af04cc01280790fea061c02981a32412013c12481d906de2614039834a804b022c133808b004a1e9c9074025800a08940d19353043e0e140c38119026601ac012804f06de0a140ec4025804a022c1d881a326a600140c3833d25460f641ac89470026051c0a082b700ae119c8e881db1e3e14e2012c9ed00490466045833b04c10016002816e8117010c002c1a3014e001401ad3530345001609b8053000a04cc11283be800b087c24c81a3000a4c6c08c854101d606241ac8095011615fc0ab8035288a073a01ac1a3000a057402d8027096e00d20abc1a3000a064c08c855d0a82098407583c70736085c4db90eb02c23fac295805b084e055c47890e883270f1c0d181930891073e951844e827b0f0c0754137878e1e2426c87c900f2068c09b819d0266253c0e7813d0796068c03c894f039e0a5c19f8260839f068c0c9c0ed01d6051c06581e2823b073c85a40838ae206a413e821a80f3068c05387c909b2064c04181a900f20474350839f0086445414a81d8823b068c0d480a7023a27b40fd832b0736262c1749053024e1c0c20141fb8346079405381cd26a6049a0e6d0f1068a04f203cc0830346029c1128079036717d40f0408384c2136402781a3014e08a4041873f06de0764a3c88f5237604dc33e8052826f089407240838346029c3e481930b3608a409b84d90106010a09bc1a30d9207eca3a4083912a068c0538083026e1c3433786a30c1e03a420a84dc8107020c29581fc8107068c05381fd015217348588083068a087c1d486a5027a0a3c21b82f68107068c054841503fa06cc28082070736020c0e6898b13f2009c2c1845d09e908a61eb81a2832713643e4828d0ece064c36d917d207610cc1b494272975064e14681a30f9213643b3911f014e08f40c986a1073e002a0c9c1a9051a1d9c88f917d03261bdc139918e83270a343b3911f03521ba4379819311b2002a112c9630345088e20d8fd6842b0174020c207041a0104a4e41ff840e09820f7c963155d07ae19e87c683bb0c3457d411f819a2b9205dc0250a5e166c0a7864d2846474408f86a5017613b40e0c3ad04ad02ee35284ed04ae0246219902680f309f43e5823d085d0096012833d038214ac0a78267276e1a941d4830709fa07d2012c1c10d2213643e4852b029e139417680250672057c35283a920f6426405d9038804b070434884d90f9206cc0a781a3004a01e408f941506ca03ac09280a880f31a443e484d90a560a5c13d813c804b070434887c909b214ac27e8091038213f434887c909b2068c295841900f200941a941c183820c2419e833f12420b7c0f041c18382053c0b390b306720cf419f81a3014e136409e8043047a235415841c1829e07043588167067a1f220e0c1c102cd06d6331833f006206d20e7c8db03ad070619e81a30f9a00143e441b5831607ac32d419b80ca1c1c11184a28317198c01888f6815312f4054417982aa3a4c580415583461e240aa8afb0f8605e492983430b8614bc299815f04d21d9c42886a520f22aec0828aec82f3055457d84d7034505561c58ae50ae61a0c3d489cf11ea46ec0aa841f02f22b942b9838b0f521a0c20f86b5150105e63d48af51c8205e20aac1550d5205e62298a8082ab1aa43538ae507161ea44e788f5237646f43c4867d0e7e05541348aaf07f62a420aac67d0e7e068c297815502560c0405a91e082ab52540d1413b897a450a097c5ed0062198a049c18b0391024635283a904c501e6237912280db1c246c440338b9a0c6418340258796) (ReplayFast.packedGroup 6 0xc92092c2fd071e00bc0f6806b0cf21e9c00a890b001a04943f884170412083400d824707aa0d02092c679001a049424381e9244e09740e541ed83da0a0c0f9c02f0c62046a0f8c5e9054107b63838282832b065415041e98d364b1433841e58e0e078645d802e83bf1c1c47b411b85160eb4145811b083640120e9c0a70069066e2109024829f452405e900a829347342f2411b88660a2a087c1810541034608f8404803b131400e40bb80fa1024068407d81a218c405b80bb005e05241698661068a01a4087807902d2059c2a5809b0e0a046c28480a101c2066c03e829b09720f1412d4149806206cc0e940d181a202dc0c3850b00f2053c0a486650062026c22383808293034405b81870a1618bc0a49473088e19820a4c1b3016e03440c3850d0292056410b82a0829f02dc0a78187271107760ee802f0aaa22f20eec0d1005e062c48641c18d4a222c048c257038202420ecc0b700f2043c03081d903b702dc14141d98e0e181c45d8e1f0cb5075e1b8811283ab0aac6a041d385be1af20e8cb79033a2c7a002c4d70009073e250800481cf039c00240d581aa00120e6c6bb000907261d7800480430084002407180e20012034c069000906fe1158004837b0fdc00241bba7020012011c023000906e63998004836715ac00241a9895e00120d1c4d10009064e24f8004822304440024189885200120c3c47100090616208800483071764002417d866e00120b7c64d000905ae3be800482af19ec00241518a7600120a3c527000905063498004826f2ccc002413583be0012099cebb000904c630f8004824f108c0024121a786001208ec2d70009046693e8004822f4dbc002410fa8460012086d253000903e6827800481e714fc00240e5a5b60012071d453000903868f0800481bb0f8c00240dba472001206cd213000903462c98004819316dc00240b98a66001205bc52f000902b62ca8004814f15dc002409d8a6e001204dc7bd0009024e2cb8004811b166400240878f860012041c7c1000901e62e1800480ef170400240738b7a0012035c5b90009019e2bd800480c315e4002405da57e001202cc005002e16542bc80d103e2194a029c053203a10c48174053887210d2027cdc10e9634ca026c00508ae165491c83f72706326420080dc808b09a402c403789d205ea00bc005002a1e9c00b4035a4b60012019c8e70009007e0ee8ae4803b00ec9e94005803e068c2fa8033003a001413e81a9006a061c1cf86a10f9a44548ca86e5231900d60d180a7000a1a841cf803304fa014c0028033003a06a411e81270d2a1b5c03c4033803e001401991b5022e0edc055885a8067001400f81a32412061c350839f0fea09f435283a9233206f43e2401f826608941d2801f030e0074002827d0352068c02781d900660cf49a9821f057606e41078260806700cc1a180d904c100ce11280e504920e9c002827d030e07640d4804f10ca23d41c5877100d60a8c2208801043e084400281a3016e1f1406886d72645007e0998225087900760028035003a18cc01781e9003d00be33180310cb5007e01a801d0c6600bc1339497067a007c0fc8ddb0036003c0be401f806a068c0179497067a0ec41ec8267000a00740e981ed003e00b407580ed026202040198535009e0ea4352805d21de3fe401b90f6803f087c0c3801e805f00140d4802f030e049a017c01d000a1f340e9827d03520b2c7fd802f29761fac908923f000a18141fc81d108c2089c1904035803a001431980830062196c0d18035008a1f141db91b504062fc4026935324590176099800504fa09d408e404d8036003c030817c808b068c01a801d22a2054201ac079006a01dc90f4035809a00740418201030e18cc32080050352068c858922d024e0114030805d005a01cc09980f9056a1f3400281a9024e09f41908ffb21f2421c230802f00ce00d43f587ed247e22040df847b04a1013600e80830402080c018818700f218cc002827d03521674026865b0f9a42c491681270a620af47fd90f1008a01840169431087609bc88e4083803a3cd41f54073800a09f40d180e3013a0e7c35080538f9a4452026c0050f9a014a021c3b123724eda01ac225030604d41ad401d809a094c00e401f800a06a414881d8803b00d4026832b000a09f40d4822500ee00741908127003e01cc09980e10aea1a141ef804280e717d40d1401f8656001413e822503460a641b9855d039900760268077006a0cac002827d035208940d1801d053208e41b992330399007602680350656007433c801f0266010c2ba800504fa06a411283df0526024a00fc60703460e5c04d801f00e500760d1801d072e026c12a801f845e061200ec32b03465124099800503520894043801f003a024c1498082810f04cc002827d0352068c0e482cd062d01de00287cc80a70f04046404d809a181c029820700ee021c0568005080202e2056c1a300a6081c056804c8173001476086d5104619cc0f9854f00f1021e0d18053040e013404380ad849a03b2043c077000a06a402686a10346014c10381b904fa0894076809d02660dcc07082bb012501de0d18053040e013406c82ea80a701340d180530f1603b2029c04d0c0e001411281a300a601dc0d986a080ef08940f08073800a068c05c821d0159014e0648073009b07fc0d180772892)))) (q (q (ReplayFast.packedGroup 6 0x21c04d938f008e4abc07e803d007e0c6c831885103e9039e09080650269037621984312061035622b80ad12f204d2067c0e715e9033606684c11fb10336219822281973f44210906a817b04d40998043034a0c7a055cf3b248a0d0c0a4407580ea2c02052c0ad0925027e00f9168808703a427f809f0fe2138c548896302ba073c02186bc813f02e407491ad09ee13fc3f884e3014a014c54880ad08d603ac00b848d06da01ac3ce407594da055457f406f817a08da01dc7670075015607580e9027a123c007870880a3027407580b70cc603a402f848f082e037445d863b00a213bc029403b86da014a01cc0f302be21ac03080eb013a005c05b80e90fe2017c24682090c56014c1b683390047035c6104007816e0bfa000c001037a027405b80b90002001c0748039013a02dc05c8001000e10cc20d806f01da02f43798d8900aa057c7e7803b019600fc102810305b23d1c33080cf03ea0ce431684cb0046116a01dc05502be027420d8001016e02e40038039086602ac647942500760d140db906280ab00e404e841b000202dc05c800700de02f43798d89021a10cc02a8ffc80df02740044055879634ea01cc09d000211b4004400788620dec3f892a3037a4a7c20b87090476177c2e98d89044201d423680cd21ba001c8c44001813a10c42198017016e19e4006806f08c2018407680eb00020dec3f8805f253e105c2468ff31fd20ba481686150c76099407d86e900a6049410582fb00aa079c43e400181da01bc230809d0866106c06a81f500023f3c01c8407099621b43fe809f02ba3f5c0788109056a0b241a78fe0813f3f3c07580ed08c205847fe805b0e8a03bc1744001813a03a403780ed0132023c04f80eb0866106c000815f1ffa04a40868350825310cc20d80bd07963f5c07486070242077c38380cf036a0bd468940d581d201bc076809f0172255c090406f813a003c05b80eb00de0dec02f8417078622ea037c09d01d2078404e800f01d201b63808192807703ac04e8051001211b401d80e9091e06f4036403b813a0024236805101aa10cc20d80b700760dec09d81890376362469d810d00de057c7e7406f8d4a01bc0fa410780ce01da01dc09d01d600ec05b843e80770274028841b017a019400485fd086611b48058107010e1a940fa888b07963ff4094814d01563f8417c803b1192232c92087dd07fa0714394831527d2328a094c65109d9041e0768009031600bc6c480cf0c2a18cca5893e901323f940fa949d03561c4c055876e817b106c2198fec80a3014411d80eb091e03a2028c09d0db603dc017863102090026028800908ee1272019c06700c2131a004c1bd0066002405380bd202e0eb4811806b202e0eb481185cd1fba18c40838fcd091e1c2c0174107816a063c9848bcb019a03ac57240bd806600240338547037a02b431883ff017a10cc8ad85cd00d645cc05b843f06f625e40179309095a1b1453081a702f22a0a019cdf908663db2004c0350b9a00241bc80331fba3f34984818f01d62a02019c009006a0de401984330b9a145c0de80ad0c620ffc98484ad005e021c05b816f01d600a423240b381664fb207ec2db019f10cc1b340cb8c1603a2055cfed201208cc7f0407d850601f40f940918c6200ba03ec28300f2021c08d837b03a602ac0d9807d05be02440e08037912e067401b40ab80f2074c043807d0d49022e04580ab001e032a055c0cf0155032e1f986e1019503de316802e819f1b9c065c14f083a066a055c171025240a203ac46d0862442a009c0eb0192031403a80f70026124c2aa80b900d6003c07680e9020a062c33181e50d6e02ac70b80b0802701d4067806b0f4e0054009848d02e600340eb800d15a20d1c255401381ee01d406280cb0c5603f400984730157032403580ab23aa469a07ec06b0f4e00542ac80cb091202e422f40f780ea031406580ed007a009c08580b080eb0314065806b001e1e9c00a807503d2009c07e80f7091a03a40178105017226342f2834c820b14541d080510a2a0a9a07ec0cb019e07a408380c5004e003c03a80c900d61e9c00a80b7017205840e181050aa607ac11d80e90fe2123431580fd00a61e9419484ee83d70324331812f24421f1a082c105040a198a082c0ed04960914a12806b001e1e9c00a823b01d21fc424680fd06ea0f545b18d9d020a341459686bc83d3004c4c44107819601d4062806b001e1e9c00a8001004e03ec24680e9005e198c3198051020e079428a82370dc20e820f2c8dd03ea1384199400f8396003c0f688bb03ca124407441cb8cf2003404d8707010e003c0f6806b0f4e00540ec80b902b6057407484910fe246b42719283041a13dc0298899091a0db40758194808f00a40ca8268801f003c02381d90e0e00a404d8087032a00663b38018832b3aac150404783da02e400781d90e0e021c064806b0f4e00540ca87f12546105c94185e5284a03b40758989012e093c126808904121d5c0234195801e1c1c07441259fb210c47ed404781aa3082007c1ed001e032447480e90c0e1a6a007c8bb001d00661348052801f1a840f680c9008e049405b8181082e0064007805f032904960f6806b0cf21e9c00a8124808f07b403586790f4e00540238125801a03ac0658398808f07b405b812505fa020c0178af50fe21d8c029804703d6) (q (ReplayFast.packedGroup 6 0x27400180ad092603dc0744007800205740ad809d017202dc00280030b9a1fc4248846b09c6179454780a301ba2132000c09d0006001c33181b5005e03dc0c580310122177c31981350012000445d806f0442041407e80cd04f20e8413288c68013027405c8007000603dc0488135000a0604004932701a1002604e8007000602440c580fd000a02dc023400781d2027405b800500320024056809d016e1fc4002800301da11e495180eb082e4a7c06288bb002608ec083800706061af2004c09d0006001423e80b9016e00340d4800b00a60024030809d000a02dc91b81bd0fe211e42fa808f25461af41818024801b00140ba817302ee26bc1504009808e0d54004400b8c56006ca434009821e0016002809d0172002c0ba87812732051409f80170f4e01ac00a8323000a002c3c08021013a005c00180b9001a0ed40a2813f00663aac008806b0f4e005400f800f0012047457a80e901fa07ac013401f811a05d422b855f09ee117c9908134802f00a41f04011876a023409785e901d1002e0148021000a027405c80030016024c04192f11a3a1a94428838f00ee018400f86a1099245ba005c021001600d40108017001a001404e80330006013400f8010806b242c548400b80660014010800b0c82027403d8a90801700cc0028767004209a4006809d0172000c01a918b00163e7c7ce809f015a06a422b81a101b5002e002809d006610fc073800a806b00cc0028767004209a404e8003006a00bc31881330017001405c809d000600bc2f286630042007c45d800b099237444289178806b00cc3b3802104d245a4010800d000a0274001801f02fa06f2014c34715220086002809d0066000c0108347067a014433181b900750086002809d001a00cc00183e10106008403d844d01aa004a010c021000a0274001866300860582010c3e1001a001404e80330006056c07580210cc600a465e81a5026a004a014c3e101064d0c01d4021800a03ac0ad809d000200cc1e3800300f610fc0178123019a185431980b304f1005e00280330006019c0148117023203e41c88879021648240af81e3276e014410a80ea801b0014006811902be0632006c03d000a027400b8039006a0ecc05c8033000646d40de8679001a06a406f82190042125a01ed3b7000a0274019803d007e0cf401a83b306b20ee405e403f8d2a00f61d98005013a000c017866301ee18cc8f6949a807300d4002809d1412006c02c4035a6a6050403a401198361a8400884c9208d009e2778681009d00161418027006a00cc01c834700ba001410b800301ee022c57d40398006009c8e340358006111c0c540278066000c0b580270d9e1d9c233816902ce0c741c4922304ce0102013c035004e00cc0024027824e061403c86310066000c1a18347067a1d3c0559361037600e4247920b01d617fc01340398262049c03c87a70066000c1b6840b060a102c0d640358c62000c017403383b6000c4f680b703b9009e04381270089001604e81a3005201740938074800700140788af512c6000c07881c9019e1112002c003013a00d4001809d0066001407581a300720ce408b80b500f21e9c0c380ed056603940e480f100c24d4c4b1812d012e111c02f8027131a118c095803d11ea46f48dd8055051100f601f80330072000c04e806103460ce408b807926a6258c096839301da025c0e480e5056600f42b0800501d61e9c0ac82bf0eae1c8c71781d0807f000c019809d00c2068c01c8339022e01e49a98963025a03ac05a87a701ca07246ac803f0e4603fc095806511ea42d42454065a37a46ec5cf80558b1e064201fc003039200cc0d18039067203c404e80e5022a356415980ed00f201849a9803d0ac203ac08b8081016a1e9c0968b41007e241c4088b9f0cfa3b8c68b403f8716201c8df817f198a0404177403d80c2152c19c8117007e02c406383c5059d00e60028003039203c401c8067004500e60ab8002800b0014001403380062a44002c659013a0a0a001c0030236000c078800500f210fc03280e0800b0a0c001c00301da03c4001802901722bb400280330312036408f4033958a29b40b6856f15ea12c428b87a7010e026c03580c915fe2b4c580819f01a616341508907121246fc24a87e11f7211442798679090204ac2418153032d00160788029000a0652001c0330072039c02a80fb0172000c04381cd10b613b2001c05501f602e40198039007a01bc075800101e201b41e883cb0152048c04d81cb00ca00240af83a10bf6032c3348071284a045c04a949d02f60b24001407182ba033403780010172109416a833908aa3cd407e827904ca10b2036c0fb01720ab202ac0fb006600e402a81f500de02e435281b701e60d1409183cb05590156019803901cd00f60788029007200cc07d80b901ce00440368055007e154c01e814702a2069c0544055a55e01c201cc03301e20dec4788029098e03bc9c1403381e203a43f8801701f602e401980eb027a0154062805f010e01ac0648099037a251c20b808902ee177c0d484f702c200e40d883030f1500ce07480fb01e2006404381cd015a01dc46f8033253d006601482a11d5617a400c40fb823603c403e802900ba01f426388f1050503ce1a1810c81e302dc09b81b305be27b403e82a081df1a640de406d801e01b201ec0290022) (ReplayFast.packedGroup 4 0x403e80ed000e058c0058101018201e43d38081000a035c004867902ae15842128d5909761dfa004c00b000201f400380c101ae085c0b1822f01d600143528425088e18c4247800923a23082004d353000a000c6aa825d0011002e0008e1f00f9001e000807d056603ac10b80ed000a000c1be806300b6001c0b281bf03b2050c0d980bb014204e419886a50016222c0899033218645fc86f907300961814015400b8d4a00dc00080050006002c0ce8357165645fc83984c503aa0a54888400b8002000c5e583e722fe13148394007800201e40c28003000e002c92293650c620292005c001042e002c19c8117000e01f407680eb06fa001400180e300c2258c02b86af20c6111c30580848017001c000821701da00141a4814b0045001e000821700c601f407680eb06fa02040028003068a0814003809300e6044422386a5084a158416a848f1ab24d4c65c8d55125a002c006802d20ca0074884400d8dd20032005d077230a007486440098012002c006c3e521b245d4a14901a80171bcc37491908013440c25a9116800f0004002800303050006000815d013a02dc00180070016002407b809101ce004a005c003013a001c00287c70302002c07b818b14f20a82005c0050302000c04e80070f8e07c40744009817e010a003c189000e))) (q (ReplayFast.packedGroup 3 0x24043f388ff0fca23d48dd85710f6e0dfc0248eab0cce29c45598293130649bc0088aa306560e4c0078a01028a071c000890501ea0d8c080898d26fe01fa000c001002500560018007001200340cc8afb15ca0fc448087e70f6e0dfc7558001078e30a456281ef0186417c9378abb0656004e14e8168801702b400540118006001c57d800915ca0fc448087e711ea46ec2b887b70d0600341ce81af07ba2af4195866700d22bd2006c00d000e29b4003819d1501003e0008166801b001c0c0400b800201ca004c00100b9001e0008283000200140018007014e038a003c00100fa0acc075800702c60024057898c8013) (q (ReplayFast.packedGroup 1 0x2bb4001800715f6002457283f111ea46ec3db800d1d562bd40cc801500022b247208aa48003000c00380ad001200340cc8af50016151c57d8ae507e2) (ReplayFast.packedGroup 0 0x5000e2b4c0038aff000e003400580a705be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35792 : (runProg 6 (evenMask 217) (s35792,get4 s35792 0) p35792).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h34 h60 h68 h76 h80 h88 h98 h103 h104 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s35792 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3427,(R Z6838 u68 68),(R u1 Z3 1)⟩,⟨Z1019,(R Z4546 u126 126),Z1019,Z1019⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z5335 u20 20),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 (R u34 Z2530 34) 49),(R Z6020 u68 68),(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨Z247,Z3691,Z7323,Z247⟩,⟨Z1193,(R (R (R Z4781 u8 8) u60 60) u124 124),Z1193,Z1193⟩,⟨(R Z1974 u104 104),Z5464,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2743,Z6230,Z2743,Z2743⟩⟩,⟨⟨Z459,Z3879,(R (R Z7663 u88 88) u104 104),Z459⟩,⟨Z1384,(R (R (R Z4902 u8 8) u60 60) u124 124),Z1384,Z1384⟩,⟨Z2225,(R (R Z5644 u60 60) u124 124),Z2225,Z2225⟩,⟨Z2867,Z6448,Z2867,Z2867⟩⟩,⟨⟨Z714,(R Z4256 u20 20),Z7825,Z714⟩,⟨(R u29 Z1505 29),Z5215,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),(R (R Z5804 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3180,Z6632,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R Z6863 u68 68),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),(R (R Z4610 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u34 Z1822 34),(R (R (R Z5370 u20 20) u60 60) u124 124),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u49 Z2587 49),Z6066,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z290,Z3756,(R (R Z7504 u88 88) u104 104),Z290⟩,⟨Z1254,(R (R Z4811 u8 8) u126 126),Z1254,Z1254⟩,⟨Z2042,Z5505,Z2042,Z2042⟩,⟨(R Z2784 u126 126),Z6286,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z502,(R Z4013 u8 8),(R Z7697 u104 104),Z502⟩,⟨Z1408,Z5091,Z1408,Z1408⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z5677 u60 60) u124 124),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2942,(R Z6484 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z787 16),Z4326,Z7851,(R u16 Z787 16)⟩,⟨(R u29 Z1556 29),Z5248,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R (R Z5850 u60 60) u124 124) u126 126),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3260,Z6670,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3550,(R (R Z6974 u88 88) u104 104),(R u65 Z69 65)⟩,⟨Z1120,(R Z4702 u126 126),Z1120,Z1120⟩,⟨Z1838,(R Z5399 u20 20),Z1838,Z1838⟩,⟨Z2628,Z6106,Z2628,Z2628⟩⟩,⟨⟨Z328,Z3800,(R Z7545 u104 104),Z328⟩,⟨Z1321,(R Z4840 u8 8),Z1321,Z1321⟩,⟨(R u34 Z2145 34),(R (R Z5548 u60 60) u124 124),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u103 Z2819 103),Z6378,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u76 Z541 76),Z4136,(R Z7774 u104 104),(R u76 Z541 76)⟩,⟨Z1450,(R (R Z5145 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u45 Z2312 45),Z5734,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3011,Z6528,Z3011,Z3011⟩⟩,⟨⟨(R Z906 u20 20),Z4378,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1594 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z5872 u60 60) u124 124) u126 126),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3300,Z6700,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,(R (R Z7230 u88 88) u104 104),(R u65 Z128 65)⟩,⟨Z1152,(R Z4751 u8 8),Z1152,Z1152⟩,⟨Z1924,Z5427,Z1924,Z1924⟩,⟨(R Z2678 u124 124),Z6178,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z347,Z3847,Z7625,Z347⟩,⟨Z1354,(R Z4870 u8 8),Z1354,Z1354⟩,⟨(R Z2187 u98 98),(R (R Z5595 u60 60) u124 124),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2844,Z6416,Z2844,Z2844⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z4210,(R Z7801 u104 104),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R u93 Z1489 93),(R Z5185 u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R (R Z5758 u60 60) u124 124),Z2329,Z2329⟩,⟨Z3045,Z6600,Z3045,Z3045⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4460 u60 60) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5310 u60 60) u124 124) u126 126),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),(R (R Z5984 u68 68) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3333,(R Z6797 u68 68),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3455,(R Z6851 u68 68),(R u1 Z9 1)⟩,⟨(R (R Z1038 u68 68) u88 88),Z4553,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u103 Z1796 103),(R Z5343 u20 20),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2550 113),(R Z6028 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3718,(R Z7345 u104 104),(R Z270 u8 8)⟩,⟨(R Z1198 u88 88),(R (R Z4787 u8 8) u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2016 103),Z5475,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2754,Z6244,Z2754,Z2754⟩⟩,⟨⟨(R Z483 u12 12),Z3883,(R Z7670 u88 88),(R Z483 u12 12)⟩,⟨Z1391,Z5064,Z1391,Z1391⟩,⟨Z2235,(R (R (R Z5650 u60 60) u124 124) u126 126),Z2235,Z2235⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6460 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4277 u20 20),Z7833,(R Z720 u80 80)⟩,⟨(R u29 Z1509 29),(R Z5220 u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2385 45),(R (R Z5811 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,Z6640,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3501,(R Z6868 u68 68),Z35⟩,⟨Z1096,Z4618,Z1096,Z1096⟩,⟨Z1826,(R Z5376 u20 20),Z1826,Z1826⟩,⟨(R u49 Z2591 49),Z6074,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z294,Z3763,(R Z7508 u88 88),Z294⟩,⟨(R u93 Z1286 93),(R Z4817 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5518 u60 60) u124 124),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2796,Z6352,Z2796,Z2796⟩⟩,⟨⟨Z510,(R Z4030 u8 8),(R Z7708 u104 104),Z510⟩,⟨Z1412,Z5098,Z1412,Z1412⟩,⟨Z2270,Z5697,Z2270,Z2270⟩,⟨Z2965,(R Z6492 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4334,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),Z5259,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u16 Z2442 16),(R (R Z5857 u60 60) u124 124),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3266,Z6677,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R Z7013 u104 104),(R u1 Z90 1)⟩,⟨Z1131,(R (R Z4712 u60 60) u124 124),Z1131,Z1131⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z5405 u20 20) u60 60) u124 124),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6124 u88 88),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z332,Z3816,Z7561,Z332⟩,⟨Z1327,(R Z4848 u8 8),Z1327,Z1327⟩,⟨(R u34 Z2154 34),Z5568,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u103 Z2823 103),Z6386,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u76 Z545 76),Z4172,Z7778,(R u76 Z545 76)⟩,⟨(R Z1461 u124 124),Z5160,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2316 109),(R (R Z5740 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3017,(R Z6572 u104 104),Z3017,Z3017⟩⟩,⟨⟨Z921,Z4388,Z921,Z921⟩,⟨(R u16 Z1618 16),Z5294,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2491 49),(R Z5954 u68 68),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z6723 u68 68) u104 104),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3633,(R Z7240 u104 104),(R (R Z163 u8 8) u12 12)⟩,⟨Z1158,(R Z4759 u8 8),Z1158,Z1158⟩,⟨(R u34 Z1931 34),Z5439,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u49 Z2682 49),(R Z6186 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3853,(R Z7634 u88 88),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1358,(R Z4875 u8 8),Z1358,Z1358⟩,⟨Z2198,(R (R Z5605 u60 60) u124 124),Z2198,Z2198⟩,⟨Z2850,Z6424,Z2850,Z2850⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u80 80),Z4232,(R Z7806 u104 104),(R (R u76 (R Z617 u68 68) 76) u80 80)⟩,⟨(R u93 Z1493 93),(R (R (R Z5190 u60 60) u124 124) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3049 u124 124),(R Z6608 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z967,Z4500,Z967,Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5314 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),(R Z5996 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3351,(R Z6812 u68 68),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R Z6855 u68 68),(R u65 Z20 65)⟩,⟨Z1042,Z4568,Z1042,Z1042⟩,⟨Z1800,(R (R (R Z5349 u20 20) u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2557 113),Z6038,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z281,Z3729,(R Z7374 u104 104),Z281⟩,⟨Z1205,(R (R (R (R Z4796 u8 8) u20 20) u60 60) u124 124),Z1205,Z1205⟩,⟨(R u103 Z2023 103),Z5480,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2763,Z6258,Z2763,Z2763⟩⟩,⟨⟨Z491,(R Z3982 u8 8),(R Z7679 u88 88),Z491⟩,⟨Z1396,(R (R Z5070 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2239,Z5658,Z2239,Z2239⟩,⟨Z2893,(R Z6468 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z750,(R Z4294 u20 20),Z7843,Z750⟩,⟨(R u93 Z1529 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2398 45),(R Z5816 u126 126),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3234,Z6654,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3528,(R Z6873 u68 68),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1107,(R (R Z4664 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u34 Z1830 34),(R (R Z5380 u20 20) u126 126),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2604 113),Z6084,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z298,Z3773,(R Z7514 u104 104),Z298⟩,⟨(R u93 Z1299 93),(R (R Z4824 u8 8) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),Z5528,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2809,Z6366,Z2809,Z2809⟩⟩,⟨⟨Z529,(R (R (R Z4038 u8 8) u60 60) u124 124),Z7725,Z529⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z5112 u60 60) u124 124),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u76 Z2277 76),(R (R Z5702 u60 60) u124 124),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z2992,(R Z6504 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4356,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z5264,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u16 Z2454 16),(R (R Z5861 u60 60) u124 124),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3273,Z6682,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3585,(R Z7083 u88 88),(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),Z4720,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1871,(R (R (R Z5412 u20 20) u60 60) u124 124),Z1871,Z1871⟩,⟨Z2661,Z6146,Z2661,Z2661⟩⟩,⟨⟨(R u103 Z336 103),Z3821,(R Z7575 u88 88),(R u103 Z336 103)⟩,⟨Z1341,(R Z4855 u8 8),Z1341,Z1341⟩,⟨Z2166,(R (R Z5574 u60 60) u124 124),Z2166,Z2166⟩,⟨(R u103 Z2830 103),Z6394,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z554,(R (R Z4180 u60 60) u124 124),Z7789,Z554⟩,⟨(R u29 Z1474 29),Z5173,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),(R Z5745 u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3021 u60 60),Z6582,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z926,(R (R Z4410 u60 60) u124 124),Z926,Z926⟩,⟨(R u16 Z1626 16),(R (R Z5300 u60 60) u124 124),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R Z5962 u68 68),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3318,(R (R Z6756 u68 68) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3641,(R Z7271 u104 104),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1167,(R Z4767 u8 8),Z1167,Z1167⟩,⟨Z1940,Z5449,Z1940,Z1940⟩,⟨(R u113 Z2713 113),(R Z6202 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,(R Z7642 u88 88),(R u1 Z408 1)⟩,⟨Z1368,(R Z4888 u8 8),Z1368,Z1368⟩,⟨Z2211,Z5621,Z2211,Z2211⟩,⟨Z2855,Z6432,Z2855,Z2855⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4242 u60 60) u124 124),(R Z7810 u104 104),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1497 93),(R Z5199 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z5785,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6616 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z980,Z4520,Z980,Z980⟩,⟨(R u34 Z1729 34),(R Z5320 u20 20),(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨Z2522,(R Z6004 u68 68),Z2522,Z2522⟩,⟨Z3357,(R (R Z6822 u68 68) u88 88),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R (R Z6859 u68 68) u104 104),(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),Z4588,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,(R Z5363 u20 20),Z1818,Z1818⟩,⟨(R u49 Z2577 49),Z6052,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z286,Z3737,Z7396,Z286⟩,⟨(R Z1223 u20 20),(R Z4804 u8 8),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5499,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2776,Z6272,Z2776,Z2776⟩⟩,⟨⟨(R u76 Z498 76),(R Z4004 u8 8),(R Z7683 u88 88),(R u76 Z498 76)⟩,⟨Z1403,(R Z5083 u20 20),Z1403,Z1403⟩,⟨Z2243,Z5666,Z2243,Z2243⟩,⟨(R u113 Z2928 113),(R Z6476 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4308 u20 20) u126 126),Z7847,(R Z774 u80 80)⟩,⟨(R Z1552 u126 126),Z5243,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2412 109),(R (R Z5844 u60 60) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3245,Z6662,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3540,(R Z6882 u68 68),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1116,Z4694,Z1116,Z1116⟩,⟨(R u34 Z1834 34),(R (R (R Z5387 u20 20) u60 60) u124 124),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2614 113),Z6092,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3794,(R Z7541 u104 104),(R Z321 u8 8)⟩,⟨Z1310,(R Z4831 u8 8),Z1310,Z1310⟩,⟨(R u109 Z2121 109),(R (R Z5539 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2813 u39 39),(R Z6371 u104 104),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z534 u12 12),(R Z4048 u8 8),(R Z7770 u104 104),(R Z534 u12 12)⟩,⟨(R u76 Z1442 76),(R Z5125 u126 126),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2289 u124 124),Z5720,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z2996 u124 124),Z6514,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z883,(R Z4364 u126 126),Z883,Z883⟩,⟨(R u93 Z1590 93),Z5278,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2473,(R (R Z5867 u60 60) u124 124),Z2473,Z2473⟩,⟨Z3280,Z6690,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3594,(R Z7147 u104 104),(R u1 Z104 1)⟩,⟨Z1146,(R (R Z4726 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u109 Z1906 109),(R (R (R Z5416 u20 20) u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2673,Z6156,Z2673,Z2673⟩⟩,⟨⟨Z343,Z3826,(R Z7609 u104 104),Z343⟩,⟨Z1348,(R Z4859 u8 8),Z1348,Z1348⟩,⟨(R Z2183 u98 98),(R (R Z5581 u60 60) u124 124),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2835,(R Z6402 u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u76 Z594 76),Z4196,(R Z7797 u104 104),(R u76 Z594 76)⟩,⟨(R u93 Z1485 93),Z5179,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),(R (R (R Z5750 u60 60) u124 124) u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3041,Z6590,Z3041,Z3041⟩⟩,⟨⟨Z933,Z4428,Z933,Z933⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5305 u126 126),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),(R Z5976 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3325,(R (R Z6771 u68 68) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3675,Z7290,(R u65 Z226 65)⟩,⟨Z1187,(R Z4774 u8 8),Z1187,Z1187⟩,⟨Z1970,Z5459,Z1970,Z1970⟩,⟨Z2734,Z6214,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R Z7659 u88 88),(R u65 Z446 65)⟩,⟨Z1377,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1377,Z1377⟩,⟨Z2220,(R (R Z5635 u60 60) u124 124),Z2220,Z2220⟩,⟨Z2860,Z6440,Z2860,Z2860⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4250,(R Z7815 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z5206 u20 20) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z5796,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6624 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z985,Z4538,Z985,Z985⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z5328 u20 20),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2526 49),(R Z6012 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3403,(R (R Z6826 u68 68) u88 88),Z3403,Z3403⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3430,(R (R Z6848 u68 68) u104 104),(R u1 Z5 1)⟩,⟨Z1024,(R Z4548 u126 126),Z1024,Z1024⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z5338 u20 20) u126 126),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2531 49),(R Z6022 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z255,Z3696,(R Z7324 u104 104),Z255⟩,⟨(R Z1195 u88 88),(R (R Z4782 u8 8) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1975 u98 98),Z5469,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2748,Z6232,Z2748,Z2748⟩⟩,⟨⟨Z466,Z3880,(R (R Z7664 u88 88) u104 104),Z466⟩,⟨Z1385,(R (R Z4903 u8 8) u126 126),Z1385,Z1385⟩,⟨Z2229,(R Z5645 u126 126),Z2229,Z2229⟩,⟨Z2868,(R Z6450 u88 88),Z2868,Z2868⟩⟩,⟨⟨Z715,(R Z4273 u20 20),Z7826,Z715⟩,⟨(R u29 Z1506 29),Z5217,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2381 u126 126),Z5807,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3181,Z6634,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,(R Z6864 u68 68),(R u65 Z30 65)⟩,⟨(R u93 Z1088 93),(R (R Z4612 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1823,(R (R Z5371 u20 20) u126 126),Z1823,Z1823⟩,⟨(R u49 Z2588 49),Z6068,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z291,Z3758,(R Z7505 u88 88),Z291⟩,⟨(R u29 Z1255 29),(R Z4812 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,(R (R (R Z5506 u60 60) u124 124) u126 126),Z2044,Z2044⟩,⟨(R Z2785 u126 126),Z6288,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z503,(R Z4016 u8 8),Z7704,Z503⟩,⟨Z1409,Z5093,Z1409,Z1409⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z5690 u60 60) u124 124),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2946,(R Z6486 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z793 16),Z4328,Z7852,(R u16 Z793 16)⟩,⟨(R u29 Z1557 29),Z5249,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5851 u60 60) u124 124),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3261,Z6672,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3563,(R Z6984 u104 104),(R (R Z87 u68 68) u98 98)⟩,⟨Z1121,(R Z4704 u126 126),Z1121,Z1121⟩,⟨Z1852,(R (R (R Z5400 u20 20) u60 60) u124 124),Z1852,Z1852⟩,⟨(R Z2649 u60 60),Z6114,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z329,Z3809,Z7558,Z329⟩,⟨Z1322,(R Z4842 u8 8),Z1322,Z1322⟩,⟨(R u34 Z2150 34),Z5550,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2820,Z6380,Z2820,Z2820⟩⟩,⟨⟨(R u76 Z542 76),Z4148,(R Z7775 u104 104),(R u76 Z542 76)⟩,⟨(R u76 Z1451 76),Z5148,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2313 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3012,Z6530,Z3012,Z3012⟩⟩,⟨⟨(R Z907 u20 20),Z4380,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1595 93),(R Z5283 u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z5879,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3310,Z6705,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R Z7231 u88 88),(R u65 Z129 65)⟩,⟨Z1154,(R (R Z4752 u8 8) u20 20),Z1154,Z1154⟩,⟨(R u34 Z1925 34),(R (R Z5428 u60 60) u124 124),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R Z2679 u124 124),Z6180,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z3848,Z7626,(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1355,(R Z4872 u8 8),Z1355,Z1355⟩,⟨(R Z2188 u98 98),(R Z5596 u126 126),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2846,(R Z6418 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),Z4212,(R Z7802 u104 104),(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z5760,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3046 u124 124),(R Z6602 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z959 u20 20),Z4472,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5311 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),(R Z5986 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3335,(R (R Z6798 u68 68) u104 104),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,(R Z6852 u68 68),(R u1 Z12 1)⟩,⟨(R Z1039 u68 68),Z4554,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u103 Z1797 103),(R Z5345 u20 20),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2552 113),Z6030,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z275,Z3719,(R Z7362 u104 104),Z275⟩,⟨(R Z1199 u88 88),(R (R Z4788 u8 8) u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2019 103),Z5476,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2755,(R Z6246 u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u76 Z486 76),Z3885,(R Z7673 u88 88),(R u76 Z486 76)⟩,⟨Z1393,Z5067,Z1393,Z1393⟩,⟨Z2236,(R (R Z5651 u60 60) u124 124),Z2236,Z2236⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6462 u88 88) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4278 u20 20),Z7835,(R Z721 u80 80)⟩,⟨(R u29 Z1510 29),Z5223,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2386 45),Z5813,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3216,Z6644,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R Z6869 u68 68),(R u1 Z36 1)⟩,⟨Z1101,Z4652,Z1101,Z1101⟩,⟨Z1827,(R Z5377 u20 20),Z1827,Z1827⟩,⟨Z2600,Z6078,Z2600,Z2600⟩⟩,⟨⟨Z295,Z3765,(R Z7509 u88 88),Z295⟩,⟨(R u93 Z1287 93),(R Z4819 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5521,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2802,(R Z6354 u88 88),Z2802,Z2802⟩⟩,⟨⟨Z512,(R Z4034 u8 8),(R Z7709 u104 104),Z512⟩,⟨Z1413,(R (R Z5099 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u76 Z2272 76),(R (R Z5699 u60 60) u124 124),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z2969 u60 60),Z6498,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4336,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),Z5261,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u16 Z2444 16),(R Z5858 u126 126),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3267,Z6678,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,(R Z7015 u104 104),(R u1 Z91 1)⟩,⟨Z1138,(R Z4714 u126 126),Z1138,Z1138⟩,⟨(R (R Z1868 u68 68) u98 98),(R Z5408 u20 20),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6126,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z333 103),Z3817,Z7565,(R u103 Z333 103)⟩,⟨Z1329,(R Z4849 u8 8),Z1329,Z1329⟩,⟨(R u34 Z2156 34),(R (R Z5569 u60 60) u124 124),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u103 Z2827 103),Z6388,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u76 Z546 76),Z4176,Z7781,(R u76 Z546 76)⟩,⟨(R u29 Z1469 29),Z5161,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),(R Z5741 u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3018,Z6576,Z3018,Z3018⟩⟩,⟨⟨Z922,Z4402,Z922,Z922⟩,⟨(R u16 Z1623 16),(R (R Z5295 u60 60) u124 124),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2492 49),(R Z5956 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3314 u126 126),(R (R Z6740 u68 68) u104 104),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3635,(R Z7257 u104 104),(R (R Z164 u8 8) u20 20)⟩,⟨Z1160,(R Z4761 u8 8),Z1160,Z1160⟩,⟨(R u34 Z1935 34),(R (R Z5440 u60 60) u124 124),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u49 Z2693 49),(R Z6188 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),Z3854,(R (R Z7635 u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1359,(R Z4885 u8 8),Z1359,Z1359⟩,⟨Z2199,Z5608,Z2199,Z2199⟩,⟨Z2852,Z6426,Z2852,Z2852⟩⟩,⟨⟨Z618,Z4234,(R Z7807 u104 104),Z618⟩,⟨(R u93 Z1494 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3050 u124 124),(R Z6610 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z968,(R (R Z4502 u60 60) u124 124),Z968,Z968⟩,⟨(R u34 Z1723 34),(R Z5315 u20 20),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2518 113),(R (R Z5998 u68 68) u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3352,(R (R Z6818 u68 68) u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R (R Z6856 u68 68) u104 104),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R (R Z4578 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1808 103),(R Z5353 u20 20),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2574 u98 98),Z6046,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z282,Z3732,(R Z7376 u104 104),Z282⟩,⟨Z1210,(R (R Z4798 u8 8) u20 20),Z1210,Z1210⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5491 u60 60) u124 124),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2764,(R Z6262 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z492,(R Z3984 u8 8),(R Z7680 u88 88),Z492⟩,⟨Z1400,(R Z5071 u126 126),Z1400,Z1400⟩,⟨Z2240,(R (R Z5660 u60 60) u124 124),Z2240,Z2240⟩,⟨(R u49 Z2895 49),(R Z6470 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4297 u20 20),Z7844,(R Z771 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5233 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),Z5838,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3235,Z6656,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R Z6875 u68 68),(R u1 Z41 1)⟩,⟨Z1108,(R (R Z4682 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u34 Z1831 34),(R Z5383 u20 20),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2605 113),Z6086,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z299,Z3774,(R Z7531 u104 104),Z299⟩,⟨Z1304,(R Z4825 u8 8),Z1304,Z1304⟩,⟨(R u109 Z2110 109),(R (R Z5529 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2810 u39 39),Z6368,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z530,(R (R (R Z4040 u8 8) u60 60) u124 124),Z7726,Z530⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5117,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u76 Z2281 76),(R (R (R Z5705 u60 60) u124 124) u126 126),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z2993 u124 124) u126 126),Z6506,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4358 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u16 Z2455 16),(R (R Z5863 u60 60) u124 124),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3274,Z6683,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3586,(R Z7087 u104 104),(R u1 Z101 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z4721 u60 60) u124 124) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1879 45),(R (R Z5413 u20 20) u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2664,Z6148,Z2664,Z2664⟩⟩,⟨⟨Z340,Z3823,(R Z7577 u88 88),Z340⟩,⟨Z1343,(R (R (R Z4856 u8 8) u60 60) u124 124),Z1343,Z1343⟩,⟨Z2174,(R Z5575 u126 126),Z2174,Z2174⟩,⟨Z2831,Z6396,Z2831,Z2831⟩⟩,⟨⟨Z557,(R Z4184 u126 126),Z7790,Z557⟩,⟨(R u29 Z1477 29),Z5174,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z5746,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3023 u60 60),Z6584,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z927,Z4418,Z927,Z927⟩,⟨Z1628,(R Z5301 u126 126),Z1628,Z1628⟩,⟨(R u113 Z2506 113),(R Z5966 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3319,(R Z6758 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3642,Z7284,(R u1 Z195 1)⟩,⟨Z1169,(R (R Z4768 u8 8) u20 20),Z1169,Z1169⟩,⟨(R u34 Z1941 34),(R (R Z5451 u60 60) u124 124),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u113 Z2714 113),(R Z6204 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z429,Z3868,(R (R Z7652 u88 88) u104 104),Z429⟩,⟨Z1369,(R Z4890 u8 8),Z1369,Z1369⟩,⟨Z2212,(R (R Z5622 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2856,Z6434,Z2856,Z2856⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4244 u60 60) u124 124),(R Z7811 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),(R Z5203 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2338 45),(R (R (R Z5786 u60 60) u124 124) u126 126),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6618 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z982,Z4528,Z982,Z982⟩,⟨(R u34 Z1730 34),(R Z5322 u20 20),(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u49 Z2523 49),(R Z6006 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3359,(R (R Z6823 u68 68) u88 88),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R (R Z6860 u68 68) u104 104),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),Z4596,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u34 Z1819 34),(R Z5364 u20 20),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2578 49),(R Z6054 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z287,Z3738,(R Z7489 u88 88),Z287⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z4806 u8 8),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5500 u60 60) u124 124),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2781 u126 126),Z6274,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4006 u8 8),(R Z7685 u88 88),(R u76 Z499 76)⟩,⟨Z1404,(R Z5084 u20 20),Z1404,Z1404⟩,⟨Z2244,(R (R Z5669 u60 60) u124 124),Z2244,Z2244⟩,⟨(R u113 Z2933 113),(R Z6478 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z776,Z4314,Z7848,Z776⟩,⟨Z1553,(R (R Z5244 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5845 u126 126),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3246,Z6664,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3545,(R Z6883 u68 68),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1117,Z4696,Z1117,Z1117⟩,⟨Z1835,(R (R Z5388 u20 20) u126 126),Z1835,Z1835⟩,⟨(R u113 Z2615 113),Z6094,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3795,(R Z7542 u104 104),(R (R Z322 u8 8) u39 39)⟩,⟨Z1311,(R (R (R Z4835 u8 8) u60 60) u124 124),Z1311,Z1311⟩,⟨(R u109 Z2122 109),Z5541,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2816 103),(R Z6372 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z536 u12 12),Z4124,(R Z7771 u104 104),(R Z536 u12 12)⟩,⟨Z1444,(R (R Z5135 u60 60) u124 124),Z1444,Z1444⟩,⟨(R u45 Z2301 45),(R (R Z5722 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2997 u126 126),Z6518,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z900,Z4368,Z900,Z900⟩,⟨(R u93 Z1591 93),Z5279,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2482 u104 104),(R (R (R Z5869 u60 60) u124 124) u126 126),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3284,Z6692,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,Z7165,(R u65 Z125 65)⟩,⟨(R Z1147 u88 88),(R (R Z4728 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5417 u20 20) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2675 u124 124),Z6158,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u103 Z344 103),Z3827,(R Z7611 u104 104),(R u103 Z344 103)⟩,⟨Z1349,(R Z4864 u8 8),Z1349,Z1349⟩,⟨(R Z2184 u98 98),(R (R (R Z5584 u60 60) u124 124) u126 126),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2840,(R Z6404 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z595 76),Z4198,(R Z7798 u104 104),(R u76 Z595 76)⟩,⟨(R u93 Z1486 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),(R (R Z5751 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3042,Z6592,Z3042,Z3042⟩⟩,⟨⟨Z934,Z4436,Z934,Z934⟩,⟨(R Z1654 u88 88),Z5306,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2510 113),(R Z5978 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3326,(R Z6773 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3677,Z7291,(R u65 Z227 65)⟩,⟨Z1190,(R Z4775 u8 8),Z1190,Z1190⟩,⟨(R (R Z1971 u98 98) u104 104),Z5460,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2736,Z6216,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z447 65),Z3876,(R (R Z7660 u88 88) u104 104),(R u65 Z447 65)⟩,⟨Z1380,(R (R (R Z4898 u8 8) u60 60) u124 124),Z1380,Z1380⟩,⟨Z2221,(R Z5636 u126 126),Z2221,Z2221⟩,⟨Z2861,Z6442,Z2861,Z2861⟩⟩,⟨⟨Z671,Z4252,(R Z7816 u104 104),Z671⟩,⟨(R u29 Z1502 29),Z5208,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3169,(R Z6626 u104 104),Z3169,Z3169⟩⟩,⟨⟨Z986,Z4540,Z986,Z986⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5330 u20 20),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2527 49),(R Z6014 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3413,(R (R Z6828 u68 68) u88 88),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3451,(R Z6849 u68 68),(R u1 Z6 1)⟩,⟨Z1030,Z4550,Z1030,Z1030⟩,⟨(R Z1789 u33 33),(R Z5339 u20 20),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 (R u34 Z2532 34) 49),(R Z6024 u68 68),(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨Z256,Z3710,(R (R Z7335 u88 88) u104 104),Z256⟩,⟨(R Z1196 u88 88),(R Z4783 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z5470 u60 60) u124 124),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2749,Z6240,Z2749,Z2749⟩⟩,⟨⟨Z478,Z3881,(R (R Z7665 u88 88) u104 104),Z478⟩,⟨Z1386,(R Z5057 u20 20),Z1386,Z1386⟩,⟨Z2230,(R (R Z5647 u60 60) u124 124),Z2230,Z2230⟩,⟨Z2871,(R Z6452 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z718 u80 80),(R Z4274 u20 20),Z7827,(R Z718 u80 80)⟩,⟨(R u29 Z1507 29),Z5218,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,(R (R Z5808 u60 60) u124 124),Z2382,Z2382⟩,⟨Z3182,Z6636,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3498,(R Z6865 u68 68),(R u65 Z32 65)⟩,⟨Z1091,(R Z4614 u126 126),Z1091,Z1091⟩,⟨Z1824,(R Z5373 u20 20),Z1824,Z1824⟩,⟨(R u49 Z2589 49),(R Z6070 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z292,Z3759,(R Z7506 u88 88),Z292⟩,⟨(R u29 Z1260 29),(R Z4814 u8 8),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2047,(R (R Z5507 u60 60) u124 124),Z2047,Z2047⟩,⟨(R Z2786 u126 126),Z6292,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z504,(R Z4024 u8 8),(R Z7705 u104 104),Z504⟩,⟨Z1410,Z5096,Z1410,Z1410⟩,⟨(R (R Z2268 u12 12) u60 60),Z5694,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2952,(R Z6488 u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z4330,(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u29 Z1564 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),(R (R Z5854 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3263,Z6674,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z88,Z3566,(R Z7001 u104 104),Z88⟩,⟨Z1127,Z4708,Z1127,Z1127⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z5401 u20 20) u126 126),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6118,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z330 103),Z3811,Z7559,(R u103 Z330 103)⟩,⟨Z1323,(R (R (R Z4846 u8 8) u60 60) u124 124),Z1323,Z1323⟩,⟨(R u34 Z2151 34),Z5555,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u103 Z2821 103),Z6382,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u76 Z543 76),Z4156,Z7776,(R u76 Z543 76)⟩,⟨(R u76 Z1453 76),(R (R Z5154 u60 60) u124 124),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2314 109),(R Z5736 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3015,Z6532,Z3015,Z3015⟩⟩,⟨⟨Z908,Z4382,Z908,Z908⟩,⟨Z1604,Z5284,Z1604,Z1604⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z5907 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨(R (R Z3311 u124 124) u126 126),Z6708,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R Z7235 u88 88),(R u65 Z130 65)⟩,⟨Z1155,(R Z4757 u8 8),Z1155,Z1155⟩,⟨Z1928,Z5433,Z1928,Z1928⟩,⟨(R Z2680 u124 124),Z6182,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z3850,Z7630,(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1356,(R (R (R Z4873 u8 8) u60 60) u124 124),Z1356,Z1356⟩,⟨Z2189,Z5599,Z2189,Z2189⟩,⟨Z2847,(R Z6420 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z4220,(R Z7803 u104 104),(R u76 (R Z615 u68 68) 76)⟩,⟨(R u93 Z1491 93),(R Z5188 u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z5770,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3047 u124 124),(R Z6604 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z960 u20 20),Z4474,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5312 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),(R Z5988 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3337,(R Z6809 u68 68),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3458,(R Z6853 u68 68),(R (R u1 Z18 1) u33 33)⟩,⟨(R (R Z1040 u68 68) u88 88),Z4556,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u103 Z1798 103),(R Z5347 u20 20),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2553 113),Z6034,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z276,Z3722,Z7365,Z276⟩,⟨Z1200,(R (R Z4789 u8 8) u20 20),Z1200,Z1200⟩,⟨(R u103 Z2021 103),Z5477,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2756,(R Z6248 u88 88),Z2756,Z2756⟩⟩,⟨⟨(R u76 Z488 76),Z3886,(R Z7674 u88 88),(R u76 Z488 76)⟩,⟨Z1394,Z5068,Z1394,Z1394⟩,⟨Z2237,(R Z5652 u126 126),Z2237,Z2237⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6464 u88 88) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z724,(R Z4280 u20 20),Z7836,Z724⟩,⟨(R u93 Z1527 93),Z5230,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),(R (R (R Z5814 u60 60) u124 124) u126 126),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3228,Z6650,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R Z6870 u68 68),(R u1 Z37 1)⟩,⟨Z1105,Z4660,Z1105,Z1105⟩,⟨Z1828,(R Z5378 u20 20),Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z6080,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z296,Z3767,(R Z7510 u88 88),Z296⟩,⟨(R u93 Z1292 93),(R Z4822 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5523,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2805,(R Z6356 u88 88),Z2805,Z2805⟩⟩,⟨⟨Z524,(R Z4036 u8 8),(R Z7710 u104 104),Z524⟩,⟨Z1414,Z5103,Z1414,Z1414⟩,⟨Z2273,(R Z5700 u126 126),Z2273,Z2273⟩,⟨(R Z2970 u60 60),Z6500,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4344,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),Z5262,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2452,Z5859,Z2452,Z2452⟩,⟨Z3268,Z6680,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3581,Z7028,(R u1 Z92 1)⟩,⟨Z1140,(R Z4716 u126 126),Z1140,Z1140⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R (R Z5409 u20 20) u60 60) u124 124),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6138 u104 104),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z334,Z3818,(R (R Z7570 u88 88) u104 104),Z334⟩,⟨Z1330,(R Z4850 u8 8),Z1330,Z1330⟩,⟨Z2159,(R Z5570 u126 126),Z2159,Z2159⟩,⟨Z2828,Z6390,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4177 u60 60) u124 124),Z7785,(R u76 Z547 76)⟩,⟨(R u29 Z1470 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),Z5742,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3019,Z6578,Z3019,Z3019⟩⟩,⟨⟨Z923,Z4406,Z923,Z923⟩,⟨Z1624,(R Z5296 u126 126),Z1624,Z1624⟩,⟨(R u49 Z2494 49),(R Z5958 u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z6743 u68 68),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3637,(R Z7266 u104 104),(R (R Z165 u12 12) u20 20)⟩,⟨Z1161,(R (R (R Z4765 u8 8) u60 60) u124 124),Z1161,Z1161⟩,⟨(R u34 Z1936 34),(R Z5441 u126 126),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2705,Z6192,Z2705,Z2705⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),Z3857,(R Z7638 u88 88),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1360,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1360,Z1360⟩,⟨Z2209,Z5612,Z2209,Z2209⟩,⟨Z2853,Z6428,Z2853,Z2853⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4236,(R Z7808 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1495 93),(R Z5193 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),(R (R Z5783 u60 60) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3051,(R Z6612 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z970,(R (R Z4504 u60 60) u124 124),Z970,Z970⟩,⟨(R u34 Z1725 34),(R Z5317 u20 20),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u113 Z2519 113),(R (R Z6000 u68 68) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3353,(R (R Z6820 u68 68) u88 88),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,(R (R Z6857 u68 68) u104 104),(R u65 Z22 65)⟩,⟨(R u29 Z1050 29),(R (R Z4580 u60 60) u124 124),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z1809 103),(R (R (R Z5360 u20 20) u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2575,Z6048,Z2575,Z2575⟩⟩,⟨⟨Z284,Z3733,Z7390,Z284⟩,⟨Z1216,(R Z4799 u8 8),Z1216,Z1216⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5492 u126 126),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2772,(R Z6264 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u76 Z496 76),(R Z3990 u8 8),(R Z7681 u88 88),(R u76 Z496 76)⟩,⟨Z1401,(R Z5078 u20 20),Z1401,Z1401⟩,⟨Z2241,(R Z5661 u126 126),Z2241,Z2241⟩,⟨(R u113 Z2921 113),(R Z6472 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4302 u20 20) u60 60) u124 124),Z7845,(R Z772 u80 80)⟩,⟨(R u93 Z1532 93),Z5238,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5840 u60 60) u124 124),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3242,Z6658,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3533,(R Z6876 u68 68),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1111,(R (R Z4684 u60 60) u124 124),Z1111,Z1111⟩,⟨(R u34 Z1832 34),(R Z5385 u20 20),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u113 Z2612 113),Z6088,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z3792,(R Z7539 u104 104),Z300⟩,⟨Z1307,(R Z4826 u8 8),Z1307,Z1307⟩,⟨(R u109 Z2115 109),(R Z5530 u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2811 u39 39),(R Z6369 u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z531,(R (R Z4044 u8 8) u126 126),Z7731,Z531⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5123,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u76 Z2283 76),(R (R Z5706 u60 60) u124 124),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6510,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4360 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),Z5267,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2456,(R Z5864 u126 126),Z2456,Z2456⟩,⟨Z3278,Z6684,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3589,(R Z7120 u104 104),(R u1 Z102 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z4722 u60 60) u124 124) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1880 45),(R Z5414 u20 20),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2667,Z6150,Z2667,Z2667⟩⟩,⟨⟨(R u103 Z341 103),Z3824,(R Z7597 u104 104),(R u103 Z341 103)⟩,⟨Z1344,(R (R Z4857 u8 8) u126 126),Z1344,Z1344⟩,⟨Z2175,(R (R Z5578 u60 60) u124 124),Z2175,Z2175⟩,⟨(R u103 Z2832 103),Z6398,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z558,Z4188,Z7794,Z558⟩,⟨(R u29 Z1483 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2322 109),(R (R Z5747 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3037,Z6586,Z3037,Z3037⟩⟩,⟨⟨Z931,Z4420,Z931,Z931⟩,⟨Z1639,Z5302,Z1639,Z1639⟩,⟨(R u113 Z2507 113),(R Z5968 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3320,(R Z6766 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3649,Z7285,(R u1 Z207 1)⟩,⟨Z1172,(R Z4770 u8 8),Z1172,Z1172⟩,⟨(R u34 Z1943 34),Z5455,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u113 Z2720 113),Z6206,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R Z7653 u88 88),(R u65 Z434 65)⟩,⟨Z1370,(R (R (R Z4891 u8 8) u60 60) u124 124),Z1370,Z1370⟩,⟨Z2217,(R Z5623 u126 126),Z2217,Z2217⟩,⟨Z2858,Z6436,Z2858,Z2858⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4246 u126 126),(R Z7812 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),(R Z5204 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2339 45),(R (R Z5787 u60 60) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6620 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z983,Z4534,Z983,Z983⟩,⟨(R u34 (R Z1733 u33 33) 34),(R Z5323 u20 20),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u49 Z2524 49),(R Z6008 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,(R (R Z6824 u68 68) u88 88),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R (R Z6861 u68 68) u104 104),(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),Z4606,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u34 Z1820 34),(R Z5367 u20 20),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u49 Z2579 49),(R Z6056 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z288,Z3739,(R Z7493 u104 104),Z288⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4809 u8 8),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u103 Z2029 103),(R Z5501 u126 126),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2782 u126 126),Z6276,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4008 u8 8),(R Z7686 u88 88),(R u76 Z500 76)⟩,⟨Z1406,(R (R (R Z5085 u20 20) u60 60) u124 124),Z1406,Z1406⟩,⟨Z2247,Z5671,Z2247,Z2247⟩,⟨(R u113 Z2934 113),(R Z6480 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z780 16),Z4316,Z7849,(R u16 Z780 16)⟩,⟨(R u29 Z1554 29),(R Z5245 u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),(R (R Z5847 u60 60) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3258,Z6666,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,(R Z6947 u88 88),(R u65 Z66 65)⟩,⟨Z1118,(R (R Z4698 u60 60) u124 124),Z1118,Z1118⟩,⟨Z1836,(R Z5389 u20 20),Z1836,Z1836⟩,⟨(R u113 Z2616 113),Z6096,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3797,(R Z7543 u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨Z1315,(R Z4837 u8 8),Z1315,Z1315⟩,⟨Z2133,Z5542,Z2133,Z2133⟩,⟨Z2817,Z6374,Z2817,Z2817⟩⟩,⟨⟨(R Z537 u12 12),(R Z4126 u20 20),(R Z7772 u104 104),(R Z537 u12 12)⟩,⟨(R u76 Z1445 76),Z5139,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2302 45),Z5724,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z2998 u124 124) u126 126),Z6520,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z901,Z4374,Z901,Z901⟩,⟨(R u93 Z1592 93),Z5280,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z5870 u60 60) u124 124),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3298,Z6694,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,(R Z7203 u88 88),(R u65 Z126 65)⟩,⟨Z1148,(R Z4730 u126 126),Z1148,Z1148⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5425,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2676 u124 124),Z6162,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u103 Z345 103),Z3829,Z7618,(R u103 Z345 103)⟩,⟨Z1352,(R (R (R Z4865 u8 8) u60 60) u124 124),Z1352,Z1352⟩,⟨Z2185,(R (R Z5585 u60 60) u124 124),Z2185,Z2185⟩,⟨Z2841,Z6408,Z2841,Z2841⟩⟩,⟨⟨(R u76 Z601 76),Z4200,(R Z7799 u104 104),(R u76 Z601 76)⟩,⟨(R u93 Z1487 93),(R Z5181 u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z5754,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3043,Z6594,Z3043,Z3043⟩⟩,⟨⟨Z936,Z4456,Z936,Z936⟩,⟨(R Z1655 u80 80),(R (R Z5307 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2511 113),(R Z5980 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3328,(R Z6774 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3689,(R Z7308 u88 88),(R u65 Z232 65)⟩,⟨Z1191,(R Z4777 u8 8),Z1191,Z1191⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5461 u60 60) u124 124),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2738,Z6218,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z452 65),Z3877,(R (R Z7661 u88 88) u104 104),(R u65 Z452 65)⟩,⟨Z1382,(R (R Z4899 u8 8) u126 126),Z1382,Z1382⟩,⟨Z2223,(R (R Z5640 u60 60) u124 124),Z2223,Z2223⟩,⟨Z2864,Z6444,Z2864,Z2864⟩⟩,⟨⟨(R u16 Z682 16),(R Z4253 u20 20),(R Z7817 u104 104),(R u16 Z682 16)⟩,⟨(R u29 Z1503 29),Z5211,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),(R Z5800 u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3176,(R Z6628 u104 104),Z3176,Z3176⟩⟩,⟨⟨Z988,(R (R Z4542 u60 60) u124 124),Z988,Z988⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5331 u20 20),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 (R u34 Z2528 34) 49),(R Z6016 u68 68),(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩,⟨Z3417,(R Z6830 u68 68),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3452,(R Z6850 u68 68),(R u1 Z8 1)⟩,⟨(R (R Z1036 u68 68) u88 88),Z4552,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z5342 u20 20),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2549 113),(R Z6026 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,Z3716,(R Z7342 u88 88),Z267⟩,⟨(R Z1197 u88 88),(R (R Z4786 u8 8) u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2015 103),(R Z5471 u126 126),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2750,Z6242,Z2750,Z2750⟩⟩,⟨⟨(R Z480 u12 12),Z3882,(R (R Z7666 u88 88) u104 104),(R Z480 u12 12)⟩,⟨Z1390,Z5058,Z1390,Z1390⟩,⟨Z2232,(R Z5648 u126 126),Z2232,Z2232⟩,⟨Z2877,(R Z6458 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R Z719 u80 80),(R Z4276 u20 20),Z7831,(R Z719 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),(R Z5809 u126 126),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3183,Z6638,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R Z6866 u68 68),(R u65 Z34 65)⟩,⟨Z1095,(R Z4616 u126 126),Z1095,Z1095⟩,⟨Z1825,(R Z5375 u20 20),Z1825,Z1825⟩,⟨(R u49 Z2590 49),(R Z6072 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z293,Z3762,(R Z7507 u88 88),Z293⟩,⟨(R u93 Z1281 93),(R Z4815 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5508 u126 126),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2787,Z6350,Z2787,Z2787⟩⟩,⟨⟨Z505,(R Z4028 u8 8),(R Z7707 u104 104),Z505⟩,⟨Z1411,Z5097,Z1411,Z1411⟩,⟨Z2269,(R (R Z5695 u60 60) u124 124),Z2269,Z2269⟩,⟨Z2953,(R Z6490 u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),Z4332,(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u29 Z1565 29),(R Z5256 u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,(R Z5855 u126 126),Z2435,Z2435⟩,⟨Z3264,Z6676,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3569,(R Z7011 u104 104),(R u1 Z89 1)⟩,⟨Z1128,(R (R Z4710 u60 60) u124 124),Z1128,Z1128⟩,⟨(R (R (R Z1866 u68 68) u98 98) u104 104),(R Z5404 u20 20),(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104)⟩,⟨(R Z2651 u20 20),(R Z6122 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z331,Z3813,Z7560,Z331⟩,⟨Z1325,(R (R Z4847 u8 8) u126 126),Z1325,Z1325⟩,⟨Z2152,(R (R Z5556 u60 60) u124 124),Z2152,Z2152⟩,⟨Z2822,Z6384,Z2822,Z2822⟩⟩,⟨⟨(R u76 Z544 76),Z4170,Z7777,(R u76 Z544 76)⟩,⟨(R u76 Z1456 76),Z5159,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2315 109),Z5739,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3016,(R Z6570 u104 104),Z3016,Z3016⟩⟩,⟨⟨Z920,Z4384,Z920,Z920⟩,⟨Z1606,Z5292,Z1606,Z1606⟩,⟨(R u49 Z2490 49),(R Z5922 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3312 u124 124) u126 126),Z6712,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3632,(R Z7237 u88 88),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1156,(R Z4758 u8 8),Z1156,Z1156⟩,⟨(R u34 Z1930 34),Z5434,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2681,Z6184,Z2681,Z2681⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3852,Z7631,(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1357,(R (R Z4874 u8 8) u126 126),Z1357,Z1357⟩,⟨Z2197,Z5603,Z2197,Z2197⟩,⟨Z2849,Z6422,Z2849,Z2849⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u80 80),Z4228,(R Z7804 u104 104),(R (R u76 (R Z616 u68 68) 76) u80 80)⟩,⟨(R u93 Z1492 93),Z5189,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),(R (R Z5771 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3048 u124 124),(R Z6606 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z962,Z4476,Z962,Z962⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5313 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R Z5994 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3339,(R (R Z6810 u68 68) u104 104),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R Z6854 u68 68),(R u65 Z19 65)⟩,⟨(R (R Z1041 u68 68) u88 88),Z4564,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1799,(R Z5348 u20 20),Z1799,Z1799⟩,⟨(R u113 Z2555 113),Z6036,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z277,Z3724,(R Z7372 u104 104),Z277⟩,⟨Z1203,(R (R Z4792 u8 8) u20 20),Z1203,Z1203⟩,⟨(R u103 Z2022 103),(R (R Z5478 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2757,Z6252,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z489 76),(R Z3980 u8 8),(R Z7678 u88 88),(R u76 Z489 76)⟩,⟨Z1395,Z5069,Z1395,Z1395⟩,⟨Z2238,Z5654,Z2238,Z2238⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6466 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4288 u20 20),Z7842,(R u16 Z729 16)⟩,⟨(R u93 Z1528 93),Z5231,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R (R Z5815 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3229,Z6652,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3527,(R Z6872 u68 68),(R u1 Z38 1)⟩,⟨Z1106,(R (R Z4662 u60 60) u124 124),Z1106,Z1106⟩,⟨(R u34 Z1829 34),(R (R (R Z5379 u20 20) u60 60) u124 124),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2603 113),Z6082,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z297,Z3769,(R Z7511 u88 88),Z297⟩,⟨(R u93 Z1293 93),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2056 u8 8),Z5526,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2808 u39 39),Z6358,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z528,(R (R (R Z4037 u8 8) u60 60) u124 124),(R Z7711 u104 104),Z528⟩,⟨(R (R Z1434 u12 12) u20 20),Z5109,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u76 Z2275 76),Z5701,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z2972 u60 60),(R Z6502 u104 104),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4354,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1569 29),Z5263,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u16 Z2453 16),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3272,Z6681,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3582,Z7029,(R u1 Z99 1)⟩,⟨Z1141,Z4718,Z1141,Z1141⟩,⟨(R (R (R Z1870 u68 68) u98 98) u104 104),(R (R Z5410 u20 20) u126 126),(R (R (R Z1870 u68 68) u98 98) u104 104),(R (R (R Z1870 u68 68) u98 98) u104 104)⟩,⟨Z2660,(R Z6140 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u103 Z335 103),Z3820,(R Z7571 u88 88),(R u103 Z335 103)⟩,⟨Z1335,(R Z4852 u8 8),Z1335,Z1335⟩,⟨Z2165,Z5573,Z2165,Z2165⟩,⟨(R u103 Z2829 103),Z6392,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4178 u60 60) u124 124),Z7786,(R u76 Z548 76)⟩,⟨(R u29 Z1473 29),(R Z5163 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3020 u60 60),Z6580,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z924,Z4408,Z924,Z924⟩,⟨(R u16 Z1625 16),Z5299,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2495 49),(R Z5960 u68 68),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3317,(R Z6755 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3639,(R Z7267 u104 104),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1165,(R (R Z4766 u8 8) u126 126),Z1165,Z1165⟩,⟨(R u34 Z1937 34),Z5443,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u113 Z2708 113),Z6198,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,Z3861,(R Z7640 u88 88),Z406⟩,⟨Z1364,(R (R Z4887 u8 8) u126 126),Z1364,Z1364⟩,⟨Z2210,(R (R Z5614 u60 60) u124 124),Z2210,Z2210⟩,⟨Z2854,Z6430,Z2854,Z2854⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4240,(R Z7809 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),(R Z5194 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),(R Z5784 u126 126),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3105,(R Z6614 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z979,Z4518,Z979,Z979⟩,⟨(R u34 Z1726 34),(R Z5318 u20 20),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u113 Z2521 113),(R Z6002 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3355,(R (R (R Z6821 u68 68) u88 88) u104 104),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3471,(R (R Z6858 u68 68) u104 104),(R u65 Z23 65)⟩,⟨(R u29 Z1051 29),(R Z4584 u126 126),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1815,(R (R Z5361 u20 20) u126 126),Z1815,Z1815⟩,⟨(R u49 Z2576 49),Z6050,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z285,Z3735,Z7395,Z285⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4802 u8 8),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5496 u60 60) u124 124),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2773,Z6270,Z2773,Z2773⟩⟩,⟨⟨(R u76 Z497 76),(R Z3994 u8 8),(R Z7682 u88 88),(R u76 Z497 76)⟩,⟨Z1402,(R Z5079 u20 20),Z1402,Z1402⟩,⟨Z2242,Z5662,Z2242,Z2242⟩,⟨(R u113 Z2927 113),(R Z6474 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4304 u20 20) u60 60) u124 124),Z7846,(R Z773 u80 80)⟩,⟨(R u93 Z1534 93),Z5241,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2411 109),Z5843,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3244,Z6660,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3538,(R Z6877 u68 68),(R u1 Z43 1)⟩,⟨Z1114,Z4692,Z1114,Z1114⟩,⟨(R u34 Z1833 34),(R Z5386 u20 20),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u113 Z2613 113),Z6090,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z314,Z3793,(R Z7540 u104 104),Z314⟩,⟨Z1309,(R Z4827 u8 8),Z1309,Z1309⟩,⟨(R u109 Z2116 109),Z5537,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2812 u39 39),(R Z6370 u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4046 u8 8),(R Z7769 u104 104),(R Z533 u12 12)⟩,⟨Z1440,(R (R Z5124 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u76 Z2286 76),(R (R Z5714 u60 60) u124 124),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R Z2995 u124 124) u126 126),Z6512,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4362 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2467,(R (R (R Z5866 u60 60) u124 124) u126 126),Z2467,Z2467⟩,⟨Z3279,Z6688,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3591,(R Z7145 u104 104),(R u1 Z103 1)⟩,⟨(R Z1145 u88 88),(R (R (R Z4724 u60 60) u124 124) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R (R Z5415 u20 20) u60 60) u124 124) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2670,Z6154,Z2670,Z2670⟩⟩,⟨⟨(R u103 Z342 103),Z3825,(R Z7605 u104 104),(R u103 Z342 103)⟩,⟨Z1347,(R Z4858 u8 8),Z1347,Z1347⟩,⟨Z2178,(R Z5579 u126 126),Z2178,Z2178⟩,⟨(R u103 Z2833 103),Z6400,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z564,(R Z4190 u20 20),Z7795,Z564⟩,⟨(R u93 Z1484 93),(R Z5176 u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),(R Z5748 u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,Z6588,Z3038,Z3038⟩⟩,⟨⟨Z932,Z4426,Z932,Z932⟩,⟨Z1645,(R (R Z5304 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u113 Z2508 113),(R Z5974 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3324,(R Z6770 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3651,Z7287,(R u65 Z221 65)⟩,⟨Z1186,(R Z4773 u8 8),Z1186,Z1186⟩,⟨Z1948,Z5457,Z1948,Z1948⟩,⟨Z2731,Z6210,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z441 65),Z3874,(R Z7657 u88 88),(R u65 Z441 65)⟩,⟨Z1374,(R Z4893 u8 8),Z1374,Z1374⟩,⟨Z2219,Z5633,Z2219,Z2219⟩,⟨Z2859,Z6438,Z2859,Z2859⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4248 u126 126),(R Z7813 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,(R (R (R Z5205 u20 20) u60 60) u124 124),Z1500,Z1500⟩,⟨(R u109 Z2356 109),(R Z5788 u126 126),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6622 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z984,Z4536,Z984,Z984⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z5325 u20 20) u126 126),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u49 (R u34 Z2525 34) 49),(R Z6010 u68 68),(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩,⟨Z3382,(R (R Z6825 u68 68) u88 88),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,(R (R Z6862 u68 68) u104 104),(R u65 Z27 65)⟩,⟨(R u93 Z1082 93),Z4608,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u34 Z1821 34),(R Z5368 u20 20),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 Z2586 49),Z6058,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z289,Z3741,(R Z7503 u88 88),Z289⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R (R Z4810 u8 8) u60 60) u124 124),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2041,(R (R Z5503 u60 60) u124 124),Z2041,Z2041⟩,⟨Z2783,Z6280,Z2783,Z2783⟩⟩,⟨⟨(R u76 Z501 76),(R Z4012 u8 8),(R Z7687 u88 88),(R u76 Z501 76)⟩,⟨Z1407,(R (R Z5086 u20 20) u126 126),Z1407,Z1407⟩,⟨Z2253,Z5673,Z2253,Z2253⟩,⟨(R u113 Z2939 113),(R Z6482 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z781 16),Z4320,Z7850,(R u16 Z781 16)⟩,⟨(R u29 Z1555 29),Z5247,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),(R Z5848 u126 126),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3259,Z6668,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3547,(R Z6951 u104 104),(R u65 Z67 65)⟩,⟨Z1119,(R (R Z4700 u60 60) u124 124),Z1119,Z1119⟩,⟨Z1837,(R Z5398 u20 20),Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z6098,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3799,(R Z7544 u104 104),(R (R Z325 u8 8) u39 39)⟩,⟨Z1316,(R Z4838 u8 8),Z1316,Z1316⟩,⟨Z2136,Z5544,Z2136,Z2136⟩,⟨Z2818,Z6376,Z2818,Z2818⟩⟩,⟨⟨(R u76 Z539 76),Z4132,(R Z7773 u104 104),(R u76 Z539 76)⟩,⟨(R u76 Z1447 76),Z5142,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2303 45),Z5733,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2999,Z6524,Z2999,Z2999⟩⟩,⟨⟨(R Z904 u20 20),Z4376,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1593 93),Z5281,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2484 u80 80),(R Z5871 u126 126),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3299,Z6696,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R Z7207 u104 104),(R u65 Z127 65)⟩,⟨Z1149,(R Z4732 u126 126),Z1149,Z1149⟩,⟨(R u109 Z1917 109),Z5426,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2677,Z6168,Z2677,Z2677⟩⟩,⟨⟨(R u103 Z346 103),Z3830,Z7624,(R u103 Z346 103)⟩,⟨Z1353,(R Z4869 u8 8),Z1353,Z1353⟩,⟨(R Z2186 u98 98),(R Z5586 u126 126),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2843,Z6414,Z2843,Z2843⟩⟩,⟨⟨(R u76 Z607 76),Z4204,(R Z7800 u104 104),(R u76 Z607 76)⟩,⟨(R u93 Z1488 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z5757,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3044,Z6596,Z3044,Z3044⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4458 u60 60) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5308 u126 126),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),(R (R Z5982 u68 68) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3331,(R (R Z6794 u68 68) u88 88),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z244,Z3690,(R Z7312 u104 104),Z244⟩,⟨Z1192,(R Z4780 u8 8),Z1192,Z1192⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5462 u126 126),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2742,Z6220,Z2742,Z2742⟩⟩,⟨⟨Z455,Z3878,(R (R Z7662 u88 88) u104 104),Z455⟩,⟨Z1383,(R (R (R (R Z4901 u8 8) u60 60) u124 124) u126 126),Z1383,Z1383⟩,⟨Z2224,(R Z5641 u126 126),Z2224,Z2224⟩,⟨Z2866,Z6446,Z2866,Z2866⟩⟩,⟨⟨Z696,(R Z4254 u20 20),Z7824,Z696⟩,⟨(R u29 Z1504 29),Z5213,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2362 109),Z5801,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3179,Z6630,Z3179,Z3179⟩⟩,⟨⟨Z1017,(R (R Z4544 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1765,(R Z5334 u20 20),Z1765,Z1765⟩,⟨(R u49 Z2529 49),(R Z6018 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3422,(R (R Z6831 u68 68) u104 104),Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35792 ok35792)
