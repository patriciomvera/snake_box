import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s21817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139649520484396) (lf 57349) (lf 57349)) (node (lf 25841409253391) (lf 1130533261190987832) (lf 25841409253391) (lf 25841409253391)) (lf 14832672917) (lf 140204310192311)) (node (node (lf 9597722763) (lf 138551351017536) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508503) (lf 1044912086343876620) (lf 65424767508503) (lf 65424767508503)) (lf 1843421) (lf 1157563658807279808)) (node (node (lf 99516339626117) (lf 882790748511567884) (lf 99516339626117) (lf 99516339626117)) (lf 8389107765) (lf 7047274535) (lf 3408193)) (node (node (lf 846763051944411276) (lf 882795697320525860) (lf 846763051944411276) (lf 846763051944411276)) (lf 15638012101) (lf 13503584176538450182190) (lf 1245208))) (node (node (node (lf 2483134469) (lf 139650057355316) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622125) (lf 1130538759554515012) (lf 35737416622125) (lf 35737416622125)) (lf 14564384919) (lf 7047159865)) (node (node (lf 13758603405) (lf 8855355985369596788782) (lf 13758603405) (lf 13758603405)) (node (lf 7010591510958326464662) (lf 1062939679261327396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 17114603743) (lf 3522827)) (node (node (lf 819738705199775878) (lf 747682759824424974) (lf 819738705199775878) (lf 819738705199775878)) (lf 8523358271) (lf 7584161865) (lf 3318163)) (node (node (lf 125356406571173) (lf 1130538757407031332) (lf 125356406571173) (lf 125356406571173)) (lf 1679437) (lf 62129856946257) (lf 112160387203096))) (node (node (node (lf 1006706695) (lf 131955086458956) (lf 1006706695) (lf 1006706695)) (node (lf 1080969475564880044) (lf 1130533263338471512) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 14564384969) (lf 114852565098911132447113276)) (node (node (lf 11745222791) (lf 747682759421771784) (lf 11745222791) (lf 11745222791)) (node (lf 101717107974297) (lf 1044936275599687736) (lf 101717107974297) (lf 101717107974297)) (lf 876645) (lf 3227941)) (node (node (lf 48932092846103) (lf 1130494775867523092) (lf 48932092846103) (lf 48932092846103)) (lf 1153027620231151792) (lf 62129722712141) (lf 3244397)) (node (node (lf 11745468587) (lf 1098969578946330662) (lf 11745468587) (lf 11745468587)) (lf 1663119) (lf 132507192074417) (lf 131951865233436))) (node (node (node (lf 1122313) (lf 138550008840236) (lf 1122313) (lf 1122313)) (node (lf 103916265447589) (lf 1130537662727225452) (lf 103916265447589) (lf 103916265447589)) (lf 1827019) (lf 9408965512754617893054)) (node (node (lf 1220629) (lf 1130534357481406472) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 1153051261475323992) (lf 1564843) (lf 1564843)) (lf 7852564549) (lf 3211569)) (node (node (lf 119307280490633) (lf 792718756635082774) (lf 119307280490633) (lf 119307280490633)) (lf 14430052487) (lf 139104127590605) (lf 3219847)) (node (node (lf 130304007577765) (lf 1130533260654116912) (lf 130304007577765) (lf 130304007577765)) (lf 1728659) (lf 16980549861) (lf 1638472)))) (node (node (node (node (lf 155659) (lf 112161863598126) (lf 155659) (lf 155659)) (node (lf 91277957943850287122169870) (lf 1130538758749208632) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 990910679371776148) (lf 1112522164304265398)) (node (node (lf 1155085) (lf 138551887888456) (lf 1155085) (lf 1155085)) (node (lf 93694038668630720082395158) (lf 738671708118220820) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1810637) (lf 3350935)) (node (node (lf 6641530511650192507012) (lf 972862741059141644) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953559221) (lf 16040927463) (lf 3178821)) (node (node (lf 8117414155484147122316) (lf 90168208523300) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 15638012041) (lf 16175194343) (lf 100065759117336))) (node (node (node (lf 4630814725) (lf 131953610063926) (lf 4630814725) (lf 4630814725)) (node (lf 1369155862660497452) (lf 127553751547984) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 14967038103) (lf 1693417238545760312)) (node (node (lf 7527046286980775231620) (lf 8855355999663247949896) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653869361651826838) (lf 140748494864420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1843297) (lf 3162383)) (node (node (lf 963870386017198214) (lf 1130511268139532302) (lf 963870386017198214) (lf 963870386017198214)) (lf 12953575607) (lf 131957033582820) (lf 3473761)) (node (node (lf 1324087980348203014) (lf 882796796832153638) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 59928551661581) (lf 62129856716849) (lf 7379562404179991855128))) (node (node (node (lf 2617368583) (lf 138552827412566) (lf 2617368583) (lf 2617368583)) (node (lf 12148170899) (lf 1130538760896692312) (lf 12148170899) (lf 12148170899)) (lf 15101272265) (lf 9445872513900345000124)) (node (node (lf 11879424137) (lf 1130504670667014152) (lf 11879424137) (lf 11879424137)) (node (lf 864792845495992472) (lf 1153051259327840312) (lf 864792845495992472) (lf 864792845495992472)) (lf 1990885) (lf 3211559)) (node (node (lf 48929945329673) (lf 85222083919892) (lf 48929945329673) (lf 48929945329673)) (lf 1459221259950293061) (lf 62129722466349) (lf 3285391)) (node (node (lf 15772016811) (lf 140754334040102) (lf 15772016811) (lf 15772016811)) (lf 130856783528078) (lf 141303419314353) (lf 100066027552796))) (node (node (node (lf 9740205143286557491204) (lf 131953073193006) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134702591025301) (lf 1130538762238869612) (lf 134702591025301) (lf 134702591025301)) (lf 2056403) (lf 141304358904033)) (node (node (lf 10182836929063844724740) (lf 698136016963354636) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466523) (lf 9076870070726705397868) (lf 1466523) (lf 1466523)) (lf 16443580645) (lf 3391797)) (node (node (lf 972861642219094152) (lf 1044920335768289302) (lf 972861642219094152) (lf 972861642219094152)) (lf 1646665) (lf 9298240007368016167084) (lf 3441021)) (node (node (lf 6936768500368374268044) (lf 1130537658700693552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 16443449555) (lf 2023543) (lf 1966192)))) (node (node (node (node (lf 1138823) (lf 139649654702126) (lf 1138823) (lf 1138823)) (node (lf 131403519221927) (lf 1130522266879852612) (lf 131403519221927) (lf 131403519221927)) (lf 1098999269854576788) (lf 7986913369)) (node (node (lf 9887797121271134789636) (lf 8855220876281263800364) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 105015777091751) (lf 9076861016248450646038) (lf 105015777091751) (lf 105015777091751)) (lf 14832738461) (lf 3514795)) (node (node (lf 10256777027746147745798) (lf 1062934733606715404) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12685058221) (lf 16577847527) (lf 3293509)) (node (node (lf 6510092313) (lf 1044925283906158628) (lf 6510092313) (lf 6510092313)) (lf 128107668906121) (lf 17114718443) (lf 117657945423896))) (node (node (node (lf 13221568645) (lf 112163071557696) (lf 13221568645) (lf 13221568645)) (node (lf 11879702701) (lf 130852286480464) (lf 11879702701) (lf 11879702701)) (lf 53332287348809) (lf 2089211)) (node (node (lf 1215997189164187654) (lf 698134917183275016) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 3825655861) (lf 1062946276331094064) (lf 3825655861) (lf 3825655861)) (lf 12986944728738600517712) (lf 3277077)) (node (node (lf 13745439023113) (lf 1130531059349127182) (lf 13745439023113) (lf 13745439023113)) (lf 17114325175) (lf 131957033566408) (lf 3309923)) (node (node (lf 10847144912193109417990) (lf 972868789379727398) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 121509793800333) (lf 62129454063665) (lf 94568469331996))) (node (node (node (lf 11208302727) (lf 139654889193596) (lf 11208302727) (lf 11208302727)) (node (lf 29140480991253) (lf 1071984265065775208) (lf 29140480991253) (lf 29140480991253)) (lf 778333) (lf 14093884496544902529118)) (node (node (lf 11812323468) (lf 137997836746760) (lf 11812323468) (lf 11812323468)) (node (lf 516139) (lf 140751984590928) (lf 516139) (lf 516139)) (lf 133056612319460) (lf 3326247)) (node (node (lf 48932092846089) (lf 1130531059751780372) (lf 48932092846089) (lf 48932092846089)) (lf 1459221259950268420) (lf 132507057873101) (lf 3457393)) (node (node (lf 59926672416805) (lf 1130511270421233712) (lf 59926672416805) (lf 59926672416805)) (lf 62128917192777) (lf 7986913395) (lf 8264952078723155656732))) (node (node (node (lf 13490004103) (lf 117659824472116) (lf 13490004103) (lf 13490004103)) (node (lf 9002857885867424759972) (lf 1108016360619688046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9224371956932425629850) (lf 141304224686273)) (node (node (lf 99516339626131) (lf 738675560435449868) (lf 99516339626131) (lf 99516339626131)) (lf 2056347) (lf 15906676933) (lf 3424567)) (node (node (lf 1269787) (lf 1071941933532561430) (lf 1269787) (lf 1269787)) (lf 57730333745221) (lf 9298240007367613317292) (lf 3359103)) (node (node (lf 8707709976289488437388) (lf 882806692436803640) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 16443400341) (lf 8523800631) (lf 98967589650476)))) (node (node (node (node (lf 872488965) (lf 117659824472116) (lf 872488965) (lf 872488965)) (node (lf 8781442908838841073806) (lf 1130533261996294212) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 119311441748119) (lf 7986683961)) (node (node (lf 10537246853) (lf 8855337969871575646252) (lf 10537246853) (lf 10537246853)) (node (lf 135802102669463) (lf 828752496758816804) (lf 135802102669463) (lf 135802102669463)) (lf 8523620447) (lf 3227913)) (node (node (lf 100615582834823) (lf 1130537656284774412) (lf 100615582834823) (lf 100615582834823)) (lf 16980091053) (lf 16577781927) (lf 3539277)) (node (node (lf 1315106069726666756) (lf 1071946881670430756) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 1679563) (lf 17114718383) (lf 139648178307096))) (node (node (node (lf 11074183301) (lf 138551351017536) (lf 11074183301) (lf 11074183301)) (node (lf 12953460909) (lf 17181925456) (lf 12953460909) (lf 12953460909)) (lf 5973401625) (lf 14020088513050675347548)) (node (node (lf 11745222791) (lf 698139315229851656) (lf 11745222791) (lf 11745222791)) (node (lf 3825639449) (lf 8781695110963702595632) (lf 3825639449) (lf 3825639449)) (lf 140752589668572) (lf 3490077)) (node (node (lf 3825410071) (lf 1130534357884059662) (lf 3825410071) (lf 3825410071)) (lf 11806208975238779568176) (lf 15906726091) (lf 3228009)) (node (node (lf 126456052375686) (lf 1062940781927301158) (lf 126456052375686) (lf 126456052375686)) (lf 1062970472097464460) (lf 13577312604388730732592) (lf 105563585773596))) (node (node (node (lf 1171591) (lf 109962706092076) (lf 1171591) (lf 1171591)) (node (lf 64324987297813) (lf 140754334580840) (lf 64324987297813) (lf 64324987297813)) (lf 1810635) (lf 141304358953183)) (node (node (lf 1543675923) (lf 1130531058946473992) (lf 1543675923) (lf 1543675923)) (node (lf 1548459) (lf 1071986461069115472) (lf 1548459) (lf 1548459)) (lf 7047258181) (lf 3506477)) (node (node (lf 101715094462601) (lf 1130537656821645332) (lf 101715094462601) (lf 101715094462601)) (lf 1026932878649892996) (lf 132507057823917) (lf 3424633)) (node (node (lf 90673421238057828838834188) (lf 1130522265537675312) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1513271053890756680) (lf 2007157) (lf 1425454))) (node (node (node (lf 900803497552822404) (lf 109963377180726) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9002857885867424645268) (lf 140754334695542) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510321693) (lf 1157564759124345024)) (node (node (lf 10537345173) (lf 792718755963994124) (lf 10537345173) (lf 10537345173)) (lf 4362575901) (lf 15369543845) (lf 3391803)) (node (node (lf 1269899) (lf 792723704772952100) (lf 1269899) (lf 1269899)) (lf 48933703852041) (lf 13503584177088541573222) (lf 3506559)) (node (node (lf 26941189316623) (lf 1130522266074546232) (lf 26941189316623) (lf 26941189316623)) (lf 16443449541) (lf 140204310421719) (lf 117659287601196))))) (node (node (node (node (node (lf 90117) (lf 98967723868206) (lf 90117) (lf 90117)) (node (lf 61026049810471) (lf 1071957876786708536) (lf 61026049810471) (lf 61026049810471)) (lf 16443482261) (lf 1144050111280365782)) (node (node (lf 13624254603) (lf 112163608428616) (lf 13624254603) (lf 13624254603)) (node (lf 30239992635415) (lf 9076861010750892507148) (lf 30239992635415) (lf 30239992635415)) (lf 15101305037) (lf 3162371)) (node (node (lf 10537312389) (lf 1130511268005314572) (lf 10537312389) (lf 10537312389)) (lf 4094009373) (lf 7986864231) (lf 3473729)) (node (node (lf 990878240020267148) (lf 1130511269615927332) (lf 990878240020267148) (lf 990878240020267148)) (lf 13490495625) (lf 140203907735787) (lf 94568200896536))) (node (node (node (lf 4630618117) (lf 105565330604086) (lf 4630618117) (lf 4630618117)) (node (lf 62125695688749) (lf 140754334285892) (lf 62125695688749) (lf 62125695688749)) (lf 16577650899) (lf 1693418338862825560)) (node (node (lf 13758734477) (lf 7527091336166825705524) (lf 13758734477) (lf 13758734477)) (node (lf 9076653869361651925158) (lf 1071946878650286116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1827031) (lf 3178765)) (node (node (lf 963853893275631750) (lf 792718756098211854) (lf 963853893275631750) (lf 963853893275631750)) (lf 4228309039) (lf 13282160193960349040712) (lf 3375457)) (node (node (lf 125355869642884) (lf 792724804284579878) (lf 125355869642884) (lf 125355869642884)) (lf 59928820162629) (lf 62129856946225) (lf 7084324427007554584600))) (node (node (node (lf 1543577607) (lf 138552156323916) (lf 1543577607) (lf 1543577607)) (node (lf 1466419) (lf 1071975468972752984) (lf 1466419) (lf 1466419)) (lf 14564384921) (lf 141304224719085)) (node (node (lf 9597722761) (lf 1130494775062216712) (lf 9597722761) (lf 9597722761)) (node (lf 106115288719513) (lf 1071957873766563896) (lf 106115288719513) (lf 106115288719513)) (lf 1594336947366314084) (lf 3309861)) (node (node (lf 1677893641) (lf 792718756500865044) (lf 1677893641) (lf 1677893641)) (lf 1153027620231119024) (lf 59930564993069) (lf 3309933)) (node (node (lf 11611234443) (lf 1130537658029604902) (lf 11611234443) (lf 11611234443)) (lf 1958111) (lf 141303419363505) (lf 138548935098396))) (node (node (node (lf 1188963496369373188) (lf 100067235512366) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 134702859493557) (lf 1108015258624950299) (lf 134702859493557) (lf 134702859493557)) (lf 2056415) (lf 141304359002353)) (node (node (lf 29139004497941) (lf 1130537656016338952) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564827) (lf 1153056759033544792) (lf 1564827) (lf 1564827)) (lf 7852564517) (lf 3244337)) (node (node (lf 119309428007061) (lf 882790749182656534) (lf 119309428007061) (lf 119309428007061)) (lf 1761415) (lf 139104127590573) (lf 3375485)) (node (node (lf 103915728511117) (lf 1071953478740197424) (lf 103915728511117) (lf 103915728511117)) (lf 16309215443) (lf 139104664461493) (lf 1671244)))) (node (node (node (node (lf 1161938600137375748) (lf 117659421818926) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 97318524510375) (lf 107762542051396) (lf 97318524510375) (lf 97318524510375)) (lf 1098999269854691476) (lf 1144050110474928310)) (node (node (lf 42334217805837) (lf 123158993305676) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855654) (lf 9076861015148939018260) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 2072797) (lf 3416479)) (node (node (lf 1237015) (lf 1130522263121756172) (lf 1237015) (lf 1237015)) (lf 12953559213) (lf 16577798375) (lf 3195205)) (node (node (lf 4362313753) (lf 137999715794980) (lf 4362313753) (lf 4362313753)) (lf 128107668906181) (lf 17114734831) (lf 105563317338136))) (node (node (node (lf 9463472261) (lf 138550679928886) (lf 9463472261) (lf 9463472261)) (node (lf 1369155863667154990) (lf 138004279394384) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 16577650839) (lf 1024123)) (node (node (lf 1171471) (lf 9298239987019668127816) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 9076861023945032040484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510338129) (lf 3244303)) (node (node (lf 963870385950048390) (lf 85221681266702) (lf 963870385950048390) (lf 963870385950048390)) (lf 12953575599) (lf 1080992019110461640) (lf 3490145)) (node (node (lf 1324114369164197927) (lf 1130511269750145062) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 100344237589254090412032012) (lf 62129722695761) (lf 7527136356769936703512))) (node (node (node (lf 2617434119) (lf 139652339056726) (lf 2617434119) (lf 2617434119)) (node (lf 12282388627) (lf 140754334449752) (lf 12282388627) (lf 12282388627)) (lf 15101272217) (lf 9445872513899808129212)) (node (node (lf 96766553849992) (lf 882790748243132424) (lf 96766553849992) (lf 96766553849992)) (node (lf 101717040857240) (lf 9076861041537218084932) (lf 101717040857240) (lf 101717040857240)) (lf 1925351) (lf 3227943)) (node (node (lf 3825410057) (lf 972862741596012564) (lf 3825410057) (lf 3825410057)) (lf 1459208065542299652) (lf 68726792233005) (lf 3342703)) (node (node (lf 1053937981860438154) (lf 828759098861748272) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 53331750395977) (lf 1153054011731837160) (lf 112160655638556))) (node (node (node (lf 1188989885655097350) (lf 100067638165556) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 134702859460757) (lf 140753327317100) (lf 134702859460757) (lf 134702859460757)) (lf 1728667) (lf 141304358904001)) (node (node (lf 86321931657363) (lf 698139315498287116) (lf 86321931657363) (lf 86321931657363)) (node (lf 2056371) (lf 9076897092324469669996) (lf 2056371) (lf 2056371)) (lf 15638241477) (lf 3424565)) (node (node (lf 972878684850667668) (lf 1130531059885998102) (lf 972878684850667668) (lf 972878684850667668)) (lf 48933703852101) (lf 8855504637150434525356) (lf 3473789)) (node (node (lf 8707709976289488486564) (lf 1107982275759226928) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14564352149) (lf 8523800691) (lf 2064508)))) (node (node (node (node (lf 1204359) (lf 100067638165556) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 1044942876092203076) (lf 131403384938639) (lf 131403384938639)) (lf 1761367) (lf 7986913337)) (node (node (lf 10537246859) (lf 7527082324569524437036) (lf 10537246859) (lf 10537246859)) (node (lf 135802505339063) (lf 1153056754604359702) (lf 135802505339063) (lf 135802505339063)) (lf 16980353181) (lf 3547567)) (node (node (lf 84023517546404981246148614) (lf 1130533258238197772) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12685058205) (lf 1958119) (lf 3342661)) (node (node (lf 1297089473536032792) (lf 1130531060825522212) (lf 1297089473536032792) (lf 1297089473536032792)) (lf 1044953874296242312) (lf 16040943791) (lf 123155503644696))) (node (node (node (lf 10000375941) (lf 117660629778496) (lf 10000375941) (lf 10000375941)) (node (lf 132503030849709) (lf 138004682096720) (lf 132503030849709) (lf 132503030849709)) (lf 6510288983) (lf 2056435)) (node (node (lf 148437156880390) (lf 1130480481410842632) (lf 148437156880390) (lf 148437156880390)) (node (lf 4362543159) (lf 1071953475720052784) (lf 4362543159) (lf 4362543159)) (lf 141302345490649) (lf 3162391)) (node (node (lf 31337759301653) (lf 1062934733740933134) (lf 31337759301653) (lf 31337759301653)) (lf 17114325167) (lf 1925227) (lf 3342691)) (node (node (lf 100617059360903) (lf 1130522264866586662) (lf 100617059360903) (lf 100617059360903)) (lf 130305886822541) (lf 13577312605488510992464) (lf 95667980976156))) (node (node (node (lf 1122439) (lf 95669054717996) (lf 1122439) (lf 1122439)) (node (lf 31339638464533) (lf 1130534363923857512) (lf 31339638464533) (lf 31339638464533)) (lf 778315) (lf 14093884496544902398014)) (node (node (lf 11812323464) (lf 972862740790706184) (lf 11812323464) (lf 11812323464)) (node (lf 94905178124558540946620442) (lf 1062977062656868432) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1876069) (lf 3375405)) (node (node (lf 84122774184073) (lf 1062934734143586324) (lf 84122774184073) (lf 84122774184073)) (lf 13758963909) (lf 132507057873069) (lf 3482023)) (node (node (lf 59926672416781) (lf 96767425773616) (lf 59926672416781) (lf 59926672416781)) (lf 1513262256791060552) (lf 16577896691) (lf 9298023790048298139676))) (node (node (node (lf 10268778629) (lf 123157382692916) (lf 10268778629) (lf 10268778629)) (node (lf 9002857885867424759956) (lf 1130538762373087342) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1810525) (lf 141304224555201)) (node (node (lf 10537312403) (lf 1130493675819008012) (lf 10537312403) (lf 10537312403)) (lf 9224227824150015983770) (lf 15906676901) (lf 3211577)) (node (node (lf 237595) (lf 1130534358420930582) (lf 237595) (lf 237595)) (lf 48933166948361) (lf 1957999) (lf 3383707)) (node (node (lf 1433647) (lf 1130511270958104632) (lf 1433647) (lf 1433647)) (lf 14832836805) (lf 7986798647) (lf 100067101294636)))) (node (node (node (node (lf 1409359877) (lf 123157382692916) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959783715651726) (lf 1071964473856475204) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 14967054551) (lf 7852597337)) (node (node (lf 11610988677) (lf 8855355984270085161004) (lf 11610988677) (lf 11610988677)) (node (lf 135801968418983) (lf 882795692287361060) (lf 135801968418983) (lf 135801968418983)) (lf 8523604055) (lf 3260681)) (node (node (lf 118207768879239) (lf 1107970729880502284) (lf 118207768879239) (lf 118207768879239)) (lf 16980091037) (lf 1892519) (lf 3178833)) (node (node (lf 1315106070263537668) (lf 1130534359360454692) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 13758980235) (lf 9372026984762366017710) (lf 94568200896536))) (node (node (node (lf 13221666949) (lf 139650862661696) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607917) (lf 1044953871208480856) (lf 132504104607917) (lf 132504104607917)) (lf 6510288969) (lf 14020088513050675347516)) (node (node (lf 1171591) (lf 698140414741495816) (lf 1171591) (lf 1171591)) (node (lf 4362543129) (lf 8781713125362212110384) (lf 4362543129) (lf 4362543129)) (lf 140752589668568) (lf 3211553)) (node (node (lf 5972893719) (lf 738675560972320788) (lf 5972893719) (lf 5972893719)) (lf 141300197695665) (lf 15772246187) (lf 3309929)) (node (node (lf 1035927981531652230) (lf 1130533259983028262) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 8707854107422429315212) (lf 132507192107241) (lf 112160655638556))) (node (node (node (lf 11208417415) (lf 112161729380396) (lf 11208417415) (lf 11208417415)) (node (lf 93091568025198314593337380) (lf 1071986464089030764) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 2056413) (lf 9445881521099734106334)) (node (node (lf 10134659219) (lf 1062934733338279944) (lf 10134659219) (lf 10134659219)) (node (lf 1548443) (lf 1108015258624950352) (lf 1548443) (lf 1548443)) (lf 7047258149) (lf 3522861)) (node (node (lf 119307280507017) (lf 738675561106538518) (lf 119307280507017) (lf 119307280507017)) (lf 1761481) (lf 139104396091597) (lf 3449251)) (node (node (lf 130304007577771) (lf 1044931880975925296) (lf 130304007577771) (lf 130304007577771)) (lf 12396716473473078755400) (lf 8389566517) (lf 1474612))) (node (node (node (lf 1006739467) (lf 131953610063926) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 738665111048454152) (lf 1499191) (lf 1499191)) (lf 8389369933) (lf 1157564759124213952)) (node (node (lf 99516071190661) (lf 1130500272888872972) (lf 99516071190661) (lf 99516071190661)) (lf 8389140541) (lf 1892455) (lf 3473723)) (node (node (lf 1286173) (lf 1130500274499485732) (lf 1286173) (lf 1286173)) (lf 57729796874249) (lf 110621361578709332567834670) (lf 3539327)) (node (node (lf 61026184060967) (lf 1044936279022436408) (lf 61026184060967) (lf 61026184060967)) (lf 14564237461) (lf 140204310421687) (lf 123156845821996))))) (node (node (node (node (node (lf 155653) (lf 100067235512366) (lf 155653) (lf 155653)) (node (lf 34637770711055) (lf 1130534360702631992) (lf 34637770711055) (lf 34637770711055)) (lf 16443285653) (lf 1144050111280365750)) (node (node (lf 13624270987) (lf 123158724870216) (lf 13624270987) (lf 13624270987)) (node (lf 34638307581975) (lf 738668409583337486) (lf 34638307581975) (lf 34638307581975)) (lf 16980386013) (lf 3195139)) (node (node (lf 12147990677) (lf 85221547048972) (lf 12147990677) (lf 12147990677)) (lf 8389107757) (lf 7449927719) (lf 3522881)) (node (node (lf 990895282651873428) (lf 90165322481691) (lf 990895282651873428) (lf 990895282651873428)) (lf 15638143177) (lf 16175194347) (lf 95667712540696))) (node (node (node (lf 2483200005) (lf 112162400469046) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446959) (lf 118757658394704) (lf 62126769446959) (lf 62126769446959)) (lf 14430134423) (lf 1693418338862694456)) (node (node (lf 95118293049477) (lf 7896107289032050409536) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651925142) (lf 1098968476817162276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 17114587351) (lf 3195149)) (node (node (lf 963870386017198226) (lf 1130504671069667342) (lf 963870386017198226) (lf 963870386017198226)) (lf 8523341879) (lf 132506789404873) (lf 3408225)) (node (node (lf 125356406513796) (lf 1130500274633703462) (lf 125356406513796) (lf 125356406513796)) (lf 44535388872717) (lf 62129856913489) (lf 7527046284777389129752))) (node (node (node (lf 2617319431) (lf 139651667968076) (lf 2617319431) (lf 2617319431)) (node (lf 3691421747) (lf 1130534362850115672) (lf 3691421747) (lf 3691421747)) (lf 123709622509769) (lf 141304224719037)) (node (node (lf 11879440525) (lf 792718755695558664) (lf 11879440525) (lf 11879440525)) (node (lf 106115288703129) (lf 1107986671322398776) (lf 106115288703129) (lf 106115288703129)) (lf 1892581) (lf 3326245)) (node (node (lf 5972893717) (lf 1130504671472320532) (lf 5972893717) (lf 5972893717)) (lf 1153027620096901296) (lf 68727060930637) (lf 3162479)) (node (node (lf 15772000427) (lf 1107976778201088038) (lf 15772000427) (lf 15772000427)) (lf 1826959) (lf 141303419347177) (lf 139648446742556))) (node (node (node (lf 9740205143286557491204) (lf 109962840309806) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716973625493) (lf 1108015261108060268) (lf 101716973625493) (lf 101716973625493)) (lf 1826971) (lf 141304359002337)) (node (node (lf 29139004465157) (lf 1130538755527983112) (lf 29139004465157) (lf 29139004465157)) (node (lf 2056383) (lf 8781713156148537688168) (lf 2056383) (lf 2056383)) (lf 6778560549) (lf 3309873)) (node (node (lf 119309428007049) (lf 137998776270870) (lf 119309428007049) (lf 119309428007049)) (lf 1892487) (lf 139104127393965) (lf 3391869)) (node (node (lf 103915460010125) (lf 1130534360165761072) (lf 103915460010125) (lf 103915460010125)) (lf 14430134419) (lf 16980549813) (lf 1753174)))) (node (node (node (node (lf 1106053) (lf 131953073193006) (lf 1106053) (lf 1106053)) (node (lf 105015240155303) (lf 138001863278660) (lf 105015240155303) (lf 105015240155303)) (lf 1098997070428668052) (lf 9372058511608756486326)) (node (node (lf 9887797112474035109892) (lf 131955086458956) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93696104730989123407855638) (lf 738672807629848598) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1810589) (lf 3449251)) (node (node (lf 47832447000599) (lf 1044920335097200652) (lf 47832447000599) (lf 47832447000599)) (lf 12953559197) (lf 1908967) (lf 3227973)) (node (node (lf 6509797401) (lf 972867689868099620) (lf 6509797401) (lf 6509797401)) (lf 119310502109321) (lf 140203907735727) (lf 109961363914776))) (node (node (node (lf 10000343173) (lf 139650191573046) (lf 10000343173) (lf 10000343173)) (node (lf 1369155863667154988) (lf 129752774836304) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 9076798002144061571222) (lf 1040507)) (node (node (lf 1215997189164187654) (lf 96767426125872) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1515577) (lf 9076861025044543668262) (lf 1515577) (lf 1515577)) (lf 6510321745) (lf 3260687)) (node (node (lf 1253401) (lf 137998239399950) (lf 1253401) (lf 1253401)) (lf 17114341567) (lf 128108541542600) (lf 3514795)) (node (node (lf 1324114368627269638) (lf 91269867634726) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 100344827939109294114947084) (lf 62129722695729) (lf 9298023787849274884120))) (node (node (node (lf 9597689991) (lf 138554572243056) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 1062977065811017832) (lf 16308953267) (lf 16308953267)) (lf 14564270233) (lf 9335178535360133824700)) (node (node (lf 9530605704) (lf 1130511267736879112) (lf 9530605704) (lf 9530605704)) (node (lf 105565532897432) (lf 1044953867785797712) (lf 105565532897432) (lf 105565532897432)) (lf 1990887) (lf 3260711)) (node (node (lf 5972893705) (lf 1130522263658627092) (lf 5972893705) (lf 5972893705)) (lf 11953940561512800755716) (lf 110016382146554406048989228) (lf 3375473)) (node (node (lf 1417261) (lf 1130504673351368752) (lf 1417261) (lf 1417261)) (lf 62127843418185) (lf 1085498367919587504) (lf 7527046286976412385308))) (node (node (node (lf 1188989885655097348) (lf 105565196386356) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 134702322458773) (lf 1099009161364930670) (lf 134702322458773) (lf 134702322458773)) (lf 2056395) (lf 141304358772929)) (node (node (lf 99516071190675) (lf 1130484879725854732) (lf 99516071190675) (lf 99516071190675)) (node (lf 1400987) (lf 1153056760375722092) (lf 1400987) (lf 1400987)) (lf 15638241445) (lf 3359031)) (node (node (lf 972878684850667656) (lf 1062934734277804054) (lf 972878684850667656) (lf 972878684850667656)) (lf 57729796874309) (lf 9298240007368015970476) (lf 3506557)) (node (node (lf 8707655931444491223180) (lf 1130538758212337712) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16443400389) (lf 7986896951) (lf 2080894)))) (node (node (node (node (lf 80273610948740) (lf 105565196386356) (lf 80273610948740) (lf 80273610948740)) (node (lf 7010555477762724118670) (lf 1130531062973005892) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 65426915254295) (lf 7986815065)) (node (node (lf 11610988683) (lf 7527091331768779194412) (lf 11610988683) (lf 11610988683)) (node (lf 101717107859607) (lf 747687703466000420) (lf 101717107859607) (lf 101717107859607)) (lf 1826911) (lf 3178761)) (node (node (lf 100615582834835) (lf 1071941932861472780) (lf 100615582834835) (lf 100615582834835)) (lf 16980091061) (lf 16040911015) (lf 3391821)) (node (node (lf 1351717) (lf 1062939682415673380) (lf 1351717) (lf 1351717)) (lf 1663051) (lf 17114718439) (lf 131951596797976))) (node (node (node (lf 11074117765) (lf 123158187999296) (lf 11074117765) (lf 11074117765)) (node (lf 12953460911) (lf 138005084799056) (lf 12953460911) (lf 12953460911)) (lf 53332287348761) (lf 2056427)) (node (node (lf 11745222795) (lf 698136016694919176) (lf 11745222795) (lf 11745222795)) (node (lf 3825655833) (lf 9076770958549554233392) (lf 3825655833) (lf 3825655833)) (lf 141302345474265) (lf 3211543)) (node (node (lf 48929945346069) (lf 1130533258372415502) (lf 48929945346069) (lf 48929945346069)) (lf 1581121) (lf 7449976939) (lf 3178857)) (node (node (lf 126456052433063) (lf 1044926383417786406) (lf 126456052433063) (lf 126456052433063)) (lf 1062970472097464516) (lf 13577312605488510992432) (lf 98966515908636))) (node (node (node (lf 10134610055) (lf 98967589650476) (lf 10134610055) (lf 10134610055)) (node (lf 64325255864357) (lf 1130537662458789992) (lf 64325255864357) (lf 64325255864357)) (lf 1827037) (lf 14093884496544365527102)) (node (node (lf 11812307080) (lf 1130522262853320712) (lf 11812307080) (lf 11812307080)) (node (lf 1564861) (lf 1071984262045827152) (lf 1564861) (lf 1564861)) (lf 7315726437) (lf 3391789)) (node (node (lf 101715094462613) (lf 1130533258775068692) (lf 101715094462613) (lf 101715094462613)) (lf 13490495621) (lf 139104127639725) (lf 3252619)) (node (node (lf 59926403915789) (lf 138000521101360) (lf 59926403915789) (lf 59926403915789)) (lf 1513271052884082760) (lf 16577880275) (lf 9298077833243826683932))) (node (node (node (lf 13490004101) (lf 139650057355316) (lf 13490004101) (lf 13490004101)) (node (lf 9002839869819446395028) (lf 1130538762775740532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510321741) (lf 141303419248833)) (node (node (lf 86321931657349) (lf 747682759690207244) (lf 86321931657349) (lf 86321931657349)) (lf 4362575925) (lf 16443547845) (lf 3309881)) (node (node (lf 1286299) (lf 747687708499165220) (lf 1286299) (lf 1286299)) (lf 57729259970569) (lf 62129856929839) (lf 3408255)) (node (node (lf 26941189349415) (lf 101160438923291) (lf 26941189349415) (lf 26941189349415)) (lf 16443482329) (lf 7986667575) (lf 105564659515436)))) (node (node (node (node (lf 2483101701) (lf 131953475846196) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715618958) (lf 1130534361507938372) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 122610110881943) (lf 7852597305)) (node (node (lf 13758472325) (lf 9371864818334892130348) (lf 13758472325) (lf 13758472325)) (node (lf 135802505322663) (lf 972867685371740196) (lf 135802505322663) (lf 135802505322663)) (lf 15101321431) (lf 3293449)) (node (node (lf 118209782161559) (lf 1130538755796418572) (lf 118209782161559) (lf 118209782161559)) (lf 1564735) (lf 1908841) (lf 3211601)) (node (node (lf 125906229436549) (lf 1098968479434702884) (lf 125906229436549) (lf 125906229436549)) (lf 1925323) (lf 1974385) (lf 105563317338136))) (node (node (node (lf 13221798021) (lf 131954818023496) (lf 13221798021) (lf 13221798021)) (node (lf 16174686381) (lf 1130531064315183192) (lf 16174686381) (lf 16174686381)) (lf 6510288921) (lf 14020088513050675216444)) (node (node (lf 1433743) (lf 738675560167014408) (lf 1433743) (lf 1433743)) (node (lf 11511056563710617616408) (lf 9076861030542101807152) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 140752589652184) (lf 3178789)) (node (node (lf 31337759301641) (lf 1130493676355878932) (lf 31337759301641) (lf 31337759301641)) (lf 869299194305118384) (lf 9224444023324234301610) (lf 3342697)) (node (node (lf 3154485291) (lf 1071947981182058534) (lf 3154485291) (lf 3154485291)) (lf 1062970472097415308) (lf 141303419363565) (lf 117658213859356))) (node (node (node (lf 1237127) (lf 123156845821996) (lf 1237127) (lf 1237127)) (node (lf 93091568025198314593337364) (lf 1130534364192292972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1810587) (lf 9445881521099733975230)) (node (node (lf 14161207443) (lf 1130533257969762312) (lf 14161207443) (lf 14161207443)) (node (lf 2056381) (lf 140753326932048) (lf 2056381) (lf 2056381)) (lf 7315693637) (lf 3457327)) (node (node (lf 119309428007063) (lf 1130493676490096662) (lf 119309428007063) (lf 119309428007063)) (lf 1892553) (lf 139104396091565) (lf 3506553)) (node (node (lf 103915728511141) (lf 1130531061630828592) (lf 103915728511141) (lf 103915728511141)) (lf 1761491) (lf 16980549875) (lf 1490998))) (node (node (node (lf 2885804043) (lf 109964048269376) (lf 2885804043) (lf 2885804043)) (node (lf 31339772698647) (lf 9076861008551869251592) (lf 31339772698647) (lf 31339772698647)) (lf 6241755165) (lf 9482770506746634698944)) (node (node (lf 10268876933) (lf 828747552983023628) (lf 10268876933) (lf 10268876933)) (lf 4094074925) (lf 7449944167) (lf 3522875)) (node (node (lf 1946329101) (lf 828752501791981604) (lf 1946329101) (lf 1946329101)) (lf 57730333745161) (lf 13503521126143666995246) (lf 85772107743256)) (node (node (lf 61027123601455) (lf 1130531062167699512) (lf 61027123601455) (lf 61027123601455)) (lf 16443449493) (lf 140204310323415) (lf 131952938975276))))) (node (node (node (node (node (lf 90119) (lf 105564793733166) (lf 90119) (lf 90119)) (node (lf 61026049777679) (lf 1130537659237564472) (lf 61026049777679) (lf 61026049777679)) (lf 1098999269854691524) (lf 1144050111280234678)) (node (node (lf 7453250302387237781643) (lf 131954818023496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424633159703) (lf 9076861011850404134926) (lf 65424633159703) (lf 65424633159703)) (lf 15101304989) (lf 3219847)) (node (node (lf 12147925125) (lf 137998105182220) (lf 12147925125) (lf 12147925125)) (lf 8389107741) (lf 7986798631) (lf 3547567)) (node (node (lf 990895282651873420) (lf 90170356006948) (lf 990895282651873420) (lf 990895282651873420)) (lf 14564270217) (lf 140203907735783) (lf 98966247473176))) (node (node (node (lf 4630683653) (lf 117659958689846) (lf 4630683653) (lf 4630683653)) (node (lf 62126769446957) (lf 138003205521488) (lf 62126769446957) (lf 62126769446957)) (lf 16577716439) (lf 1693418338057388088)) (node (node (lf 112711552966797) (lf 9298077853035035983936) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076626847213796245654) (lf 1107975676206120996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2089183) (lf 3244301)) (node (node (lf 7896026202252887867526) (lf 882790748645785614) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8523341871) (lf 1080992019110461640) (lf 3440993)) (node (node (lf 1026919682631049348) (lf 1130504672680280102) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 59928820162573) (lf 62129856913457) (lf 6715425574329711493144))) (node (node (node (lf 1543626759) (lf 131955757547606) (lf 1543626759) (lf 1543626759)) (node (lf 12282405043) (lf 1130537661385048152) (lf 12282405043) (lf 12282405043)) (lf 119311441666201) (lf 9445872513900345131196)) (node (node (lf 11879440521) (lf 1130500272620437512) (lf 11879440521) (lf 11879440521)) (node (lf 105565532897460) (lf 9076861034940148318264) (lf 105565532897460) (lf 105565532897460)) (lf 1925349) (lf 3162407)) (node (node (lf 31337759285257) (lf 882790749048438804) (lf 31337759285257) (lf 31337759285257)) (lf 1613893) (lf 68727060930605) (lf 3211631)) (node (node (lf 11745452171) (lf 1130538757541249062) (lf 11745452171) (lf 11745452171)) (lf 1958031) (lf 141303419347121) (lf 94568469331996))) (node (node (node (lf 1188989884648439812) (lf 112161863598126) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134702591025317) (lf 1108015258960576620) (lf 134702591025317) (lf 134702591025317)) (lf 1728715) (lf 141304359002305)) (node (node (lf 10182728842672787832836) (lf 140754333794312) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1466539) (lf 9076861061328427384936) (lf 1466539) (lf 1466539)) (lf 15906709733) (lf 3375413)) (node (node (lf 828746454143238280) (lf 1130522263792844822) (lf 828746454143238280) (lf 828746454143238280)) (lf 126458200129670) (lf 9298240007368016167116) (lf 3416479)) (node (node (lf 130303739076749) (lf 1098975076504469552) (lf 130303739076749) (lf 130303739076749)) (lf 14564352197) (lf 1135041812513980596) (lf 1835104)))) (node (node (node (node (lf 1204357) (lf 138550143057966) (lf 1204357) (lf 1204357)) (node (lf 97318524477583) (lf 972885282054144068) (lf 97318524477583) (lf 97318524477583)) (lf 1098999269451923604) (lf 7986913385)) (node (node (lf 9887797121270128132100) (lf 139651667968076) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101717107957927) (lf 1153022669743390742) (lf 101717107957927) (lf 101717107957927)) (lf 16980353229) (lf 3482023)) (node (node (lf 10256632912558071889926) (lf 1130531059214909452) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 16980123837) (lf 15638257831) (lf 3260741)) (node (node (lf 6510092317) (lf 1130522264732368932) (lf 6510092317) (lf 6510092317)) (lf 128106595131529) (lf 16175194287) (lf 112160387203096))) (node (node (node (lf 11074084997) (lf 109964048269376) (lf 11074084997) (lf 11074084997)) (node (lf 106114751783085) (lf 138004547862608) (lf 106114751783085) (lf 106114751783085)) (lf 1777753) (lf 2072827)) (node (node (lf 148435076464646) (lf 129752774959212) (lf 148435076464646) (lf 148435076464646)) (node (lf 31339772813337) (lf 1044931877553176624) (lf 31339772813337) (lf 31339772813337)) (lf 6510288977) (lf 3195157)) (node (node (lf 1677910037) (lf 1044920335231418382) (lf 1677910037) (lf 1677910037)) (lf 12819292335) (lf 131957033582792) (lf 3195235)) (node (node (lf 1324114369164140550) (lf 137999850012710) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 112713566560397) (lf 62129722499121) (lf 1277980))) (node (node (node (lf 10134560903) (lf 139654083887216) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 1130533264412213352) (lf 1482805) (lf 1482805)) (lf 1008925627905540248) (lf 2089087)) (node (node (lf 96766553849992) (lf 85221278613512) (lf 96766553849992) (lf 96766553849992)) (node (lf 105565532881048) (lf 1108004263508508752) (lf 105565532881048) (lf 105565532881048)) (lf 1990891) (lf 3309863)) (node (node (lf 5973155865) (lf 1044920335634071572) (lf 5973155865) (lf 5973155865)) (lf 1459221259681832964) (lf 139104396091627) (lf 3408241)) (node (node (lf 26941055082509) (lf 882802294390292528) (lf 26941055082509) (lf 26941055082509)) (lf 62128917192781) (lf 1990771) (lf 8855220867485170778140))) (node (node (node (lf 10268778631) (lf 109963242962996) (lf 10268778631) (lf 10268778631)) (node (lf 6936804533563976614036) (lf 1130537662861443182) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1663131) (lf 141304224686305)) (node (node (lf 10268876947) (lf 698140415009931276) (lf 10268876947) (lf 10268876947)) (lf 2056363) (lf 16443613413) (lf 3408183)) (node (node (lf 972878684850651272) (lf 1130533258909286422) (lf 972878684850651272) (lf 972878684850651272)) (lf 44535120437257) (lf 9298226494919463764140) (lf 3539325)) (node (node (lf 8707709976289488486540) (lf 140749300785200) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14161584277) (lf 8523800663) (lf 95669054717996)))) (node (node (node (node (lf 1089541) (lf 112162266251316) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715651750) (lf 1062957274601717828) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14564384979) (lf 7986815033)) (node (node (lf 13758472331) (lf 7527172396562072010796) (lf 13758472331) (lf 13758472331)) (node (lf 135802102669479) (lf 792723699739787300) (lf 135802102669479) (lf 135802102669479)) (lf 6510338135) (lf 3211529)) (node (node (lf 118207768879251) (lf 1130534357749841932) (lf 118207768879251) (lf 118207768879251)) (lf 12684992669) (lf 2023655) (lf 3490125)) (node (node (lf 1315079681447600132) (lf 1130533259848810532) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 5167996939) (lf 16040911023) (lf 138548666662936))) (node (node (node (lf 13221601413) (lf 131954281152576) (lf 13221601413) (lf 13221601413)) (node (lf 16174686383) (lf 138005219033168) (lf 16174686383) (lf 16174686383)) (lf 5973401673) (lf 2072701)) (node (node (lf 1171595) (lf 1130481580922486792) (lf 1171595) (lf 1171595)) (node (lf 4362543157) (lf 8707908134668730171440) (lf 4362543157) (lf 4362543157)) (lf 123709958095064) (lf 3277079)) (node (node (lf 1677910025) (lf 1071941932995690510) (lf 1677910025) (lf 1677910025)) (lf 4362543153) (lf 16040960235) (lf 3211625)) (node (node (lf 126455515504774) (lf 1130531060959739942) (lf 126455515504774) (lf 126455515504774)) (lf 990904631520952460) (lf 13577312605488510795824) (lf 100066027552796))) (node (node (node (lf 11208351879) (lf 100067101294636) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864341) (lf 1130538761970434152) (lf 64325255864341) (lf 64325255864341)) (lf 1810643) (lf 141304358953199)) (node (node (lf 1204243) (lf 1044920334828765192) (lf 1204243) (lf 1204243)) (node (lf 1548467) (lf 1108013059601662032) (lf 1548467) (lf 1548467)) (lf 7852597349) (lf 3457325)) (node (node (lf 119307280507029) (lf 1071941933398343700) (lf 119307280507029) (lf 119307280507029)) (lf 13758931077) (lf 132507057823949) (lf 3408249)) (node (node (lf 90673421238059478307651596) (lf 972874286937866288) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 1513271053890756684) (lf 9224480056519836713138) (lf 1409068))) (node (node (node (lf 13490135177) (lf 105565330604086) (lf 13490135177) (lf 13490135177)) (node (lf 9002857884217955877012) (lf 140754334679156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8389402717) (lf 1157564759124345056)) (node (node (lf 99516339658901) (lf 1130494775330652172) (lf 99516339658901) (lf 99516339658901)) (lf 4362575917) (lf 16443547813) (lf 3359035)) (node (node (lf 1269907) (lf 1130494776941264932) (lf 1269907) (lf 1269907)) (lf 57730333810761) (lf 69826572574767) (lf 3441023)) (node (node (lf 61026184060971) (lf 138001057972280) (lf 61026184060971) (lf 61026184060971)) (lf 14832836757) (lf 69826975031351) (lf 112161729380396)))) (node (node (node (node (lf 4630585349) (lf 138550545711156) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 1130537660042870852) (lf 1450033) (lf 1450033)) (lf 16577667287) (lf 7852466233)) (node (node (lf 11611119757) (lf 7084369475098456277038) (lf 11611119757) (lf 11611119757)) (node (lf 135801968320663) (lf 1044925280483409956) (lf 135801968320663) (lf 135801968320663)) (lf 1843423) (lf 3326217)) (node (node (lf 118209782145159) (lf 738675560569667598) (lf 118209782145159) (lf 118209782145159)) (lf 4362592303) (lf 7047274569) (lf 3244369)) (node (node (lf 98967590576260) (lf 1130537657895387172) (lf 98967590576260) (lf 98967590576260)) (lf 1663115) (lf 62129856946281) (lf 109961363914776))) (node (node (node (lf 1105927) (lf 117661435084876) (lf 1105927) (lf 1105927)) (node (lf 16174817457) (lf 1062968269717995608) (lf 16174817457) (lf 16174817457)) (lf 15101272279) (lf 14020088513050138345532)) (node (node (lf 11745222795) (lf 1130493675550572552) (lf 11745222795) (lf 11745222795)) (node (lf 106115288719541) (lf 972878680488017976) (lf 106115288719541) (lf 106115288719541)) (lf 843877) (lf 3195173)) (node (node (lf 48929945346057) (lf 747682760227078164) (lf 48929945346057) (lf 48929945346057)) (lf 1153027620231151800) (lf 1941613) (lf 3195245)) (node (node (lf 7181033515) (lf 1130534359494672422) (lf 7181033515) (lf 7181033515)) (lf 1958091) (lf 141303419363561) (lf 123155772080156))) (node (node (node (lf 1368199) (lf 131952938975276) (lf 1368199) (lf 1368199)) (node (lf 101716973740197) (lf 1099008061853302892) (lf 101716973740197) (lf 101716973740197)) (lf 1827027) (lf 9445881521099197104318)) (node (node (lf 7748434236364146507923) (lf 1071941932593037320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 9076861052532334362712) (lf 1564851) (lf 1564851)) (lf 7315693605) (lf 3178801)) (node (node (lf 101715094446217) (lf 747682760361295894) (lf 101715094446217) (lf 101715094446217)) (lf 1646727) (lf 132507057627309) (lf 3187075)) (node (node (lf 97318390243469) (lf 1062946279485440048) (lf 97318390243469) (lf 97318390243469)) (lf 1990867) (lf 139104664576181) (lf 1572928))) (node (node (node (lf 80396297311661228071944203) (lf 112163071557696) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 65424767508519) (lf 738667310071709708) (lf 65424767508519) (lf 65424767508519)) (lf 8389369885) (lf 1157564758318907584)) (node (node (lf 12147957909) (lf 1130504670935449612) (lf 12147957909) (lf 12147957909)) (lf 4094074909) (lf 7986815079) (lf 3350935)) (node (node (lf 85837127663780156267462668) (lf 1130504672546062372) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 14564270277) (lf 13503584177088541540398) (lf 7379400274593406222360)) (node (node (lf 61026184060943) (lf 1062950677531951160) (lf 61026184060943) (lf 61026184060943)) (lf 16443482309) (lf 140204310323383) (lf 138550008840236))))))
set_option maxRecDepth 524288 in
private def p21817 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a645ab8a8d037206dc021813f04f60a5c0f9806b154e1a5c34f869d0d2a10543b086ff0e421d7c397870b0e961b943598113000a14343088aa5155213a45ea8c070a520e0454b859d0b7e2a6c1148aa3069a150c28185eb0af50726550826b166e2a846048a9d0a1a262c30c861f15522a9c55284e90ba62ebc26881c9073a14f229dc3c701a5100e5ca870a87e3007c270429b803e0d3a135c27b18122a740a8850d0c32187c5548aa7154a0a7c14d829d09d2174c54684d1008601ac34b86950ec21d7c38586b304d6044c2098c0f06ce007c606426b8ba6262c4c380d91512100c1f88423084e11c429d82f304d619142f343f18ba6180c32c839d07e211c2607c50d08260d9c1a78c0d87022a6a604c50d070a0d9c210841f151a2a9c0218bff0d3e1a7437f87210e961b3c6048a950a0e0a1c0d74c0b84f62caa604c50d070a0d9c20f8aa7036e14bc0f9859d0b1e2a8c29a85030af917ae2f584c2980f143c2e48528980b143c5ab4c039546300632b8aa897fb007c00d8bfc97ff01ac0338131003e2ff654483fb15352e7609e827d173a01aa5fdc5bf15512fe60fc81ac97eb140409f806915521a7c34e86ff0e421cf436785230b3a167c5fa8aa297ef1b145524bf5835e2f840d6827b154e07cc5f9c5110cae2ebc267c4cf0b35107600f834c8833107420c847097e307ec0d64bef8a02130a270c4e1069d2fb630f8aa497d7110c5aa4be98ba613d42684be780822a125f2c043022600140344be3826e01a25f0c287178d2f7e310861b153209a45524bdd803a006453f4bdb8e421a725ecc15b009e01e25ebc5170553014c1b342a7854e0b7c1544111808e04425eac4e90a592f4e023807b00152f46029851308360d9a5e7c1f9015b06b405686cb179b1d543554bcb88420d9a5e4c00f001a04825e3c501009606ba13cc6cd0e921ada13ac27905ae09d25e2c481093a12da595c05f16552f0e07c848d08152ce624f84b88253129c2c5865a824b0ccc59c40138252004c0924bc1806a067a084c0db021115c62408449096d15b62b884c70ad91d4e3b586d78ea61b5a36dc7070db5069e27c81a6977f12340c143ef87de11c25dec5d3177713d42f34bb981b6048a5dbc4c5098e166a0c3c175030d2ece37f873c8dab2ecc36a4bb589e21d42559c02103aa06620c3c48d030d2ac625184708c1718c4317867a8c0f181c266860a955f2ac4559859f155d2ece3b38774975b03cc5d644bd8a3206ea25dc4bd08aa12ea37ec77b05a61c1c37e4bb1851a1ddc378c75b0de12ebe28886570c092eb62468af0975705d40c34ba9838600525d3c27f035d2e96195833c97470f7c2eb4ba184ee0b3a5cfc137050e018c5cec1af17372bf434a4b9980f201340684b9780ce1afe35f8b958ec21a5a371c7550dc52e4e29181ad17232bf439a46df8ebe1b7a5c7c75f0d292e364f4860f13d92e2e3078a3692b3281c12989589713134431985d508e12e1e2848528970b1d7c3414b8388921a025c0c31f06711d663b486250d1b1a343ac4b7f85f618ea31cc4770c712df622e846f076d2dee13f88788c7718ac31d46398c5618e25bcc5090a4d2dde28a84d096eb13641b6834c96e7127c25b402584a6136c012819a96e317943244b6f89120d4c1db4b6d8c621294300865c96d717842ee84d096d318b42f7865096cf0c142a5863e96cb0cb432f464b891e192a5b1c62f0c92192c2e984ef09a12d860048005074a02325afc02f09ee0d1613381a486870d1416a83428d0f002c342c6870d092d7657a8722962b08bc58a4b5b866619825acc4db03312d5e14a81b896ab0f742164b53883e0d9a5a8c50f036d2d3e274852895af145c2e982990c112b3612682f2958b12241dc4ac1959a2afc560861515892b365a78acd0c322b5a5a7c6210c2e2b3a5a6c0db024d19863188660969700f400a49398ec21aba3a2c75f0e8924de49c893708e12d2627c803d06b12d1e3908710968b1d8435f46c58ba61822344c24f0591083634486c4810f05e4043420b841a082c1794b4387320eda5a0c0db02412cfe18b8184967b040c079801481fb03bc07e8014830b12340c24b3b89121022590c17516412ce631884a70b32197a59bc51b03752cd6186834096671d543534b31861e0d0258fc175163d1d063aa8740965f18bc3254b2d8ec21c2a595c51b03712ca600084dd0a9a0d34593c7410eaa1c32592c7670da92c8e57b8724963305d458c4b2189222c7e1868186963b1c4439086c2814f12440534b1989262c6258dc70b0ec21cda58cc31b030d1dc62ed83010c791d4629b85688b6f1d442db45318382085a297c52f098a14c2348c6910ed91d9628886048d171d942a3868b0e9e16e23a8c7710ee61d32347c68f0ea12c261818b08962f2bd43b14b1586160cf2587c2ff161d2c4e16286b8962307040f74b018c562c02587c62b08fe176c31e4b0d8e020ce2374c7670dd12c2e2a381d6961311fc2a3863e960f091c0e0831105e52c1631582b70bb60ce431d870195ee1c02581c31301ee2bc2580c47f0c792bfe07f816e95fb1d7c36347058ef60ce4349c6930e091b763a986dc95f7036c00a4af987ba102a57bc7670ec92bd63b987708d730c2419e40a782ea029c18b81868d231a4435c4af38636124c0c2c17501f20612578c17503092bbe29e82ed08e1) (ReplayFast.packedGroup 6 0x107232cc0050a021a7c34e86ff0e421cf43678c030cb12e760ab8a9914f62e7460cc04500862a545468bed852a2caa5ceca7b153a055c54c8163000a1e7c1bf8a9b003e136410f8bed00d21a5c3b0870b069a0e8459b8b9d154d2ee62808bf882af2a740028c1102ae306402e8bb898332a7453d8005043e2a3402185eb0c2e2a6c5538bed173b145c60180d282af2a7453d8005043e04b40ab8a8d00d6034c34f86ff0e7a2e746018c11883e301e30b8aa6973b010c27d851b173a2a52601c059000a0d9c1bf83c715362a8c5eec4d909fa169c291465997f22a122f5c0050c3a2f7229cc5190bd50fa610f80050a3a262c4c3861d0c2e2a945538aa90ba6146430186590cae2a8c2d388870b9a13bc26883e907ea14e42384b8f9512006c0a180688d532e3c3544bed803e2ece39d8ba78e421a740334b37800a0dfc54d84d906d213fc291860f0b3a16b42d38aa9154a2a8455184ef0a6e2a7e32185668e8f1a7c5d985228d570fe43078aa48c9f2ecc34f45038b322d6a22bc75f0d2a01aa214c5ad0a4509ae30783fd154904d606c81350225001654f800506d214bc603800506d2115c1358a7b00a62a7c2648a89181a2a6c286850302ca10a461980788a072a7c00283690a1a115c1358a7b00a613245ea8c0d081913260af8c3a84d72a7c002826b151a017460c8c1085272e6c031426b852609ac54f8005050e2a9c608829304f62a7c286800506d2107c30484c90a590a4e1358045153e1434002836917aa3034297852d154a2a6c26984c909ce0dcc5508a9d05262a5c28186aa852709ac22b8a9f0a1a262c2e085c915460a4c2828535154e06bc2e886d109861bfc3994503800a2a7c6068a9b06e62a7400f826b008a140c32746ab951a160602e8c1887d70fac23843c5878a11c2281c26b008a2a7c5a9850300b216040d4469b80ba10ac1b345038d961d54355826b008a2a7c5a98059150a07e4059426b952a017c54f850d08ae00141b48bd5154a06e414b8aa70ba206dc0f9852f0a5a09ac2ce858f09ce2a8c55085030a6a15f43a387610e5e130a22bc457153a2a646238bec8c2707ec59b4009801202c222bca9f08ae014c34d458183f22a1222bc457152a29ec0228a9f0c26017402c8a8d174e13ac54d801f0b02193e5538507173d16060028a9f09d62a6c1b98a9d09ce2a842648a99151a115c54a827d150a0114286841f0c06193c6018505040e14d40d78c370b012e9e54f850d174d184e54c8a7b153e00146238aa50c262a9c5a98c11953a0dcc6084c47800a0da454f850d17a9115e0028369153e143402f8a990a5a13a45528457153e1a6e54c850d000a0da45a9869a988b17042954c438d961d5435580b28e7f1d8439f4c41873211c261ac0b1183f1d7c354471183a613741d48c1e885300141b48a9f0a5e167429684d309ce2a840e983a9186a1c4439087430a9a14d42144c3f8dbe08a261ec161187700b403c4c398afa30de36886ff0e9530d62758a9b09a6009c1a84c33805629fa617c669094212e2616c1d30752023a5e7cbcf0012043a5ffc33704552fee05e81b6974f00141b4852c972b1dcc37b82d28d372a9c5ea8c2e88231adc3a4869a877b12241de4005953e001402c8a8500a629ec02e8a8d00be2a54286803f172a2a745fd8a9708222e9a5fdcb95153a04fc03586970d3a1d84390870b0d9e2fe425f850505362a8c54d8bfb18352e561c28bff172a2a5a149c41f0c12180c25382930cbd2ffe1c2850d03f22ffc34e87210d9e2fe40d485070a0a09ec5538aa3083e181c304858b0992149a60dc50d0c89303e196866b0681302606c8135004e03a23bfcaa31802181a353c4e70a6e16ec2b5441189d613a454d8c09154900160028a7b153e14341c48367082230642158a9d154e2f54607461f82a601e2208c50d07122a342088bd5181a14bc2968a9b0b3a134c2738aa10c3e01e400b802d00562a2453f83a9069e1c4438687210eaa1d0c3538c2d03a62a5c60d8a9d026a1dfa616c54d011e14d403d8b368c3f05940af840c88232a6428683890a5a13a4552841108af187c54e4411954a2a645a98c2c881b103422b8410986304bc544477f951229fc4c3817d177e1dfa617c613154930b63098aa6985706b411586df8dbe1b1a214cbfb15450e3e287838f085130a601380d9069e044c3848c278ebe1aca612c3c108e1308e13e81ae982700dc6094c2187320f2260fc5350a9930760198afa98370e145cacb950a5d306628683851795305e1078b50982b139c01b838118270ecc1ac464589d619125a9c50b070a2d4a002ca9f000a09ae1358c129707190c2f38b83049e0cd415e4c1395421374608cc0d1535302609f804318112e0e3218b82981f18445524c0d8a1a0e042144c09803e13842018064980f2e5454b4bdd87f22a925d3c529172b17245544b4d82862a22002ca9f000a09ae286826a966f2a8c1e38a8484d7139c135406d8a0e2e9a035c06b000201b2322c3810a4d17ae14b81b88af705545a645438b8a14a2135c5290b8a2aa2002ca9f1542302454e8005152a011413586970ec21c2c2a1838105362a6a2a1c50d05362a6c214c4eb0a5909ae286898b130e01ac033813f0292005c00f8bdd151a2a2454d838109d60d641b383dd08020ebc214847083930d6c30140059542302454e850d0392)) (q (ReplayFast.packedGroup 6 0x2e722bfc293099230c2135c29300961abc5538287000a1a1454280c7152e2f1c36886cd0dfe1d243a586b70afe044c06c826b151115fe00282930d5e2a9c1c380530a02104c1b385131546169c0fd85ef0afd1a16149804b0d5e2a9c14380050a021a1454b8bc70d9a1d2435b8bce8d0b0a4c0b2838700a6132403c80c91512005c53f80d9021e2f4c34286b4883b001454c87210839105620a82928e432a6400282930e171abc6034415882610545eb8aa68deb0a4c0028017005a00ac5448a7f01b2055c5e98b850e111b1e03d80b08d8b009c0ab43f5870e014c2898bd106ce105c1df83f508e11abe1c3841f17ad1aae0be87ce8d3b00143108bdf15320b3c554465989e2304a309c32f160d173e02885388af71bfc36842cf86760b3a046c17d011915d61cc83b88a83031c542453383f6169c5c9451f80620e345ec441d8c422a72208c15b00250fbe03d8a7e85370a5c166428f837206dc147820a852729ec002812706d20df454e8293007e01140218a95151a146c5e5429394f60014093837515360df454e83fb14f60014093837515360df454e83690526108402e83670a2e0a6a149ca7b1512006c002812706fa2a7454680d902620a4c209841f083a2a9a149ca7b024e00141ba8a9b06fa2a741b4851f05260a6e3558aa68527145c1b3805900be2a1454a8293035e06b413d82070efd049e53d829b152a011414d8a9507de049c54e8a7b0826001430a861b154e2a94554842b0ba62a342088a8917be101454d84d9003e2fd455084ef0c86179a14dc29b024e196454e4411827e174c002801b0bd6104406c86970d3e09ec3b086ff175e1c2c357873d154613f40ab8a9b08ae2a8426a859f0a45115e3218bbd089f093c07443ef8536049c54e8a7b000a185430d8aa7154a0fbc56b8a8c87df001430a8aa70c362a941f48a95008a04fc1f785eb00d22a2400f840515350fbe00283e9152a1a7439086cf178e09ec28b86c487d3146414b86c48537049c1f38a9c84c710041f74127800a29ec14d8413083e2a9c2108a8d0c2e2a640938a971316261c3078aa9154a098c54a8be1050e1b1c366875f0e921a5435b813717c9098e19d805f0a362cac0db828f0416098c22182ce853729ec1f48c19053629ec002844f154e183c55283fd171d113e14d844f151a01741f48a7b05322d3422b429b889e2a3402e83e914f6001434b869f0d3a0a6c3b086ff0e422a54397870b0e7a1b3c28081af04f615ec544801b0aea2a9c00285ed0c1e2aa4552853307f22a6a299c00509b20d342618523074214cc2ce8541154213bc54f4575800a145c34d86c506fe2a9454d84d7069d113e53d844f026e115a227c0050d2e1a7c34e87610dfe1c84397873d0d9e0a6c54a850117c206b45e38aa704f6145c36286070c122a942e784d70a463004551857517dd0a6e34b87610e1629ec002805f0a360d9c1bf8a9b09b20a6a1f4c0051532301c0938a9714f60fa4022804300822a545468a85041e113a1f4c3e914f6052c22bc45714f50fa60938a9714f600141f480450086010454a8a8d150a083c2278c0687d3001434e87210d9e1bd46038517000a0fa4309827b053e2a8c54a84fd035d1bd653d8a8d027a1bd25c1c50118451bd634e87210dea1b3c34f86ff0e7a001430e8617154a2a9c55485170ba60fa4309827b15462f1c27e8a9500be0d9c1bf8a9b09b2148c2ce859f154213bc5c14b9d87fa2a225a6c57b1699184e002861d154a2aa42e986570c05115e5fe8068889f016c14f84bc87d3001430e8bf6824f29ec093861307d2115c54680050856113a3cfc44f00090f9e1f380048823010c2f584110269184e0028a7b024e0df41f48c1908ae2a3402e8bed152a184c363875f0d2a17ac544857b0532113a22bcc19000a0df409f8659152a184c22b86c68c27001428081ad1772184a32cc00516560a5c22745eb80360524034444f8c2a2a9a05fc0bf00290fa6002812707cf188454c4127953a29ec002812706ea2a6c1f483e70826107c2108aa7151a04dc60c83fb1512006c06c841d800a13fc5cf8063152a1a54595875f04f61acc08943e794f60014093837515362a741fd8a89028629ec54e812706d200141ba8a9b07d20fec544801b1832087c4c58987083a2a340ae844f093e0f9c2408c2501a51076031869d0e421b3c20e836709f6145c28d8aa7173e2a5220ec00500be016454a8bb915090fa653d8005024e0dd454d8a9d0bd62a62093ca9d14f600140938a8900360fa454c8c19083a104c20f8421154e2a3409880d900d21a7434a87210ebe1b3c3598be10226302c54a441d94f6049c54483e91532006c0a18a9d14f62e743cf8c1900d2196434b869f154e1d8437f870b0e7a107232cc65900d12e7654e8a7b000a087c0ae8a8d008601ac34f869d0dfe1c8439e86cf0cb22a9c5f08a9501a6146c60146598a2e196454a829716550fa654e80051822051c54e83e9151a01ac34f86ff0e7a30cc5538517173a300c5f34c338c2e00125cec5170cb22a5459bc29f16550fa60028c07028e006c002804300d21a5c3b0870b153a145c32c8a9507d20dfc54d815789b20d3a093ca9d14f6055c54c812708422a3409b816308821e7a093ca9d02ae2a640b18a7b000a2e7409b8a8d00ba036c093829904d62a9a20ec00506fe2cdc54d83a109b2) (q (ReplayFast.packedGroup 6 0x2af401484e5039e06643618b47069e2c0456f4145832a2b7c4c38abd005a00ac0398a8b150607240e781450f351d6e5568bed0eb52e3e02481f90a0230aa5c2c5b115b507960f2819e8ec30da41c1838915962b9c3b08ada97070f8406f4b718a1e13b40dc81b7034a184c0d14b6d89f206925b2c4f903452c2e0598a90930f2b6c0648a8316ca2b7c257898716152da60ef81a296ab128c5aa4b6786762bb25b2c38716152d860e681df16b22aaa585cb0b0fc12d5e1a78aca96172b6c1b480c716162b7c1bb836b15ce2b2c02986f909d62a643738b4d89463082585c36916162b9c58ac77f15d92c2e1b4836d1596014c01883f900f22bac0b2861d158d2c261c38078960f0fec565498795b60da41c183891596261c5734b0186d62b6a577c62115cd222e30e8aea8ec314040618a8307d616c40638abc89772b6c5658adf150e1c1c55e84bb0eb7188456344bb950e01dc25d47078a021d6a25dcacb15be2b6c0648a83077a12bc3b083a50e561e84445870d09762ccc19d8b61031621fa377c61b15d50a361b4837b0df22b9a128c6970d2a2d1457e819b033206b40d782fd04a206f4191864b0dde0a321fbc0450bd50d2e013834a8427084c38343eb8ebe1caa099c3f707d5043e06c8133021d175e161833c849b09342eb4ad781be0052559c1ff0af92aa626585668167011c0594aa78a12139c2dd8528954b0e8c5ba4aa3930a0f52550c5c1170d2a7e013807b074a02323b0c0490ec12a760258b8287a71c3432e84af07a51d6e39e85b10eb51d8603d80230ec11cae011872a95370b541554a99806213ac1ac4a9782721e0254ac05100f12a36029807895130c345784a85804e138253fc5150372005412580de94f72f5420747618ec21caa233c467076d262e23084b6931301443854987874a008c39583d3130b1974386487984fa21e23e7c35909ea102a3cfc4f10ae91dfe2e4852e8ee7014c37c47718736021a3b3c3a506991d8600587088ebf2c6c398475b97221cc23aac73109b2009c3a5c7370e932cb41a7473d80922ee2399c50103591cc626c85228e5f144c1b3472d82b201e2366c0490d991cae1d28b748e4313c41ac471f884e134238ac7150a5d14ae11b852a8e2f024c00a47158cea0d0a388c4af11091c3e2df852e8e170844383c515036d1bfe13d812a8df7146c1b346f98a1a0d9a37bc043173d04461c181108a671404299442989aa10a237ac63515dd1bb61828b0a8dd701045dc46e78a123112368c5a30e211b160228bf88d6f18ac5b346b38c5e2dc2358c49b16d11906315864082ff05cc0bf46538c5a194a328c62d0ca11ab63158b088d4b18ac3b8463d8c5618f231fc62b0c7d195631686548d430dc4362407f8e0e01fa34fc72d0e551a7639687168d371bfc34f46858eb61baa325c7670c951a0e3b387148cbf1dcc376465d8eaa1c7a32dc7610d49002e3af800a89871ccc261464d8e62130a169c6fb05a5192e37c82d280ff1a8403f400b8d06002a324c175177d191e21f8bc48baf18cc5d1457f89be2aca094c63102511506317864a8a7b0cac58a45038c622d92215c05b16ad037e0bb80de884f18cc2eb441d8c62196a20ac6310cb90fbe318865e830305d40c0418382ea060a0c4c17503110fb631a853c87cf18bc32442938c5e191a142c62f0c990a0e1838b0084f3129c281426b8a2e1a6a0f8c05b180907b602b8c1680fb0cc45b64005852601f400281f103da2a743578421154e185c54c804f02b201e4007812283e30a4c1c38a9d03db01f400286210c2a186c54c8aa7154a10ac56b41c983da0b640f8413588b20f2203ec29300fa2a6400281350e162a7209ac07d07cd044601884f506b20ffc1f68c4081cf163c2e6407d852601f40288a8d02222a7409a80e7070e15fa09ac29300fa01445468047150a044e28d8bfa81cf0a4c0888a9d02ca01f40288a8d0a362cac1c381b704f6132403c836703e602f4544802b08262a1406c8a7f022601ec35b80e701610446149807d0b9e1e7a073c7490d5901f65468a95083a09ac54e813b151a2a5420e826b153a012c0028501052604441b483831536136403e8a970a662a8c28986150c362a9c5528aa90ba6195c0e4407d951a2a5420e807d151209e4135869d153901f6025829302220e0c54d836904d62a7415680051312261406c86c5004e1c24387875f0e921a0c35986b1001630240738135150a01f408782ff05060a1416986f70ee61b9c30d825a826b012c149811107062a6c002836909b2140409a80c7052509e61498077022104d654b83c70a662a8a088c26b153a0a4c02580050a02261c4c584150d0a057c54480d907de2a5c0888a85026a0a1c5538bd7084e108c3684135809604d413c8bc68223012c0fc811104f206b21f7c26b153a0a4c342815f1512150406c804b082a0a4c08886b70e921ab41f746b586e2055a1f7c0c907de02ba342c26b153a0a4c0258053000a14044c3898b0d0a0a1c5538bd7084e108c35a8a970dea2a14368c3c1078e11c455185a703f606b436886ff0e7a1d2c2be84c10a460dc430d8a9b07fe2a9237ac00500961404366c1f9188606b235ac293000a01e401880c715362a141b886f48d0b012c1358a9d082a0a4c0298005099201e45448031153613641b88c2884d70a4c00286af154e09ac3078aa5025e) (ReplayFast.packedGroup 6 0x13b40d18039151600f4565800b14fa011c541801903ba0a420a6c3690a5d02ce0058a7d008a010455681ed150d02c60a68ade808f2b6c0058a7d008e2b1c0598aad0a1e07b4543804103ba078c56f815100d61a5c34a8b2d183e017c5a881f30162000c0da8aeb09c22b2c27583810a5506d60da8b4e83c70e1458a419789d60e2c29640b3958e2ba40058a7d008a14140628a87040e06b436586cf179a2f6c05880030e36018c1b78379028e2b2c56f83fb1515011e5b381dd14d2299405981e3032e2ab42878046832f002c53e81dd0166077c555801d039a2ba4022850500ce002c53e8045003a1a5c34a8b4515fa065c0d7824f04f60b1a073c50d07022f52059c0b304c21a8c073879b15591a8e0058a7d002e00740d18aaa8b932e9c367426183ba02cc574800b14fa29a453284c509da2aac00e80470ec22ab20dac5c915d902ce0058a7d0d4606d4555801d0f362ab40f681f100be2a1c5488b5104c201040f980690d5202ca3cdcae9001629f43b0c71b0eb70314543471b8a0a0114388c2070ddf019c5cd81ac8d470b5416b82ad15d2002c53e8a6314ce005c01b803500662b2c5558a8b09ca0ff43518aad008a1414034869704a22d14085819b05561b3612782c68d4713940058a7d03da2a1c020820b00d1184e2d483a507a90a461fe800b14fa011414880648a3f1434263c3850a590ff60058a7d02620524153ca910b022b7a148c50d0d32197456d83a507aa1674294428f801629f40f68b51150e07cc020807b04c2019461a869484c3002c53e813704bf002c53e81f10b022b1c0a88ade84171d2434b41e586f22b6a0eec00b14fa30340e5cacb06de2b6a09bc137152106d60ee8261033d05161c083588277146c0db40e78a1e29a4532804780be0a3a008c04703be068c5e084c5098e097c147820b002206d40e5829105e5011e13081e48017039c0058053005604ec56381651611002e56d898701ce04ec5638165001600c41c68b9880172a0c1538a911596008c1d283fd028a2a1c03d804700a60a9c5488a8301ce04ec5638165130e2af42648079151600bc06c8aab039e002c351808e828b039c09d8ac702ca0a9c5488987009a132403c8a8b005e04bc0a28aaa87fb0e1c07342a79506039c4c38abd0a3e2b2c153836907222b6c57383a50e5616c4551438f8cba0f52153ca8301ce147c5658987157a2f640178aab0392073c56d81a9874a0ef442d413b871e039c1c8813b150e06a41568987157a29a453280d100562f645488a9702c21b345458aad0dde143c5558bd504a609d43ed413b81862a0c02680e7071e0e444c38abd187a2a2c09d817d155607240e782530f8e2154189818082772a0c545817d071e0ab40738a6914ca00bc37784ed027606940d18aad15220a9c188827d03021f221c7cae7071e2b6a1fac34d1636148a1c7c987157a039c30e8aeb07f22b2c0d4836d0b620fac541802b0e621ce4371838f155613dc0d181cd066e08b21c7c1a9130e2af4073861d15d60fe4565836d0b621cc439b8b45004a0ff454541a981ce29a453281a915ce187427e8aeb07ea2ba20d4cadb01ce261c55e8613071e2ab42828ae90b020f1c5488a87009609f40fc81a8871f039c1c884fb097e0ab45348a6500a20e3c3778acb187a2f545558029151609d40a0825310de1b0c5a383510df60f2c21f88728c27039c1c884bf14d2299436486cb168a2f343098aad00a20e3c3778acb187a2aac0a08a8a8c27039c4c38abd0a0a2ba42c083c715222a1c0fc80b2897700840e781988283009c129819a82770e440178bd88223135c56583f915d5042627b81a481cf29a45328adf02122aac01780530e362b9c0738aad1656044428d81b70c260502088c71b15ce0424555802f15be04ec0d240e781ce0e0c38d8ae702221d8425d40e7930e2af4029871b15ce2e1408888870b9a144c55e85cd01ce0f1c0db8a870e222ab238dc109155613b41c4850d0a5904460298109155600bc56f8a6914ca0da403c871b15ce13b43b981a509462b6c1b58acb16920444244872d81fe2be238dcadf06ee2b6a38ac11701bd1c460fc88648de7013c39646ef805e01445b84141834604ee27b86ee82132b7c4c38abd032a04240a080c3150607240e7813a83272d1439b85228277261c1c183c702762af456d8ae90b522b9c2e683771131050656d814115222a1c0848adf095e0e0c02786f303262b9a379cadf130e2af41bb85b107b21c6c57e873d0eb51aee5f68ac6832729a45328a9909120e6437c814f87ba2ac20a0c10902160e0c0a08ae716aa1dca0a0c10915b62b7c1c183770fc104ee54c84890ae904265658adf0282042403b813b06e22b9c2868bd5081904ee56f8141021201dc56d813b0e210506084815f028104ee240840908be12da084c10915222b7c09d878082832b6c0848a9115be2b1c0a08acb130e2af41b5878100ee0cdc257887d110a1c5457741459596065455e8a8303920ef40e783a50f4904265658adf130e2af402781450f362a0c0618a8715b60dac2578b01158e0cdc0a78b910d761bcc0c9817b057a2a2c0a98108857b00a4272834f04a61c4c106819a821304245a0824f04f60af25c8c02909ca1d22580c15915962b7c56d836b009e2c045f68aac9603261c55e870715ce0e2403c4193866e053c0c9479b930e)))) (q (q (ReplayFast.packedGroup 6 0xdfc06d401180fe2ab40058a7d00362a1c020873d0d9e2f6c008806680130ff40058a7d00362a1c020800903ba01a2004c69515fa1a5c596807f155a002c53e800915560004284801b150e01040588abd17f2105c25f8aeb01ce2f545658369069d02c600085c1029a00042e08697165a002c53e801b0162134c2758b5680130004276800915422af2004c3fd150e01fc55681f9001629f4276801b0082018c34b8695183e002449c800b14fa006c54380410d0e01ec5418035089e069220bc4e304b2018c35f819a87ff13ac05843f386e60d3a03fc07f0016034a136c03909ee09b40d2439789b2082a146c4db0975097e105806683ef0ca458941378dc608a206ec4db03ed02c65c3800080ff0004001c2110a2a017c0db400195d20004573813700fe2aac00184db09fa0372001c25f152204dc0018a8315d2000457384fd001629f439d8bdb02222a1c02a80b1001629f40018a83026e1cec5ed839682af136c27e85a7032612ea088c0190082019a06dc157159501fe574800115ce036c1468adf00fe2f6c39d8110851b0a3403fc25f152204dc0018a8315d2000457384fd001629f403f803f01630114556806b15b616941f58acb01620f16210837f0df501fe09b807e872f0064033425f826e002c53e8003150600640218be3001629f4021813700062a0c574800115ce1a5c5968adb03fa1cac26b8acb15d6097c563862107170fe456f425f84be2aac0008ae70d2e2cb40018a8315b61cac565803d001629f45748137008607f426b8aeb09a60d12167c03d06890a36167828d15950b3e34b8b2d026e002c53e800315060064000815715cd0a360008ae709f200f4310861b158e0d145754111826e2ba40008ae709fa148c398811084bf002c53e8043026e000c5418ae900022b9c26d8adb03fb006427e85a503ef1d1c033414b8016004453e4137801629f4000801115cd035e20d841708e1000e0008ae7001629f4001801186f62b6a001c00b14fa035c0008ae700062aac26d8ae909fa004455e85a70a461cec5ed806a8023002c53e801100821d6a008c0d700022b9c0018aab09b6004457484fd001629f40348bdb0e76037629180db8b4a2b6a06bc00115ce000c55584db00222ba427e812d01ae01fc34b8bdb168a1cec0cd8523049e169c15c8abd15da0b3c56340d7801629f4021804515222ab40a586ba80ff0044005806714f9000e008800b14fa01fc543804100ce01fc5438ae900022b9c27e869517b6000c3a2873b157a169c29184c1156501fe01a80590102005405580db151600440448ae900022b9c27e800b14fa29a453280c515b62af42d2814300d62f6c39d87310a462b2c26b8aeb00fe010c54880dd07fe07c203fcae900022b9c2d284fd001629f4545814300d62f6c39d852309821a6432e86950e8a1a5c06b8a630d0e15f41ea83d90af207f40fb83970956194c03f877a81b700d40088ae900022b9c27e800b14fa04dc543808100b2005406d8a910086019c5ed873b15b6169439885231596135c0d3c40515d504de01a8011034e04dc55e41a7801629f40208ae900022b9c27e85a703fe019c34c8bdb0dc61cec11487310a46073456584d7034e09b45754137801629f4020801100ce000e0058a7d008200d40008ae715d21a5457e8003155a011e103873280232b6c0008ae7001629f400e8aab003e2b2c00d8a8b080a2bac26b8ae909fa169429187390cba0f541ec83a116920dfc2578ade800700045738a6914ca077c0d1801109ee222c56340018006011c55e8ae9001629f45348a6500b22b6c2d481370002010c0228a91155a160412f8adf06f201ac34b869907162cb432e8acb051a2aac5b880350c262a0a146cadb001629f42c08adf06f201640f183c515062a2c0408c1c826f000c56d8059001629f45348a65026e0a341bc836f15be2b2c20b83f303e104de5748047157a002c53e81371516006c1fe80630d2a2bf40f28aad0d32197434b8b2d00062b6c2d4805914d229941c58acb0c262a0c1e28aab006a2dc21e2c00b14fa006c272834e87171a6432e8697168a2b6c02c8a6914ca13ac1c086f907820f541d08b49028a053c555803707fe2a0c57584e3097504de0018adb00b2002c53e8a6914ca0e2c09b801d003e00645558acb15060e045a486f908020ebc0a7438b801629f41bc836f160e2b7a09bc00b14fa019c34a8afd15d2011c55e81e5155a000c02c850d026e06da0f8c3c1078907962828bf0826f02f4001c047157a2ba40058a7d150e07fc0018ac7026e2bf460f838b155a07c4585413780062b1c295800b14fa010434a806700c6002c53e83fd151604dc56583fb03ca2b7a09bc00b14fa0dcc56f8581026d14ae0058a7d002e007400d8aab151613b4148c2650349000e0058a7d008e2af457482910006007c00d8acb15160fec56f81510a561a540f2806a8a57002c53e81ff008230d21c5c5050d8902ce12a80b2854f13a42934291808e2af457481ff001629f402082910d321b8c5ff85a915b50a460058a7d00c6054409e82a6851f0e84130c4e5069906d628280190e2102ce271819a808f2c540da8aab15b60da40058a7d008e2a0c00c80b300ce1a5c59681e307022b2a0f1c4e50ecd06d628681b509da08f429441b589da002c53e8047150600640d1800d036a2ab40ee828e836b) (q (ReplayFast.packedGroup 6 0x168c26f857f0d821d042a683a70dc608a40fd813b1359262e16d82ed03de21f428787cd0b4621cc16d82ed03de262c42f88f514cf299c0db4a6385b60bb40f7887d0a1e1f344398a6311e2137c01885a30a6a005c53e819894c71174237887d00620eec16d82ed03de143c3e685a30a6a21cc53184df0afe29f63608741110a1532531c03114d226023e6c8730f99248601889208f9b2454237817508ba1f1c3e68957007624861dd8a6914351f360be89148d6705d4359450f90fa0b6c17681ef08de05dc0ba845d02f22d2c01c83bb0a1e286c48a89570752074c359c17d0f99143e22e846f02f205dc5a583bb10fa00bc16d82ed03de14d42d18a631162248447a81b709f6143c359890c94c7074c5318a698752216a533c50f0b99298e0e9898b027626a24c5c1fb10a51b7e0fd8505008a08a436f81ac930f107c1524937968e0d42490c1fb0a0a011461c81ac90e7248443989109243073c0e9899483ff24840ff81f913792486237846508ba11ac49081fb126d222e4d481f9124d221644283a707462402442c9050752282a0c9c19316b121f60bb8179002921ce0e888f08d6705e40bb8b4b120200bc01c88b111d60dd43aa455789160c5435945518aa2155c268477b88861dea3e4c49910750c6e18d83e68d73124c35c476189261d823cdc2f704421e6a332c0a10f91087624986648433087417082188f9303e432446cd86261b323d2c0bd0b1e08dc10d46b788ea0ebc35b479b837a075a3b9c58d0ee51dee07c84088ee70ccc1f7466581ee1d8225cc0a11631121624284a10cca12e23b0c31b15e115662428558830702840c1475b88ee1a921f9c77515ee0fca3a3c30d03090cfe18482c5067d1d1604581d68e230cb4333833e8dfb0cac11a833c8d9b03dc0c0434b879e0d2a348c4f30345133e19586cc899b1334267447b88f618fa339c62d0be2091437e86528c8312143398b3882ff1904348817e8dbb0eb422984b08da702f410d425b848a0ac412d46cf81422c82366c23516251aee0de822303ad19062a5847b0c811ae618d8b2e8d6b11ec35b46a98b1e02f41e445598cde2ce2255c39f0955154e2ac855309a11a8e03980d4882f126c20b46878bb20a0a312c5ef0c270c8432945d78652175a212c5db084916de258869f0eb9090624c82408afb08ec60743ff862e027c0c080eb01ea081422c806f002a2ea41ff8579818e021a25dc483096d026e04d84ba8a57070411880bd0b320ccc10d44c18aee195225dc095002912ae05b8086889f2c3431e4425848a0ff618083fc883713d41ac4401862e10021d8c4850761105e2f786528803121c10243ff813e06040f781e901ea13cc0d243fd84ba1a143b4863c87ef027c58c43f3850603fc2ec82728787262c1dc43bf89020ec62258b728517127c24084b883eb07d414543af8eda1a7c25843978abe0e2e05181ee869716dc32a43418eea2bdc35242d3820a2bc2167c6250d1a1dda15fc23506560d0215ec5f70ca5090619285f10ca5084e58785db04131da43468628840b027c5d5420186520afc35c41dd8ffa022c3e041cb890e2c7a0d3c4e5097505361c487728283051c0a086bf00d5015602a8afa8297136c00e86970d2a2d1457e8b5903361ccc17e81bd001103a600e8b970519002628080450e6603a40d7400180120f1c00040e9848a0c8c10486dd05a502c628084db0b62148a008c01b0bd6100c35a400b80ae084a004c00b14fa02c4543804100222b2c00f80670d2e2cb42708aeb069e0044565800909ca09b455540b1801629f40e58011801200441fd8ade80ff136c00e850100821a5c34a8b4515fa2d640cd86eb0e6606bc12282fd040208145ca86d303ad0046008807f15cd00460088a83001200ec0008a6914ca13ac0a283af0786098a03fc0090c36069a008c00900222b9c2028aeb00fe186c56f407f87f60022008c4eb001200ec0a28399001213ac01d8401028a02241dc400980fe2ab40058a7d150e01040008a6914ca2a2c00d8009158e051c031869701d22cb45488011097e1404573805d0b022b7c0578acb09d60e0439783c3077e109423880b1019e043e2e08c1a816300dc1d88358815f006c1f94011950e002c53e804100fe2ab4545801b00122b1c0a380630d2a2bf434b8b2d17f22af40088acb15b60dbc15e834f06962aac26983a5015e02c45414011951601fc556800b14fa006c5438009158e01040a380630d2a2bf45fc8abd00222b9c00085c107fd00460048ac7021e0044565410f80122b1c0058a7d1516006c5438041028e018c1ba839681d31a54613827d021d036e27c803d0345004630e8621002102c601a81a2815f002c53e8a8b003600245638a870082051c0318695183e077c541807b015d00461c58aea80132a2c0048ae700222af403f8aad01622b7c0058a7d06fa0fdc5ed873b0a02006c34b8b2d0d6a2b2c074852315da0cec2ce807f155a002c53e8a8700822a2c0048ae701622b7c1be83f70d2a2bf439981f30d2e2d140088abd003603345b08240816300245738011157a01fc5568501001629f400d8a870082052c03386970d2a24e457e81af04f602c406c813101b503a626984db09ae2aac1678aea81b72bb419d86cd001629f400d80e881632a1c0048ae7001629f400d80410296019c0008697165a2a4402e84210e5e) (ReplayFast.packedGroup 6 0x17ae35385bb18362df22bfc3e90022138c17182ed042a0b6c22b81e901aa0194237845d0cb60edc2bf85eb10a6073c4c0836d132117ae23784650bd5196e0bb8179006200522bfc2e305da085406a817702f215fc00a45eb8d4e0f222bfc07510c9138e17682db08ae07a41f480d500220194237817708ca11740bc88f511d20f2400a8031076e240427186a70e0e2432271c46f08ba0edc48086a706da2432263c1cf1301115e06a817702f20f12201caa712190fa606a817702f20eec1e2c02f00290eee48280d500220bb416d81e9000a073c43e8175005a1b444a4439184aa2152047c65b011d0d3e27385bb16f1069e1b781a6822704ec089821a853f0a7c507836f14490a7e1b9837914150a660f4856c834f069c58e81e284ef1b141e3892e84a309441ba837b14150946467836d119506a65218bdd141d05565d987308243107c1f440e3808a019a046c53716ed004604689db01c6004431089ca8023004443e40d986b61f82008c0d901c602344ed80650022268c29c82768023075400b812d055a22b40b88501035225840ac8155118a250c1be804500d600444e7803d0c2a09444bc40d981c602344ed817701b2048414c827681b321f44b080e3011a276c03280d9134606a60d4837d06e2231401889ce835314040ea842f05da0b6c22e846b0c2a27ac0d485230b3a186c4f389ef09de174c32185e7020e099c20481e906ae15b20d4c7370e762cb45ed81a9118a04fc03540d993b603642e782778c2a27aa06cc51b13b62584217846508d6231406c8539085a0e4c37d40d9827e010c1be81d5002e1194171803d007625e44a180d90bd61a5c49c8b45033609644f3861513d6174c14b845717d2181429b83ee835300c401689cf0d42250a071c08d13b621f407181a9118a0dec4e941a98062273c1b689d2824705dc09140e3811a276c43e81d5002e275c47c846f02ea11740d48031005e00b44e789791286274c1db872b074a1c4c106819b004a272c0b287a101c61f2a0d4c08d13b621f40ea801713ae23140d481a100cd075626c84db139e00f44bc41a18d2e2d145968017069e273c01e81a112f106a60bb80450086268c4b0842102560a7c14a89eb0c2e272a0d0c19b07f60fe44a1825913cd0236032850d09ce0234294419d899615ba0a3c5bb0a4d039e13f886a811b17144f7406585b60bb40f7887d01ce277c47c8065139e023401e803b11f2277c4bc81d512860b6c17681ef08de117417483b913a60e9c1fc89e704ee0964449408d806223144eb808d06f2274a031c6bf00c5023601e897903aa0d5442c406581ce23e44ef887d05b60bb40f7845d08d60d1c26e83a9028e07544bc8039081200e41a3845d08d601940d084f7081d019601788c5033a01941ba851f13b5019601c8943005e231400b834d0e1a1c4c599869b03520194003808c835300e44a1802f028623120a3c45d08de0d1c1dd80e711f2277c16d82ed03de29a2073c14710fa0e4446d802f05b60bb40f780e7142e244443981a914590e460a3887d01ce285c48880170722265401c83c5149a0dd420183c714b6169c27e83eb1459100e0a3887d01ce285c00b89110722265401c83c5149a0dd449981110d2e2cb43958a2c878b285c1c8899509da143426386e48723069c3618b470722078c516439186de28b2073c017007a00c401d8873132a236c4a980e7072228fc098896d0806018c02283c51371100e0bb812d024710840914131808604c40314391829201ac1bc8a2c81cf244434b8b4503320a342718a4d01ce297a0a3c2db05da07bc43e81470afe03541c881d302ea00c40168403128e1b460be87c688071174237803107761f321c8c017116200c4017802d120221cc47886d1121a142420186e507222f52372c45d08d61022368cb590d862d1c55289048aff051c030850f878e033a201c45d08d6103a0a8c40300cd051e176850f03e621f416d81ef028e005c0a885a30afe22c4018802f120221cc47884dd045206645a286e08aff168c0e982290dc21cfc5a286d10afe1b9401e803111791b96465802f13010546237845d122a237c0e98920828f0bb4171850f042e07cc43e8017028e21cc3a084df03321b0437182290b4616bc518414785da0b8c287821710fa0b6c0f7846f02ee11740bc8b4b077600e40bc8177169607cc00b815111de168c442895b03a608a437086e50e7e2f6c3688063128e04b4098814712c627c44a5c295179122162d1817902ee2d2c03386970d322cb4371888491df245450d87cd83a629a20a8c17902ee2d2c00387cd02a201ac34b8699165a196c37188ef122a30b450d48ef8b46221611481d312021374442834c82a3010c0bc8177169604b44b888ef0246010c4778bed131610840a38151129523be2d1853511de25f44b1498b8b4614d447e89f112fb074c1d48b2892e3010c4ab8971028e2fb450147cd800e256c3e68a1b06de28c24adc90106de24123e6c5a303a608a4370865b110a023a3a0c01710e623c44cc85a304521b84372873f0cb62f6c3688981007624ec3a08063000e023c1d380048e8305dc0968147026225f44ad82950241143e43e82db05da07bc28788730f9a168c5318741117a262c36f89749317143c16d82ed03de21f43e685a310e6299c42f474193160b6c17681ef10fa143c3e6853510e6))) (q (ReplayFast.packedGroup 6 0x7cc090870d0e261b8c34d820d045601ac0cd8335025a1a22090cbdd09c21a845368121035103764c0894709b6286c27e85230e6e1cec5a28bdb004a01ac09889f1025a252c4b140b180c2034a03fc34503aa069c01b8033128601843f08143072606840354009834e0d14019800d02960024033806b008a010c096893f12be048c0a489b08013069c1a28035006e052c0448bdb0e760e0403f8045001101fe5ed873b0d2e2cb400189a31352078c2d885370a26138439889c109fe13bc4e285d309a1002626d8697168a066c5ac82fd17b61cec34a8afd02e202c406e8733115a16940de807f00110e064c0897912ea13642d885010a450d160a581a7000605dc0bc811107020e841d983eb07a6019c34b8695165a2bf41c48b7513521bac00a805906890fae0d3814b070204441f583d300cd0fae00183b307421a5c5ed8b2d0e760e245ba80b113510f4e0bb817907a50e060a581a702ee05d40bc80a9039a0e045ac86c317b6019c1e9c03f00290e06001817902ea02a40f381cd022225e44ba85b1008a14040ff806713321a545ed8afd0e761bac39883d28297069c001817502f2005c00f801d00360e041d9865901520dfc0f3898d029624ea1e9c3c706890e060a28980824f0e0405481e7024d0e261d083b313a62dd44e7435982ea05e41ac43818766282a1a2c17502f2249c1a2891e86b3005c00f801d139e25e41a2c3b303ce02a2171c46505c60ba423584270c8610520f6c5370cae16f42cd41ad8a0a07940d682071245078e4da89bd17ba26a20d3c01100b201840654145806a05120cbc4e70a8503a601e80e88297101430d899c828b13cc0f381a2821f00bc074c1e10d21000e0018a2c80cb141c37b400380ca000c48880e9006e05dc0bc80530029019646d80e900ca0dec1bc8a4d147e01ee286819680cb03a40018911006e04444dc88db028a01ec499804100ca265400e88af02e2019c38d807f14b6043c526414580f6034a088c17702f2017c00a40e980ca265450b84e50052117423783b500f624cc001891101d2236c1b7804104bd03a617682db02ea05e401580c903d602a2056c4e500522e5c0cc407b8006244403d80c513bd01ee0bb817900b2005403289950006244406188db006e00cc50b895306de13940a187e100d61a5c5ed8b2d0e7602bc51f8385149a0f1c5ee8a5a80cb000c488817702f200d400a8059126601944dc800312220bb4171807b03be277c10a81f90fb1019602f806480f700d4237817508ba05e40548b65076901960018911006a21f2001c065000624cc237845d01120ee40bb817502f201645a58a17074a1f2c00a803900f5019605688db0032000c4578171132a0444526837b09b601944dc804503fa019c074814a80cb000c499808900ae0194107813a822326540888a17034e13ac05688db08de117404483b908ca0ba4235836906f205141ac8a3f0dea00342868b5307f21c7a0d3c3810fc1044605688db0032000c499836f034e078c4ef871303da1a6c07189b8815b000c4998089009a031c03240ab86da0faa001c0ab0006236c0568a17074a0da41c48387149a28fc1e9872a815711bc22e80890772000c46d8465015602b450b805300ca0f240bb846b02f200540168111149a1b9c274840e82230e941b68882815b014c32d407b82fa254a001c08900f6000c02f8010800701ec055846f08ca000c1e4407b9372010403d8089015a296c0a2811117360d120a2c46f08ba0ee41bd836f149a285c2758145001a043c032434580f601044dc80ad14b6138c4b6801902221a5c34a8b2d186a07e44ef8345178e14e4526434583e60064237845d01120ee413d827d050e27fc0008539149a1cac50b8345132a03742ce8bf314d50d1622e846b169200f427c837f034b0d140d28265081514e628985c10c8a14a450b84d30ecd138e4dc8019008214e408886970d2a2cb42bf8afd035e09ec271457f897e14042838a4d14ca09ac1c08767142d14e61bd8379149a160451f44e382ee017406c812a815b081c28280ac81bb0dec28080dc898f26141a6440389aa148a0aac25102aa282a1f4c9d3146207944d6413b80be04ea1e2c46f08ca0f221ddc1f910a507fe0fd8c3f03c906de00881b700b222d20dbc0ab019501d61b887e0802303540bb8179078a0eec00884e303fe035432d84c70a2a06dc005840305da05dc16d8179002a00bc01681e90a7201d4395870d0e262ccc106828d123e2a7c49d4075805e0fa403a88588a7316c41b6858f07d2217a271c06508de117406a865b076e131c553801108060bb40bb82db02f2284c1d28015005e00b40f48991129e073c3594403898e0194201801103fe03540bb8179078a196c480836d0b6205dc0bc80150cb6240401688eb09c614e448d84ff0ea9138e01688eb11e20b6c17488fd04de094c03a886e826f0a3409b86c0898f07fc17682e30225115e27e875487d3131c48041ff85da0b8c1f481ff042e1f620ffc3c703fd0fa60ff8065002203541f4845709c6143427383890a59138e1e384e30afe25d40fd89988aff196c2bf89b5135226f41b681568aff07ec50d8a5106da16c428083ea89c723d40fd891483ff0b6c176845703d20fa406a801100ca138c2bf81ff0bd61a9c35f828d0d862d1c32d872b11151afe49781f913691a9e4ba81f9123d) (q (ReplayFast.packedGroup 6 0x1ada35fc47708ea229a359c2e701bd049e0508126898310f4313447b8732028c56243cd879a13021efc3c908e20f7c23d46a786421c1420b46a185960d0a34ac2c306851a262458b6b07cd164e2ed8592836b12340da46878a421f8232dc4f70bcd089624682248cab06b4164464585aa0612321c701170118ee2a3863a8357151c0d5463d8a2e2e2231dc5db0c75184e3a885370bd518262798566863715542b1831a8bff129c268831b0b2a198209ac455026917ee18082a68bd713142cd45c9821a17222f1caf5082d175630082788ba7143426845c9864a17dc5d8815485e7092c17945c1962e105a08ec11d09462faa2ddc03d16d9165e27485e68b2711fc1fe4109806a04221a7c599069d14a61c9835d0a51162657a86128b0b0bdc0eb457f8daa07622adc51f005e09ba2a1cb2b0431110622083dd06a62cea2a0c4ef0ad114e61ce814e8a4f1294330451f84de138c0d1447b8b26165c268405b88f6016c10a447b88f6086a273c39916dd09a613481a887cb0f9423844e384de13dc13944e18916156c142445188a218fa24dc32d0935130629085b888a3114432a44bf8a2e181225ec46908b6102224dc66b07a509a6134876088f7165c0dc821488df14542cd44658622178c2b1829288bb19c42ab43738aa60dcc2684457848e0a82213c327082d108e0e28372881b086c10a851500a206e2201c49b04a10416246810487ff0bec31e43f18946069a1f5c55f03910fa6160824702e10ece2458315076506262f281888487090c0b843d38b160e5a092c66302490f162ad8540876717941424397894e0fba060c44307ba2f0a05fc0c1017d0406593854c81e303c4080801487132bdc343438581fe09d21c0c68f0e050dce1ce83ec863717fc18d435f89120ed21acc217068a086a1a7c63116b611c428b85d5084618221a2c057037106261a9844d081904160828188863717ec26841a1891a0682169c6d70f350af601a8b68835b0c4c0d642a78a8a11ea14fc0db034600bc1c9428f8b0a1624268427789460f22130c14907fd07f61bd81fc84bf14042014251864e13020a5c399029508961ee877a841708f41cb4047808a011a102c04917f10556192815483db120c2ba41e7805209820f1c51103d907561878710836f0dcc1f841b5862e08120d6c48d05a506ae17d8b048353124c18d41a780be1bea0d0caf11756020459e4171862a03fc2f2827282ab126c15e414b8f3e0eda0a4c09f0d99051e34081248287242c484847082830c4c0c2413f844a2e02098c6711661049e2488baa82470114399412189120e640a7401180521d22004c4d906e214ca001c00300120044469846508ba233c25b84af0fcd033e27280ce8007000c008c053002221f2088c36d0fc1000e004800306d20dfc465838511ae048408881b7006622e446288cf0b6214ec22b88de82430dfc465838511ae136446288cf0b620da446085010e0e1cc445a873515fa0f1c02c88c10a020da4462817711be14cc0fd804b03560d6c37f88ba80071f8400481b700061964090825111ad0486273851e802300340158010819f00a40674017805213940cc4009802e05dc0bc80090163016400a400981620da400180090a1a139c0a383c48163005c0bb8179002a04840048003182a005c08880b1007e049c0a28122824f143427385bb06be149a091c1270246282c1f4801f0b91049e0ba81791332286c00e80ad00ce073434b80a9165a0a3a091c17502f216a409181cd01520e8409381e5071e1b2a093c975135200740a88260824707fc4ba80ad13510486008800900b2000c55383c4819f0d3458e81988163033c1b4812100b2248c00b8111134601140048003069e278c0d682070d962f3405886c711f102c660a80b1139d033e09080591246005c08889a3008a002400180cf13ae0e141a789e3036a23e41ac871a819f048402c8061019e048402e8961027e005c088805913460114004850d00060d6460a8069139e1a5c34a8b2d15fa13840d689e713c616ec1af82a68243005c43e40b186de274a057c3c7042901fe0c7877c802f002400b807f08d611740068011006e00cc204407f870a1f8200bc009001a004401b800309ce147c14f400980c2000c0d3800906d219641288009034e000c1b4865914260dbc5144009834e01fc00489b513b6011400b8a13003e019c34a8afd03ca2944030853a80ff00240d389db002e284c0888033006a253c4c884e5028201fc4fd804312d2252c096815d00d628ec34b8b2d015d01fe00481a713b6005c5098111006a2644272801f04bd005e001817502f200dc1d980a9039a079c4c88017022226d200bc01d008a019c34b8695168a2bf40cc81e5097e09dc5284009834e0184001817502f2002403f8017003e0074093407f8012069c03f80b1024204c2058c1a7001201fc0588121822200dc50540b1801201fc090817702f202c45a580051462274c4d684db01b902c605889ce824300fc02f805913a6048c4d6407f80fe00240908131935a01144e983c7024724ac2e486ea824301fc1a380090162274a06ec0450a6502c60308a3109fa169c4d6804502a901fe0d38111006600244a484d90416050c0354009834e052c1a2800d006e00cc01a800900fe16c405883c701ba13643a58bdd0e6226644ab84ff028229c45018297097a) (ReplayFast.packedGroup 6 0xd943e584e3005e014c355820b021e032406383b9010e2d2400a888b0af72f6461e80de84170da41b287cb09c61aac017805300f2082c44581650d5e20d2105c36906ca1f2c27186ab005e014c03c84ed0c6a0bbc23682f105ba118c172845b05d611a406d84f90b761e845a483730c7a144c07f820b0a6215ec2058b5f15820ddc46989d9114a26cc0fd88688af70fe42bd46ab805e014c03c84ed05de0b741728a1501b613e42dd87a1169205241b9851301fe028c10589b714a62544487873f13ba085c0fd8a2b0b521aaa3e5c36509da0da43e58a1516921cfc45dc4ed09f20dcc4db88bb01b51cfe236845b01d21cfc1dc47cb86ca0dec1be860311ea185c30787cb0c9e28d247ac46308b618d423682f109f218f451b46038c6618c450888f10c062882478c6170c1e27cc3278a1e914718d423682f108c6116c50e84f90c7a15e61fc8a730c1e29ba2a6c5350b3e1532271c365119a118c22d863508da0bc427c863d11ca13b446c88d106ee23541fc860f11c50d9631a86330af213441b2857909c60db41b8837506d2228c46848eb91c2230c17782e5042e23ac46348a385de0bac234802f0346289c5ec8c3d01be005404d84aa90cb169c02481fe8af730f40b282728af3138c1b68375068e0da427b88d1111628d4017805300f2059430e89f68363174414384c30af606c2271c4ed11de2364017857909e613dc52a8a4f06d2014c03c834708da0b74172845b05d628ac1da836b074628f45ec8c3d02ca1abc4b582a512a2138c4fe8a570502095c451457989da23bc46c836900a600bc03c863505de11b431982f108c60b9422d82eb08d20dcc31e84d10346295c2898a2b06d628f45ec8c3d02ca25ac15280df13fa0a0400a809b0af22192276c4ed0ba523be1b78a2a91d707ec431460d8c6618c428b860c91d32cac4c381a6916b22d4503861b13f1237e00f8aa486e718d431983728f371e6c50048db93e6285430e8a1e8e0f0fec38348d78c3228f2469c5b10b4a2792462c8c51366193c4e188cf0c1e271a467c6330c62180a462c63508da0bc4231845b0c2a271c31e84f71189232e23184f908b618d423682f10c7a271c327860f1385231630d89c2897f18cc31884be918323441bb88d48c07145c20f86028e7b1e8427c863508da0bc4231845b0e7a135c523863d0c2a29d23ddca1f0c36284239ec73d06f6148c2d887ba8e7b18d423682f108c6116c51a863d1715196e1ba8a0c83cb275439e81e514660f1c496464f8c6618bc32d40e38a46193c071465b84ce196a45ec5a303fd22ee3d0851314a6073402289dd03fe16a451545d38c6a18cc2e948b98c6a11b4178846308b618f451048b58c42187452348b18032006c47648af8c2e0002456c7a109f218d423682f108c6116c31e85130c2e29cc2cf80008f97183c3e583f9140d229e1d4834c914b284452285130f41183620f860c913f0b74172862f0c62224e19e86789117222c508836d144d1d563aa8a090c3a29d23aac6170ea9222e1b883771419221651b887d8c2e27da41aca210f7f185c4f9479380fe1e4c41a818b0f7d21ce3b384c7898e27e2432c9dd136e0bbc172821714a607ec4ee89fd05ba0b9419e8337113d218622d84690f3d1f561c387e08f9b12dc30547cb8c2e18544fc4411884210423ddc5a50a2627923d0c6350c6613e4268479f89ee101a214c429134e27cc28087310b6227da214c63508da18cc178846308b610a431e84d10a261e7c30b8a208f3f2f7430b8a72885313cc27b84290a0218744e1442988521e6e30e8a608ef7185c4e347678c42185450447558c1e281a263c61714910f6e1d184dd098e0f6a3a8c04903f21d223a5c30d0301119e233840e8e9314045c9461f89062ce2084c2670211013e027802d0c3d1d062af847a8e7f077c06d4187861a061a399c54910c111fe23f84b116460a0a2e4c2450b911c56196867687ff1d641ff4711861e19c41e24561856e1a9a176c5610bc20a1202bc05716a1062607f818885b70bb4001853f05b607ba339c3250ce518e63e2818d0f3106560ca857f835a0d7e3c0831d831a1eba02ec42100b90926076824883b32bd4213419589521bac0ca867b043a1b520cac2c515fe0c2411f80d5058a0cf416f831d05c2022410084cf0ce21bac38a86cf0732082c07f844306be09bc139853f032a17640ec87c30ffe20ac4248851101e0c0c0aa81bd0afd076631c87630ed62bd436b8711060e1ccc4008811037a0762399c4170482209a38ac1ad047e0c24162833d05be19c4217831d0dd603fc221844d04e6176438a871f8932125c42547158fc21b9c38a84b10796210c38f876315ea211420b883e8e3f0a0c3e547158e461c9457a8af70e220a0c428841710911c463de84170f890d7e07f835f0e0f0fe4139470588c611b41e4405d80ba0d9a1b9c51b09a1071626881c506e51c0e1848ba4820b0c4c082415786f6055a078c0f115e11c06279856e8aa3146c2a846ff89d213b4138424987c2092237dc43b11491bde3fc88490a9620fa04ec09d00291bd60d686d48493092438a419d898a0672375c1ad0cd61b52373c47708f211d43ea44eb89d6101a36ac6d50fbd1b96418818f0f751b560c787ae80ff01fc3c5818d0f7101fe0c8807e8da31f7c15987dc8d9713f429146c788ee11d442146c58796))))) (q (q (q (ReplayFast.packedGroup 6 0x184289802280c314242858a73148a18645024047803e002c01a804709f213b431a846d05e2118c22d83730c7a0a4452b40478b56011c1058886808f002c1ae87a0806b002c27c803d08b611a40d240278072102a011c5ab0b42294a00fc00b06fe002c236853f1692036c22d80a30771002e013813b00be0e3c013837309a6002c27680230c9e082c01a8a1513ba007c1d1834d0b5e2a8a01ac02706e613dc09d81f3001613b401180610c9e138c10580350746011c4f488830c1e0e4c46789ec808f237c389869b0e1a1b8c00f85ab045601ac0c883da806b009c1b984f709da236c0138b2b052e229a013c00b09da008c327820b004e00d42d584d5008e27444d58751008a24a429983c71439011e327800b0416008c2768027006a16ac46f8b2d0e6e097c4d288c50851009e00584ed0046193c1058027006b28544db801f09ba0e8c02281510699009e00580230c9e082c31a86310b56135401389ab04be23c439a81f315fa00d41d38903057a03142628929008e28742cd85c3144500d6276802300c2138c1058883072610bc30140278416008c005864f0b56237c596873704be0e8c271888d0e6213f44e485c3137d002e27680230c9e082c31a8633004e02ac50c8a4f003e0e9426c8913006a037452e851309a213dc530800b1376011407189e103be067c0338697165a2a1430e895504ca2802071c5010b62038a005c0ab0c6618d406e8a5d0a26134427b8a610046286400f84ed149e193c105813b00be1c2c00581f313c224d42d8804100ce1a5c34c8b2d0dc606dc542822b0c1e29044aa833500021e6c0b1829a81bb02ac17782e50ae603744dd813b0da602ac06e89bb027615cc10740dd8156193c0138a19074a244c2768a4f09b2008c00f820b008a1c6c2998935018a2782055c02709da008c32784e3041618cc0a284f303c21824380855306e6144c05583a5121e245c47d88f709b20372055c4f309da221450a402789c60bbc17280ab1432103c27981e10ae60dcc4e88217004e26aa055c4ed0046138c1058633003e02ac52784f303c21824380855306e6277427d8513136e294c080c1fb0ddd02ae011801f00c213b432780ab0726138c105863109b22dd43848b2d15fa1cdc44781010c1214c42ce86ca8203008c08089bb0a0201140d7827b0be21834000410186e613dc45c40ab89c6082c441402f8746220a011c4ed0c9e138c011802f0202237446681450c1214c4459859d09fa02aa298c64f09c618d4319814509e61824268859d09f6144c0558916881f18d43198a19143a13cc136c51309a1040608084e30c6609b4207861b0c2a298453a86090e02145c2a9440f8c6a11b4178846308b6290452384f30c1e18f4524410184161f52017c0230c9e138c31a82ef0c660b945278a15028a13cc0f0890f06e613444ee83a5136e144c5298217004f07ec4334023841618d4319845b08d2009c298802314a6144c26884f70faa101a011c20b004628743ea86330c6a144c26884f70f75008e01782e505d6008c595838702010e3e385820f841e1c121c3c053070e1abc03c8bd902ca0a92080c02310c20dca011c64f074616ac29f84e3041618d431980230202144c26884f7071e270c207861b1365103e029845b08d20e1c61e840e8a9b059403c438f8a020e8c2d584d50a460e3c39c40238c9e0e8c2d584e3041615342bd8a450192245c01184af07b515ee1c388828a9b18cc31a851309a213dc10587d510f514c601386350c662364470851309a213dc14fc8e304ef183c30d88e5119e2352013c64f0b42009c46c88cd09fa09dc463829f015622ca14fc573018a1c1213bc64f004e23341d185a10ae614fc271821f0203173444640278c9e16842b9853f09c6082c0808027043e173413b83a3111909de10f84d50b4215cc17782e504ee030c10d892902761d444d54277843e14fc17782dd03de240c1d381d31135009e327857309c6082c01384c509ee14c414f805308da0d9c0638276853f009c27b846908b60a7a298c5a10ae614fc22d846913a217341d188a9053f0e1c2034027820200bc32785a10ae614fc271820b0c6a18cc26881a3004e077c4e885cd07460d744544027910a00bc0d181cd08c6116c31a846d05e218f426a80530c9e0e8c2a68743168e1cac552891d004e18543e588ed070e30f2080c02f0c9e168429a853f0416285426e83a3053e277429881a3057a0734080890e8a6314fc32785a1142a0e8c14f89dd00a600bc17782eb08d213dc43d83870af6005406484aa853f15cc271820b08b611a410f85cd11520e1c3cf820b09c622a410f857305ca0dcc14f89b70a6207ec45048f1808a1d22377c0450ddd22e6530860f119e0002442c8f11171193e2768a2b11ea13b4515863508da0bc4231845b09ee18f432788848e0318d4317870091eb28d4452c60f0c3628dc4678a268203040445246098c6a18bc30441e18c6a18bc27981e10add229e4788a20914b008c45348798c3621e243dc45b08d2101a43cc621140d21a64b582a110f120d631986310a320a5c302446f85462dea148c9b70bd20b9417589fd054609fc43d42118c6a18c4108846e807300e414847cb8c1e09b4523473f8c1e29da136c26d0979138e236845b076e05141da43698e7e2d221b2c27d066e21da105c36905de11b422d82eb08d2) (q (ReplayFast.packedGroup 6 0x1af400f856715fa07cc2778123022728d4088c60f06b101ae035800b05de11b416e845b0c5e0edc14c406b80a60bbc23182e505d611a401581370186085428d81a70b9e2fb40dc83870859011e03d80010222011a008c01117b9011e2d8800b1306136c03581cf1206011c4d58113119a065e1bd801d01c5044e4d580c312522e3c19a83db0b7a1c12023c00b130601ac0e78903015e23340158051008d02be1bd87e080d7002c4c185b1015e23341bd801d16b21b0436186e30cba2f6c116806b03220f62057c2ef043e0b74005811303d202bc50e80df1356030c432892881bf00ac175846902a2014437980df013502be177821f05ba002c0f4802b08d216f409b80af0a2a10ac0a88051012a29fa09bc6350c62144c2cd40af843e0bbc17280ae822716c40cb88cd022616f442f411380a6087c17782e5022628740058983135607ec43281371252030c48141978016260c1bd801d11322d642de8b45143a1cdc27e814480030004005898314320744177821f05ba07ac3eb400180ae000422d846d076a002c177821f05ba07ac0d8819709fe140414b83590746225c0e889a1106a25da1acca37106a26ba14bc36d1116233c51b41b180160bbc10f82dd03d6015c4c98a2b03a20e8c3fb419788b611b41da800b05de087c16e81eb032e0db4445837511a2014c0b281b10752241c143c02b00f106c610f834910b5065e2d684dd0016064c00283a3052d011e0238078832716b426e802903a2064a000c00b145e265c52785b109ca0db40cb84ff0a02000441a89ba832f1cc4008c0110e6d015e0cb852f0362015c23684630d51074e0e988f2836301ec29785bf0e09065e03d870f0a1a116c234844f119e0bac17285810556143400582ef05ba30343bf819717aa14b41ac81eb09a611fc143899b12ee265c4d0895d133e07ec2828535009606c2143c45b08da0ed417582e5055618c414389af138e26ec4d581d1074622742f88894850f11bc214804b050e000453981d1117910a64b9842912dd11be431885703f611ba23fc00b134a27544f0897b13ca27b44e889e90a0a14d41d180290ba224dc326446f8016266c0e88a5c885307ec0e8885280f711bc525847f085201ec52c442988de292c23f842914f20fe439f447f8fc2288c23f8a5906da28e2263c1fb026d11fe511847f11ce0dbc51c447f8a1a11bc525845b08d2014c61e8a7a88df10a453c861514b2143431a863309a213a43088a76885310a452c88cf0a2e116c234844f981a2f542034429919e292c3f083771471103e17282eb0bd211ba131c26316850fc6196852682ff0c1c045817e826f073c09b438f871e1fea1edc62f0c6219e204ec09701390e4e04c8716811b13cc046438f8f62063c3fa438d838208c410d438387a20784128437f893209421b4c1e104810d76333850286a31a9421983ae869b176c23f4349801600140e889d485230bbc148429d962e1ad214dc2c5036d0a5e3af83488527199c5984291801607aa13bc07701a5099e33b82be84cb0c3419e425f8dd60f4a11dc3190aba0a4a082c0a10209060e248818284570bec227420b80ee05ba0f0cb5d0961077e162870283930e841a841b7847e0d0a0d2c30b0af9067e252847082c71314265856a82a301442644069808601a20a2c4db0a4501a600e813d00d10406182854708ee18fa074c18b0f0103762e681c91131036e29087e8815701dc3f040838d6e1faa023c077008e2cdc0554047808e01dc041816b0b9e02ae595811d034d020e22181a680c30f2c3724047819201dc0af805102a603f404183f101f2069c3238beb02762cac14e86010d5200e436a87e680730d0c19e830f0ced007e29b85eb0acd006e28b8be88017007c00d8a2700161e842dd804713ee099c51a861b0c2200e2023c6190c4200e651b850b145500d630e8879148d007e00f800b0b760b741758706803f006c00f84ed1455007e00f801b001628dc2dd82670c1e28d200fc00b0a2e1e8200dc00b0b76036c01e82dd05d6006c00f838d07f20fec5a4836904e6059403c804d0146034200fc00b0f42145c00f402794821884500401f803e009c3b3801f098e009e00d800b09f2116c2348b5f004d007e00d800b068e0e0c355401b803e002c023801b09da22ec0748a4e803700e4005801b06d20dfc01a401b801613e41b980391196002c3d0851311a616ec02384f908c6116c31a846d05e218f401c8267003e13ec06d81cd068e082c022801b00ce2f6c39d873d0a46135c45181ff13d1011e00585bb0072099c47184ed04ee236201cc00b0f4213e431a846d05e2118c172845b05d600e402388c906e618f428988c30546239413f88ea808f002c3d0851b0072002c45d8039003e01840a2851d00161e8427d80db039a13e4105863508da0bc4231845b0c7a144c4698047015627345028101134d02ae3bd80450c2e27b40ff8a7280c3002c06d81cd0f42278450089bb0a2622b402281ff14b900e600f800b09f218d423682f108c6116c0748a0109da18f44578a4e8037147400584f90036011c0a2800112aa185c01c8a00808f002c27c8019116200e4030402388c6116c3e6401f8a7e002c3d080db08c6116c00f8023008e0da411d85250a261f342e54061921e247430b88fe808f002c3d084ed0a261732011c01f00161e8401a80470b42) (ReplayFast.packedGroup 6 0x8c02089b713fa010e17282eb081e295c135886880831f8446c80410086012e4778a1480870dcc4fe896b027a010c0058993003a13d452a8063016501064fe826b034e108446b8a5680470004011801913fa01041358a570c32104451e404185ca0bac13582a28047008c0058993000227f416e82e505d625ac020824f04e209bc202802d142a2a542728029054226dc025819b0d7a2bf403684bf14ad01064b580230016264c00089fd08da0b9422d82eb008209541298a5512a210140168a15152a0a844db827d019228ac48783b7074a2092020c023000200644b589fd05ca0bac15089b704fa04e43d3401993120062011c0011456002c4c989fd05ba118c22d82eb0046054c0ad826f12a22bc451e84b704a612bc3e8817d0192243a011c4630fc20004515800b132627f416e845b05d6008c50a8041147a12dc0b584af080a09c452a825510350106000800b132627f416e82eb02c209bc4a8825312d627f417282eb0d5e295c15282811025008e4b58a2b0016264c4fe82dd05ca0bac1b58a3d0d5e058452b82a504de25441408253102500864878659149d001e10380490e9100063f0807b00ae0004003802100160b74175802313ba264c51589b70676010403388d9119e0dbc00e8a57142a01941fc896b02ba0fec5d04041867628ac236846308b618bc3188a3d06d60de450a88d900a600c425b805e8047000402b807b0082008c4ea837713b1008e19d802280830084020806700d60fe4047c08f06f60db4466408f8cb62342035c29f06f623d2020c9d506da0102033c46d08c6031c1e4405f8cfa13242e380518192019a010c02113ba27543f0837706da2764020c9d1119e0fe45c640218676170c1ed401f91820dec1be8a26800f000402b807b000e007c2e18210803f27744ea801f0fc20db41bd805f13a2231c018854c803f276430a883513d9001e02b80010fc2001c00c89dd13aa0db44e84007800e0066107813a800f0b9417589dd13aa0dec1bb851b118e27643828031070e0d12000c05700f618d4319846305ca116c3178469043e000400880190062010427886590e4215a41d0859d0b7a1f84003805102a201e40b284b70816179c589860a800f11b4231845b08d2001c487890706ee050c46783f9123a183c48c4007801601ac0038005003e264a003c021039e02444db81fb03fe08a4003808f0dc102460e78021051a1b0459984c7015e0fec048817d128101ae5298a3306ee2914467857880cf0ee403340418fc20064029807b00ae0004020801880cf116c23487ce80830104018821f002218cc16e846308b618c423486f300f2059425b806b015a02bc03387050e5e10b43b285d70c1502be4d78377136502b623184690b9e10b40d3406b88b6118c25b8a2b149e28f40e884af10b9019e10f82ef05ca0f1c2e682170186019c46985ad145d019e236845b077201ac44d889103f6297451983a7122d0106005800513261f8400fc377131e233c1fc89a10c1e267a00cc00100ae01ec0058019003e011c020899303a2293a023c00b117e074446e4041843e01ec02b80010032007c057803f869228ba00fc21f001600fc020800511a2007400f8b58808300fc10f8011003216c402083c70b9a217a020c03f043e004400c8041008e22dc10f82ef05ca08541dd88c2808f1c1431a863316ee13d414f40418b62087c1bd88990a76173201fc03f0032002c4c98a2b149e23642d784df003a066436086c30dc619745ed822d04520cd402083a107ae12a43054041806e087c00882dd008224c402c8081034202a2020c00b1326007402081f900ce26dc1bc81a7147a10fc305403f8032087c008846d08b60ee4035803f1456293c48785af074e226c28785cc807f0064035845b08da0ee410f8011001600fc02388dd11660e9c42d40478b62087c1bd804680d7002c03581d3132d01ae0e881cf1225011e28780dc807f087c005800511a2241c146801f8d7a2bf400f89af06e613d4089401f808a079200cc21f0022002c31a86330c5e13c432c85690ade16742de8551003e006400289071466131c4d74019843e0bbc17282170032002c4618977137e055c47b40198016140401f8047117e266c479837b03f60064377404789b6073c0cb88b2807f2164429837b03f6238200fc00b132623644878a53136e073c36f401180160bbc16e81e90cb20a42000c057001600444c98a2b142a00040e6801f11b20dbc056803f0082010c022893112d626dc14a851b017a06ea00fc2ef043e0b7400581e9039a264c272802901be26dc0cc86bd15fa030c49887e1040a0dac2838a3d119e295a000c05700222854515800b1326000410f807b08da116c31786310fc20dbc46c801f008e1c14061890f076e073c1d287f6808f16f4309401f85de0b9405e821b0b7a01aa008c001043e01ec0058047000a2834272801f1466004410f800b000a007c51980cf141a0dd44688111051a241c06187048223002c00284e5005218d431786c3168e229451a84ef039215ba067c5a7001600145068029043e0bbc16e81cd03d22d643608b450dc61cdc5ee837511a2037c4d781fb0451007e506800b000a18d431786310b7a01ac4688375003e07342b686130a820e840f98a3503ce1c2457e81230221007e1ba85bd0016001401486350c5e18c40678b590742))) (q (ReplayFast.packedGroup 6 0x2cd2056c399029e0f740bc817706c6024607e801506ae1022047c5db04420c7c115408d870216e200ec231003901ee03b816880d30c5c04f806880b3016437c407988ee0d041204075890e30ba036c74d0e9e2bd457b845080d70adc115406984662c42033c4770bb61d64352404b8572176c104804a80cb16ec1de40638f5e03a43ef401d865e070410a81b30c5e0c6400e809b02ee0bca00ec3190c5e0cbc0e082db159a0072012c4430049017e23e817e80bb12643124057855e1722018c23d006100a63318028804f0ccc0134055891e0bb2028c31301e1013e14781c480970bf431d4049844e06aa023c3310bfd01160bc817706c6027400a835716f9010e252800b861e0cb4333800b06b9010633183c4807f11dc3f54035863215941c5403181460faa017c76b0ede1b5c349858505a20ce2016c483078500a62a7802907de11542308b2f05b20fb2014c2d505c22cbc22c83ec804f163433040258bca1cb2011c247058209ca010c2f50ac1002e0058414803f17f42fc84d0803b07041c68231042a2c4404681e88037129420e40198bb60adc1ff40178b2a16442684011810200cc02a400b8a222cbc29b8b62801314dc1364007894e0e742c883c8800b08dc10c40018002001400380090fc2002c16e82e50c620bac00b826b08420a8c208808f07f609bc1fc802110d6004443a887106f617dc51b401785ca0bac150860d002e0fe400c8a3706da288200cc01906da21f200cc3f90f7d005e17282eb054218343aa40098002001c17582e50a3601744744007800a000431a800710e6006c45a40078012001c00280010016005c4c789f914220dcc00e86970e3a21cc135896700d2235400c89d9144e16c41ea88b5074613bc520401d8016263c01484db165a2d140cd802309de010a00bc0050002002c00b862112fd005e0038009000a000403d801d06e6188426989f30052007c00b85c70b8628044fb8a05074613f41fa40178052007c269862f1156084450284fd0c361cc41fa8a070e6e13bc5a28a010a96005a00fc59d042228142cf861b140213bc503401d800e00240028001003a27342368463027627dc2d886a9110d007631080048013000400280070012176445a4009801227e4503837106e613d44f940098c42291c44586350c6613d4268851910e5001e0028025003e001c002800100160094318862f00f60b7417282eb10e622d400e800911250076202826f177900262ce800b0012188446a89d9131e26cc26d801d01c6289a004c873001627e44bf89cd1192269c4f984db11e214040228009032607cc50281e3004d001e00280010016009403d802d006216742e385c3004e1354017897f1192269c4fb8a05000e01140fe8925018a23fa017c02708da116c01a8621080a289c50883b5005d00c603d862f0c6219dc231845b096d00b6000800b0081001e28081450e6a2bf426d8049000e06bc502827f04fa29cc1358972804b009403d802d0b8e00143f082ef08da222c018803f00a601e406380c9010e03f201fc03108da116c028402d800200143f08047009e0b9416e833d005a00fc02583370c42276201fc00b05d60b7413782e508b618bc234887710da0a8c01f8020805b0b7400582eb000209bc172833d000a015c016886c80af0acc025404785ca0bac15087dd008e012e4fc837713ed011e057827d12ce0ddc4b2404185ba0bac137886f005b01040104025800a000400582dd08b618bc1758469005a0094027826f007e21ca020c63308b618bc23485e709ea102201fcbbd0811009601f86350c5e01044fc89b312ce2a743648b2d168a00944a68405142200a400b81cd0a82010e5208aa5144d0106175800b0c660b743178621008209bc5dd84bc8083101403a89f2807f002c4bf8621131d00b600088b50009008e4fc8255148d004647288c905ca0bac02188c2800b004403d877f0022000403d800b05de11b431982dd08b618bc01680410b2e012c44f85c503d6008c023803f00420fec1da8057000a27dc12a8a3480af015c02f836f13e6095450f405f8c5e222442c85db03a2298202bc00b1306265c1b7802e807f002c17782dd03d621bc42a803f06de015c0e88c0d1305015e6068a188047008c46389d510de0dbc60689d0808f002c46488bf008e0e44471404b800211a431786330082165c22d84eb0ba5010616e82eb0dfe174a016c01100f6000417282dd067a18bc318867b0c8e0532011c00b139a25ec12a89e88043002c010897f133e095c49e402192b2095412c89448023000401187e10042002c4c989fd13ba0b7417282eb005a004412a825314aa2544027840512d62854020833d136e0a841b2402d80a6002c4fe89dd05ba0b94175827104de00b4027840500f225ac50a8b13008226dc22b8364802318cc172863105d6004450a804100be26dc4fe82e505d6295c021c2a301cd010617282eb034e28ac1b58a3d084223a2010c00b132627f416e82eb11b201041388a5504aa21bc025801193ba002c4c9801110aa07440e78020808323644fe89dd145601940208043136d0106236846306e604ec27786a9149e16bc44340238016264c00089fd0046236400e8041136e011402b806314ae01b43648b4501662954515806586f20dbc51e83f91429018e31982e50c620bac02fc26b0a2e0a8430240578002) (q (ReplayFast.packedGroup 6 0x64402b87df001606b418e400b803a0c74005807d003a039c24b8435093601a404183cf0fd1020e21a8497010501a623a87ff0fe201a43fe40e78ff203cc07188470a920f3c00588490d6a1db421e80e6818f129c063405780ae06d403f4057803a01f42bf81b5034a015a034c3cf075e17ea02bc2390222063423a80f30f821f0c24b8435079e0ebc08140438cce155a00ec1910fda1f7c18e801d00d2126423a807d00ae0f3c08c843509621c8c57a8042823301f423a8057079e047a02bc829108e015c0d6881c80d30c7400e807d095201a4186849908ea1fa41e787e5086a12c439187250e4e2bd4592868d06fe1f6411a82bf040219dc58c87d70112046208fc1af104d04662a487db05fa17bc20b86b10572130416885a703ad01a619483f7047201a2081c1a9054d02be2f78118803b1f7c1af807d003a07bc0f9401d8fca11d400e8607002602bc416810d0bea0ad4549867103be2142057c23f020619c41a18269015d040e081882b00ae06b440f4103817e1dd457b86b5036a074a05fc155017d007611f8329026210d424b87eb036a080423a810309621adc3928af70039040e0c383cb00e21f82079c18d0f7901c605d8070817f109c402407d8fc60016002878080e301c406940698cee2cd2013c7fd0a96213200ec7ff0d4a1fc2002c1910009006e17b87f0800b0074002882302a211d400d84a9087a0ad40138837079e06c441d852b028e09e41ad87f5163217a43f08549011214840f1875d0c4d009e00d800502a200740348823056a10f423a807d036212c441d84950666009c092825f0bd220e4033881480fb0f2c0e24069904605d423a87230e4a2bd43418af7048220ec2528069106e0f3c081883909262c641fb80890fea15241d68395069d01a62528027032617e42fe866300d202fc41c401d832203cc0a88005003612a421e807d026a007203ec475095204d441b8681079e01f43e484b081e706443928151000a03cc2ce8af7003612a4081801d1071040e35a812e81e7001400d811f106d02fe35a87f480a3040c07980be803b05d405e85d5003a0142034c55300d10546002807e826b006c08fc237017a034c068835b06c60a1a021c2410fb9001618e8005008607cc00d404380360cac11a8b35026a010c23a81870366047c05c8219042a15cc17382ab0bd20d6c0dc8151079e07443f6415188ea213c0fc883c826b006c25485d50ced001600d832b046a0c7413280bd0b1e04d41ad80d3000a05445444187861a061c5d6839283f30f2c0e841f3846a0cac13281ad059507be1868187175a0e4c0d980b90b1e00120f5c0bd0b1e150a0f4c0bd0039079e1e786b683cb0c0c0458549079e078c36c86ba81cf039c0f1c4750d3e1a7436e41e1831a1eca084c23f0ce20c3c11d855d03de04240f540e981d20d7a0efc48d035a2a2441080e10849074e3f98079035a1fc200dc35f003603a6014848d01d22a220e8c49903c21942057c0af047e0ca435041cf85c204c2021c4930085072642686b50ff906ee0d58804837310ec21e878c83530c1c18087b4834306343e1411b8a8a1cca00dc01b023606443c7403b807606820a9c32502a5006e1d0801a8013133400441978b5e065a017c2f7005d069e18f880882530c7c1908810823720c400dc01b06b603c61e587e080a3124c33f86b9035213bc0d3401b8036064403f878f0f0a01443cb80f10f32046c24c86b501ba1adc3b186190b1103c63cb84a901e21e2415980dd023706d43c140dd85f6037200dc4a9003601fc08d80f10f9204a44188839087a1adc097c1b50fe904a63e487ab0f5a06ec35b81b50f45046e03f80518ec2124c31780e8803706e441d84a900361e2c3c986bf1046201c41c8323056a10f431580510d02162c37582c9102a046c56189f50bb60914180876307fa2e5432f812f04060a22028c8311072014441b8545036a15b432a8ac880a304a420f8ad0803706e4254878b0f26124c58c83f7100e20c441d808901261fd421e84750036198c41b8549044607242588453075a1c6436d86bb05fa20541b1805083931ca434783cd038b0d6c41741bb88760d6c3d4401b87ee124c0ba86b9035213bc00d81a7834e15aa00dc1290bf2006a0dcc1b908ea20c20dcc79d0363208c0d7c43d035712641b44009976e00220d3c6350a71067e318819e83431c842028284833713145544199955e065c56985a715b1065e2d185ad15a900a61ad8000803700a400f84d10b0e006a012c48b0049064e252877282ff11dc23c87d2829f0a14126814e82cb05dc1f241618732098a08dc8150d4a20e2060c2250836030208bc11b022d05762b985e907e1045e08b801482b709042f882b1059d055e10684c282a717c45d88240829f158c2aa84d0827f0acc09f40238622008a0a2c7530dd9050e2f480de81eb08bc0ef40a581ea02943a5413d8a42189a09dc66d0c3d04e6198866907a504de1a383aa824710f408cc2b900cd044e2f8882680d7176c0354111865a0a4a027c23b0aba11942ef828f009e14942e540f18662180406f40298b0600a2056c443091202b206fc4a701bd03a60ba814f06c60e7c59e40e78112061a005c4930015038e196866b015d037e20a86610b161a0206ec6b50442190a005c4a70015033e08a81190725031e245800a81672cf432440af847e) (ReplayFast.packedGroup 6 0x12bc56e40b7820202da08ec1311085045657986d481f7199436a40cd8ee203ec06640fd8d4a20aa05ac115028d024657a84270ca6047404e408d88760d32035c45f08d60f7a032c63107ba1294220806b06c203bc0bc806480d711041b080fc80d320540c787b480cb1224238839b0121007e15885f5003d010e21881a280830ac41228152807f0884035403988660ac403440258afe00942398b0308ea00e437380b50dc900e6012824f028200e40328041011a010c01f408d804a11cc58184790f7101060128473160612b423c847709520cd41c787c304420bdc02083b307d20624064853f0f6e1f84290808d027d01960128473160611e423b813d00ca002405ac2c501fe0ecc2f283e902e209d416f80b5162501962548064827b12a419a813c82830094267812f08e62c0c23c8477095204f2032c06502fd04f603287c2804b06b40124131909a04c42a48adc826321341e78842821f113407680f70bee104c303819515c503de411818f0f6d03b6076883a81e712643e480ed831e1f12012c0250da903263e080b9831e20da055c839031e1f0a04ec1b1106500962bf84cf058a0c2407687e9004a1f5c162824f099e00140558497007205140d181e70fc2022427387e2804b06b41628309099e03b401280c90fd5009616284cf000a02ac012809d0fd502ae217843101562bfa04ec24f099e00e40de8005058a02743e0884f02e60c0c3168327027a109a04ec24f099e00e405c809d0fc502e60f2816c813b093c2678005092e00e43f6838303121f82012c2c5049e1ffc0ea80ff08ba0094400871f02321ff43fc84cf0fc210cc1c18038810f068c3f04015810e03a405c809d0d460052076c23f1626175c16f8005082603fc0a5800d0a3d01ce0bb83e100e503260ea82c50afd02d608780b4816f072442040b5804a03fc1d985e502ce09d40068690812f0c5438881ae810f071c05a839b012e021a04cc7e902ca1f5a00bc4890732005a039c631094e310201ec0f30f21001600287e4800f04c41e440058dea001c01e83a1000a0b141848072807b0e8400282c5061212a40cf8099047200f438a833c8133067c04c83a1000a0b1418484a90cee03da04cc3a1000a0b1404c832d1626087c22180ff15fe050406487e10a5e0f2c3f580db016e07745404073853608fc58982df01da09240ca807300de0582076c3a101da00120cfc3a1004a00120b6c7b10f8a1f040a7c327033d03de19f82df01d903a606980d100de027204cc24901ee1b3404980990726045c0378166807b08e41a140078dea03a43f182c504920c2401e800681db110c07f814e800f0b14254816d000e19dc0768342800f0c24162862f000d05b6162832d03aa2c4c076c21f04720d6c3f080db0fd61fa405bc3d10fae1a2c080403d853608fc19e82e1032a01cc0378015013a12aa003c3990492123c00380bb016e027400a80ed076e01cc01e816702de09bc1748418802300440b640e981d21bd20d0c1a10f2d05160de8223028a04020b2c1010fd505860b08164809f065402740ad80520bc405641b1831e1ef2020c3150081002623b84790f85001e251862f091e001c00441498072200a083c0a302a900e60d880390292041a0d1c47702020f441d74149858a0c240d187ef02a208e40a4880516261ecc16f832d10220fcc12041a3858a0c243a380ff0f6604643f081a3101a06dc11f866b03ee2c4c408880505be090413983890ee9068e21d84770202151c29083d10ed61db4347869f0b7212c410f849916260cb4408414f8ab62bfa0a0c4470415041e0d88807031e05043d94039836206d4407814f058a075410e830903721ecc408880d08f200e40a88239100a2c4c0d582e1079e00d44044039843a1ecc23c880d058a075440884a90bca0ecc1f48171070a201416f84f3035600e415e81a3079e041c40441b58362201c407818f036906e64078433004a202a0dac21d0f6506c640181b10f0a002c36781e0836306c40058784836312a40828792835f010403241a988661bea0cfc223033d04862f18722805300a409041938bde064a0cfc4990aee15241a54065862a01920c9c577079e0742032c5e50aae138433f40318146157c0328030830f02840684091891202420afc07302be2b5a098c39909122b145da8b4282571244098400f85ae2a6a006c00f001a04aa0b2c1030029058612483630135042633881b7039e04220aac07701a9054611c85d6826b028c2b28134829f19c414d414b8ab6059a0a3c24b01de2e0a09ec7750486192a08cc077023104d62478574820f123c2f2810706ae119a004c3990011007e21b813c801305940044017816e02ec00a809d06ae0eda004cb4d00120d8c09a4007894a123c3178399184205940038363013a0ee40a58017003e0f8c171819e825f129c05e812e826b02742ba4131894602840ba8160825f1664610411d8bd20472092c0fd02d1047e05e8276823311340b740fb80de0052023c3310632011c1cb85950b221a22023c0fb0b2a164432b83190916011c0a740fb894e0cc418c86610636122c1428423008d03b607680fb0029040e0e184aa81cf0a7420b40af8802018a041c54b0d6a0b4c3b5407d8be20ac403e824503e901f617f867280d317d403340478bba1784023400b80161f8a02bcb170201007621a80ae8017)))) (q (q (ReplayFast.packedGroup 6 0xdc22680b501de0b1c0b740078fc20054004852b002a00e4004832d04722c4c3ed843b001208e4185832d067a0ab408881a5002200640038521042604443f5400780220bfc21d800904720c2c196833d055a044401281a502e6001c41482450646213431585db161e019c2c987630ed217b42f980e5172a1a1434681bf04b618a45ac84db02ad006621d8011101a1484109880e802b1f8400c8011001212a40178231038200ec018830b004a03d41338035109e20b400a8820806300c401dc009005e0064254803b0616099c00481c1046200d429e82ad0656009424c801108f210ec06d805507a212c4393868d0c4e17a42f78113017a128c02d8bea80ab20a402f8840807712640178019002211e421d803b07a206ac258872515ee0154011c17b0012063c0558823161e0a0c03480ff0bb2008a02ac01108f206ac0048011031e07a4411403b81720042017c02f0fd90056422852107a210ec23c82ff0562091400a884b0916110c1ee803b0bb218a43ab875d0dd21a0c34f825d096203840be8453026e102201dc48b081600ec203402f805e006400480250472004423c84a90876015402e867701020d0c162881c80bb10ec008847900120154414805f026a2102017c0310032004421d802e806300440bd80ec805f11e40c78837005e201a00cc7e10012017401880090e82006400487410fc60024008874100c2009421d84790fda0f2c0a4849900be0c9c25880791025018621d814908f205ec07980ed00c201a4258832700f3048400240198012004403c802500320024012801108f21fb421d83cb0932017c2588b2301f901e60c7817b107203cc030808c806300440c7800908f205ec254803100ba01cc0798807106203b4030843b064e017c25880f701221c8a018c097006101ce11e810880cb042c032406f832a0a6a032c44d0249017e1e58475087606aa02ec23d0382163c05e87a5065e150a008c03900120c2c11c87af04c2027c0c080a5019603ac00880b08073002459f86d4806f0554038809a803f028c244847b006e2d0c00b801f06ae076c0664037891201ca012c30b02a1001e0e6800680230254081400b825a002a007c0090dca04d4055400d879e0d42004c7d7000f001c0078747004a08fc01b800900ee113413b80d500220b0c3ed87eb0fba00fc01c87e500ca003201fc7ed00f61f6a004c00f000e126c3f0843b006e1fb424c80090fd600fc3f14009801e1d1c01b8009000e08fc01287db015a01740f587eb0d4a01e43b1880503b2209a02ec0b5003d00de0078007047e1d1c012830f0ce21c4424581110bae0f9c2ec8037085e10ec00687e0806f1f6c01b87ec8087125c021401f802e03a200ac43b07a2125c2db801e800f1fa400a800f0e8e017402f87af0fd61f640a2808901161f8c2538399091201cc00b800680bf0054063800e80bb01bc00a800f046a044402f82c301321fac3ee87690ed6151c2ed80390d1a1a3c3f280d90876017202fc00f0e8e005411a811100de1ebc04c87eb0eda151c2ed812f0fc60f3c02f808b03c6038421d81190fc1005600a87e88103213c42684a90cee1a5403c8828802b020400a87ed013200cc3ec4081801e08d400a84a90cee1fb4007869500de01ee3f580790fb9005600a87e880ab12641e88383037500563f68015001e0c3c03d843b0fc201543ec814f0fc501ee187874700f601543d787d903ca1f8a03dc7af0fb211e4017405580ee113402a4015801e1d1c3f4801508f21eba00ac00f046a0c3c3f685d70dfa0cac00a843b023e1f8202ac05506a614a200ac0150fba06ac035c3cf0fc50056245862f00aa02f41cc801501a601ac07781590d661032037c0250fb500ce58b837e802301dc008820a801b01dc13b80d5010202a4019816906b6003202ec52107a2188c0ae85b2807f03c435b403782b61f72017c49907061f8200cc843108a01e4412400f801e1fd407d86d5005e017401b800f0daa009401f80190fc206a4362405d801e03ec43f403f80ee03e4324844d023205a406782c6806f1b540078af31101006624b8832801f003c01f87f90daa045400c87e101f2089401b864906aa024c08b4019801e00943f887ff0eb61db434f86d501f61fdc23a84a9079610ec2588019093217a4400864501bd00fe00780fb0fee11d401287f10daa12a42198af30ffe00e400c87f30bd217bc0438800806f03e422183dd030a19240b5816905ae024c037815e801f003c07d86d5005f03e422182250c9200dc04980c1022e01ea007c0fb0daa03e40078115007e061432482d505b20224012884910321bdc15b86b5010600bc40582270f4a211a01fc6d501f21924044818505b20b5408a800f08ea017401284a9007e10cc3f58143003100fe24b881f010610cc0a481e70f4a2072007c0fb107e045407d8025001e069c3638817108600fc404400f822a1b5407d802501f21b1c40b8843086600e400c88250bd2061432480b5019e0e4c0d9800e810f0cc406f405d8daa03ec012805d01f22bcc0c286490d8e0b5416c8089016e039c41f8083010d039e08080830f4a04a407388108203205c42285ef0866006205bc8511092207c01082210f4a203a043c7a51015017636a871f01f612a4579867d0ada047405b876315ea021c427805d108d021e080842f089a021a080c54715c2) (q (ReplayFast.packedGroup 5 0x1400a80230efa00243e2800b003a007c01e4015804a0054003812705aa0b643d28007014e1fd40c1812705ba0284014812b106500a60078837000e010c27387e0802b009400380a7002a00340ba802910650056403801500121f2400788370fea015c1284015801220ea007c015004a0064002800e803f01140144009801200bc37a4009800a002400f81910f0d007e004802f102900460958790801f007c3d64009805e001425487930032004400481230bd2002c096802f0952003c16a80de80230024017801e80130024002835f014e001a004c0090f2e001c097802f08ee00240088782805f0054012c6cf000d003e0938792801b003c00680070322063401186cf020a2052011c0050afe1ed2006c007004a049c16a802301c6003c00686370952050c0914025804612a4002849b0f25008e00780070322008c36787de8047003c0068005003a18e200fc1911071006625c8006801b001c002800d0d9e1c440d0400d801e06440068838801f0014007857f0f0d003e003800f0d9e0056002835e801f001c002800d0daa060c05387830f2e11dc00780118f0a1e2c15b808e801f08dc0288186801b001c00284b900fd001e002800b0f0100160048007000a08c408f4005801a0024002803904720cb458987da801b0014003801108f200240078239034a044400a835b0fd21f9424b87e3001a1faa00ac239020d003e0038011001e05ec011400f800a003c00880b90866125c0038011049e11e40bd8009089a007c37283cf06a202ac02380f705620b1c55f400f801208f4003824f006e03bc05a82c7023100163f68019000e0d6c00780051031003e004800f004a001c00a823902aa028c24c801108f210cc05f87790d3e12c403587e880330064003835b0fc90066004800f004a104c303843304720054003801902aa213c41680a30bea21141e7844d159d0066004800f004a00641938325100900662f78009001e009420986070866125c0088239002a001c03b8479082e1ddc3bc86f10d3e12c406a80a3012a01c400c802f079e20940328040805f05cc414844d00fa2ad200cc809079e2032007c011001e1bd40bd8068801f003c00a8011003220dc403883b107200cc5874019831e0042007c015002205ec31b800f000e0064011c35b01390066008818f08f205ec21980ed0192064c4034015802a0024003807700320094037803e8033004400a800700ee05ec00c814900d203b40028433084e1dd457b802304f6043a00cc0070022063c00a817b01da02ac403835b064e2c3c2e0809c802b001c0048077002205ec0398015009e01a200ac009000e01dc11e8073049e) (ReplayFast.packedGroup 4 0x6c3f684a1004212143f54021804e10e401c80068037008400d86a68073012c2b88686806b00343ef402983060284014402f8732001c24f861f0b8e170c0f680c50791009e01380068033191c003401585f20bdc3e3400d805e009411f800d002a00f401d8039000e087c00c803f060a06f435d808903961ebc01a87e2807f1b5c3b586b50fc5006601287d6801b00943eb8025007a1b3c00c8007027600ec01c821f0fda151c193857700da16d4343800d0f5e1ab43b18af508061f9201ec02f0fd500ee11f87e8807308d43ec40378516001a01ac3030e89006618383050f8d00460088199003206642d285ab1575002e0058366800b00140038641015d00ce0c587b68063112c3c0402f8c82001a016c085026500a61de83fb0059009e1df878080332adc2d08ab8802b006400a4025800e009411c80ae804b0074011c44b000d007600e801f8902001a00ecb73000d006608d87f70a8e210a00ac027108100460cb81990b5216c4572400f83161f0a006c445093a12ea005c3c101ad002611e809b01a9001600283b10fcd001e3f380058016063c0c880050efa001c09382dd03060024002800b03220042004c007000a002c0c88335001212a400687950f261e640828019014e0c843c3879700921e0a005c00b000a05ec1af400b801e))) (q (ReplayFast.packedGroup 3 0xc400340218966001a00dc66f000d006633a8006802b12d4003400582c600140cd40138892001a007c43f000d003600c87e5043e001c012800d004e006c11b8035005e00e4209812d001e005409c86d100260b34547810d0065005600a8020801f19a43378029001d00e600d802f006a08dc0138025000e087c03a85590fd600a617d82bb0d4e200440880dd1089005615d80150d4d00860c587c48037009c006801b025a018a00dc1ad000e009c21c8025043e00d415d87e900361fb4250848500421ffc3f885db0ae21a1c314875715ee17ec5bf87f70a7e00a2010c1ad0fb6001c01a87e9035a087c01280270576) (q (ReplayFast.packedGroup 2 0xe00e8007000a171c00d801d002a00040048001003a001400c85c7025a14fc00180210016030c02680630c9200b4059400b81a200ac0968a8c801314fc00180d3017607c400583e100120672002c005003a005429f8001001a000c005802701a5002e05d800a804f003c1544025801a053402c80d2800f) (ReplayFast.packedGroup 1 0x7400980010006008c00f8007002e05dc0024003801a008c0078013006e000c0128007078e00442e687e8800f003406980d100a60a1a002c3e103e1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21817 : (runProg 6 (evenMask 217) (s21817,get4 s21817 0) p21817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h60 h64 h79 h80 h84 h99 h103 h104 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4189 u15 15) u20 20) u79 79) u84 84)
  have u81 := (R (R (R (R Z4190 u15 15) u20 20) u79 79) u84 84)
  have u33 := (R (R (R (R Z4191 u15 15) u20 20) u79 79) u84 84)
  have u97 := (R (R (R (R Z4192 u15 15) u20 20) u79 79) u84 84)
  have u72 := (R (R (R (R (R Z4768 u8 8) u15 15) u20 20) u79 79) u84 84)
  have good : Claims4 f s21817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5221 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1160,Z6516,Z1160,Z1160⟩,(R u106 Z2180 106),Z3044⟩,⟨⟨(R u65 Z221 65),(R (R Z5371 u20 20) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1370,(R Z7010 u104 104),Z1370,Z1370⟩,(R u109 (R u106 Z2356 106) 109),(R Z3316 u124 124)⟩,⟨⟨Z502,Z6062,Z502,Z502⟩,(R u29 Z1507 29),(R u49 Z2579 49),Z3615⟩,⟨⟨(R Z718 u80 80),Z6362,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u99 Z1847 99),(R Z2813 u39 39),(R (R (R (R Z4921 u15 15) u20 20) u79 79) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5246 u15 15) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1203,Z6564,Z1203,Z1203⟩,(R u99 Z2224 99),(R u60 Z3072 60)⟩,⟨⟨(R u72 Z288 72),Z5555,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1407,(R Z7541 u104 104),Z1407,Z1407⟩,(R u109 Z2411 109),Z3370⟩,⟨⟨(R Z559 u79 79),Z6118,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u29 Z1557 29),(R u60 Z2645 60),Z3756⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z6396,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,Z1924,Z2843,(R (R Z4943 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5281 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1249 u84 84),Z6636,(R Z1249 u84 84),(R Z1249 u84 84)⟩,(R u106 Z2270 106),Z3183⟩,⟨⟨(R u103 Z345 103),Z5978,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1442,(R Z7706 u104 104),Z1442,Z1442⟩,(R u49 Z2491 49),Z3491⟩,⟨⟨Z575,Z6184,Z575,Z575⟩,(R Z1656 u80 80),Z2737,Z3813⟩,⟨⟨(R u93 Z1070 93),Z6438,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u103 (R u99 Z2016 99) 103),Z2873,(R (R Z5069 u15 15) u79 79)⟩⟩,⟨⟨⟨Z141,(R (R Z5325 u20 20) u84 84),Z141,Z141⟩,⟨Z1344,Z6680,Z1344,Z1344⟩,(R u109 Z2319 109),Z3263⟩,⟨⟨Z459,Z6016,Z459,Z459⟩,⟨(R u93 Z1490 93),(R Z7826 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2530 49),Z3546⟩,⟨⟨Z606,Z6246,Z606,Z606⟩,(R u99 Z1800 99),Z2777,Z3868⟩,⟨⟨Z1134,Z6476,Z1134,Z1134⟩,(R u109 (R u106 Z2116 106) 109),(R u106 Z2989 106),(R (R (R (R Z5198 u15 15) u20 20) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5226 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1172,Z6528,Z1172,Z1172⟩,(R u106 Z2184 106),(R Z3049 u124 124)⟩,⟨⟨Z247,(R (R Z5380 u20 20) u84 84),Z247,Z247⟩,⟨Z1381,(R Z7207 u104 104),Z1381,Z1381⟩,(R u109 (R u106 Z2360 106) 109),Z3328⟩,⟨⟨Z506,Z6074,Z506,Z506⟩,(R u93 Z1527 93),(R u113 Z2602 113),Z3632⟩,⟨⟨Z722,(R Z6371 u104 104),Z722,Z722⟩,(R u99 Z1854 99),(R u103 Z2819 103),(R (R Z4925 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5254 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z6606 u104 104),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,(R u99 Z2233 99),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z298,Z5757,Z298,Z298⟩,⟨Z1411,(R (R Z7545 u64 64) u104 104),Z1411,Z1411⟩,Z2435,Z3382⟩,⟨⟨(R Z563 u79 79),Z6132,(R Z563 u79 79),(R Z563 u79 79)⟩,(R u93 Z1580 93),(R (R Z2676 u84 84) u124 124),Z3761⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6410,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,Z1943,Z2850,Z5002⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5301 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),Z6648,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u106 Z2279 106),Z3207⟩,⟨⟨(R u72 Z391 72),Z5988,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R Z1462 u124 124),(R Z7726 u64 64),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u113 Z2508 113),Z3500⟩,⟨⟨Z580,(R Z6202 u104 104),Z580,Z580⟩,(R (R Z1733 u33 33) u42 42),Z2750,Z3823⟩,⟨⟨(R u93 Z1083 93),(R Z6448 u64 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R u103 Z2027 103) u104 104),Z2884,(R (R Z5076 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5336 u20 20) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1349,Z6684,Z1349,Z1349⟩,(R u109 Z2323 109),Z3298⟩,⟨⟨(R Z483 u42 42),Z6030,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1494 93),Z7844,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2550 113),Z3564⟩,⟨⟨(R Z613 u80 80),Z6270,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1818,Z2782,Z3876⟩,⟨⟨Z1142,Z6484,Z1142,Z1142⟩,(R u106 Z2165 106),Z2999,(R (R (R (R Z5204 u15 15) u20 20) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5234 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1181,Z6544,Z1181,Z1181⟩,(R u106 Z2188 106),(R u60 Z3055 60)⟩,⟨⟨(R Z273 u8 8),Z5427,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1391,Z7390,Z1391,Z1391⟩,(R u109 Z2364 109),Z3337⟩,⟨⟨(R Z534 u15 15),Z6082,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u93 Z1531 93),(R u113 Z2612 113),Z3639⟩,⟨⟨(R u16 Z796 16),Z6378,(R u16 Z796 16),(R u16 Z796 16)⟩,Z1864,(R u103 Z2827 103),(R (R Z4931 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5259 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u72 Z1230 72),(R Z6614 u104 104),(R u72 Z1230 72),(R u72 Z1230 72)⟩,Z2247,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5954,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u60 Z1417 60),(R Z7662 u104 104),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R Z2456 u64 64),Z3417⟩,⟨⟨Z567,Z6148,Z567,Z567⟩,(R u93 Z1592 93),(R (R Z2680 u84 84) u124 124),Z3773⟩,⟨⟨(R Z962 u17 17),Z6422,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1968,Z2859,(R (R Z5058 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5312 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1315,Z6658,Z1315,Z1315⟩,(R u45 Z2297 45),(R Z3232 u64 64)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),(R Z6000 u104 104),(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u29 Z1474 29),(R (R Z7802 u64 64) u104 104),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3506⟩,⟨⟨Z585,Z6212,Z585,Z585⟩,(R (R Z1737 u33 33) u42 42),Z2763,Z3829⟩,⟨⟨Z1108,Z6456,Z1108,Z1108⟩,Z2047,(R u49 Z2895 49),Z5122⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5346 u20 20) u84 84),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1355,Z6694,Z1355,Z1355⟩,(R u109 Z2328 109),Z3305⟩,⟨⟨Z491,Z6046,Z491,Z491⟩,(R u93 Z1498 93),(R u113 Z2554 113),Z3575⟩,⟨⟨Z618,Z6278,Z618,Z618⟩,Z1832,Z2786,Z3880⟩,⟨⟨Z1147,Z6494,Z1147,Z1147⟩,(R u106 Z2172 106),(R u60 Z3006 60),(R (R Z5209 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5241 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1197,Z6552,Z1197,Z1197⟩,Z2219,(R u60 Z3062 60)⟩,⟨⟨(R u72 Z284 72),Z5469,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1396,(R Z7514 u104 104),Z1396,Z1396⟩,(R u45 Z2385 45),Z3353⟩,⟨⟨Z546,Z6092,Z546,Z546⟩,(R u93 Z1535 93),(R u113 Z2616 113),Z3679⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6386,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,(R u109 (R u103 Z1899 103) 109),(R u103 Z2833 103),(R (R Z4936 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5266 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u72 Z1241 72),(R (R Z6628 u64 64) u104 104),(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u60 Z2252 60),(R Z3179 u64 64)⟩,⟨⟨(R u72 Z332 72),Z5962,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u60 Z1429 60),Z7674,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R (R Z2485 u80 80) u104 104),Z3456⟩,⟨⟨(R u16 Z571 16),Z6156,(R u16 Z571 16),(R u16 Z571 16)⟩,(R Z1628 u64 64),(R u113 Z2713 113),Z3795⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6430,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,(R Z1974 u104 104),(R Z2866 u64 64),(R (R Z5062 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z5317 u20 20) u84 84),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1327,(R Z6672 u64 64),Z1327,Z1327⟩,(R u109 Z2315 109),Z3243⟩,⟨⟨(R u1 Z408 1),Z6008,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),(R Z7808 u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2525 49),Z3533⟩,⟨⟨Z599,Z6224,Z599,Z599⟩,(R Z1761 u97 97),Z2773,Z3860⟩,⟨⟨Z1120,Z6468,Z1120,Z1120⟩,(R (R Z2055 u8 8) u39 39),Z2946,(R (R (R (R Z5194 u15 15) u20 20) u79 79) u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5353 u20 20) u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1359,(R Z6712 u64 64),Z1359,Z1359⟩,(R u45 Z2333 45),(R Z3312 u124 124)⟩,⟨⟨(R u106 Z498 106),Z6054,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u29 Z1503 29),(R u113 Z2558 113),Z3591⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6354,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1836,(R Z2808 u39 39),Z3885⟩,⟨⟨Z1154,Z6508,Z1154,Z1154⟩,(R u106 Z2176 106),Z3037,(R (R Z5216 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5222 u15 15) u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1161,Z6518,Z1161,Z1161⟩,(R u106 Z2181 106),(R Z3046 u124 124)⟩,⟨⟨(R u65 Z227 65),(R (R Z5373 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1374,Z7029,Z1374,Z1374⟩,(R u109 Z2357 109),Z3317⟩,⟨⟨(R u106 Z503 106),Z6064,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u29 Z1508 29),(R u49 Z2586 49),Z3617⟩,⟨⟨(R Z719 u80 80),Z6364,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u99 Z1848 99),Z2815,(R (R Z4922 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5247 u15 15) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1205,(R Z6568 u64 64),Z1205,Z1205⟩,(R u99 Z2229 99),(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u72 Z289 72),Z5589,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1408,(R Z7542 u104 104),Z1408,Z1408⟩,(R u109 (R u103 Z2419 103) 109),Z3372⟩,⟨⟨(R Z560 u79 79),Z6122,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u29 Z1564 29),(R Z2651 u20 20),Z3758⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z6402,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1936,Z2844,Z4955⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5283 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1254,Z6638,Z1254,Z1254⟩,(R u106 Z2272 106),Z3195⟩,⟨⟨(R u72 Z380 72),Z5980,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1445,(R Z7708 u104 104),Z1445,Z1445⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3495⟩,⟨⟨(R u16 Z576 16),Z6186,(R u16 Z576 16),(R u16 Z576 16)⟩,(R Z1657 u80 80),Z2744,Z3816⟩,⟨⟨(R u93 Z1076 93),Z6440,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u103 (R u99 Z2020 99) 103),Z2875,(R (R Z5071 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z5328 u20 20) u84 84),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1346,Z6681,Z1346,Z1346⟩,(R u109 Z2320 109),Z3292⟩,⟨⟨Z471,Z6020,Z471,Z471⟩,⟨(R u93 Z1491 93),(R Z7832 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2531 49),Z3547⟩,⟨⟨Z607,Z6254,Z607,Z607⟩,(R u103 (R u99 Z1809 99) 103),Z2778,Z3873⟩,⟨⟨Z1135,Z6478,Z1135,Z1135⟩,(R u109 Z2121 109),Z2990,(R (R (R (R Z5199 u15 15) u20 20) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5229 u15 15) u79 79),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1175,(R Z6538 u104 104),Z1175,Z1175⟩,(R u106 Z2185 106),(R Z3050 u124 124)⟩,⟨⟨Z267,(R (R Z5385 u20 20) u84 84),Z267,Z267⟩,⟨Z1382,Z7285,Z1382,Z1382⟩,(R u109 (R u106 Z2361 106) 109),Z3331⟩,⟨⟨Z512,Z6076,Z512,Z512⟩,(R u93 Z1528 93),(R u113 Z2603 113),Z3633⟩,⟨⟨(R u16 Z789 16),(R Z6372 u104 104),(R u16 Z789 16),(R u16 Z789 16)⟩,Z1858,(R u103 Z2821 103),(R (R Z4926 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5256 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z6608 u104 104),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,(R u99 Z2235 99),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z300,Z5784,Z300,Z300⟩,⟨Z1412,Z7559,Z1412,Z1412⟩,(R u16 Z2444 16),Z3385⟩,⟨⟨(R Z564 u79 79),(R Z6138 u104 104),(R Z564 u79 79),(R Z564 u79 79)⟩,(R u93 Z1581 93),(R Z2677 u84 84),Z3762⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6412,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,Z1946,Z2852,Z5003⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5302 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),(R Z6652 u64 64),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u106 Z2281 106),Z3208⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z5990,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),Z7761,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u113 Z2511 113),Z3501⟩,⟨⟨(R u16 Z582 16),Z6206,(R u16 Z582 16),(R u16 Z582 16)⟩,(R (R Z1734 u33 33) u42 42),Z2754,Z3825⟩,⟨⟨(R Z1091 u81 81),Z6450,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2041,(R Z2887 u104 104),(R (R Z5079 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z5340 u20 20) u84 84),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1352,(R Z6686 u64 64),Z1352,Z1352⟩,(R u109 Z2324 109),Z3299⟩,⟨⟨Z486,Z6034,Z486,Z486⟩,⟨(R u93 Z1495 93),Z7846,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2551 113),Z3566⟩,⟨⟨(R Z614 u80 80),Z6272,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1829,Z2783,Z3877⟩,⟨⟨Z1143,Z6486,Z1143,Z1143⟩,(R u106 Z2166 106),(R u60 Z3000 60),(R (R (R (R Z5206 u15 15) u20 20) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5235 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,Z6546,Z1193,Z1193⟩,Z2189,(R u60 Z3056 60)⟩,⟨⟨(R u72 Z275 72),Z5434,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1393,(R Z7397 u64 64),Z1393,Z1393⟩,(R u109 Z2365 109),Z3339⟩,⟨⟨Z536,Z6084,Z536,Z536⟩,(R u93 Z1532 93),(R u113 (R u99 Z2613 99) 113),Z3641⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z6380,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,(R Z1870 u104 104),(R u103 Z2829 103),(R (R Z4932 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5262 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1231,(R Z6616 u104 104),Z1231,Z1231⟩,(R u60 Z2248 60),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),Z5956,(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨(R u60 Z1420 60),(R Z7663 u104 104),(R u60 Z1420 60),(R u60 Z1420 60)⟩,Z2467,Z3422⟩,⟨⟨Z568,Z6150,Z568,Z568⟩,(R u93 Z1594 93),Z2681,Z3774⟩,⟨⟨Z979,Z6424,Z979,Z979⟩,Z1969,(R Z2861 u64 64),(R (R Z5059 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z5313 u20 20) u84 84),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1321,Z6660,Z1321,Z1321⟩,(R u45 Z2303 45),(R Z3234 u64 64)⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),Z6002,(R (R (R u72 Z404 72) u80 80) u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨(R u29 Z1483 29),(R Z7803 u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2522,Z3527⟩,⟨⟨Z593,Z6214,Z593,Z593⟩,(R u106 Z1749 106),Z2764,Z3830⟩,⟨⟨Z1111,(R Z6462 u104 104),Z1111,Z1111⟩,(R (R Z2052 u8 8) u39 39),(R u113 Z2921 113),Z5146⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z5347 u20 20) u84 84),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1356,Z6696,Z1356,Z1356⟩,Z2329,Z3306⟩,⟨⟨(R u106 Z492 106),Z6048,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u93 Z1499 93),(R u113 Z2555 113),Z3582⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6280,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1833,Z2787,Z3881⟩,⟨⟨Z1148,Z6496,Z1148,Z1148⟩,(R u106 Z2173 106),(R u60 Z3008 60),(R (R Z5210 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5242 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1198,Z6554,Z1198,Z1198⟩,(R u99 Z2220 99),(R u60 Z3066 60)⟩,⟨⟨(R u72 Z285 72),Z5477,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1401,(R Z7523 u104 104),Z1401,Z1401⟩,(R u45 Z2394 45),Z3355⟩,⟨⟨Z547,Z6094,Z547,Z547⟩,(R u93 Z1536 93),(R u113 (R u99 Z2617 99) 113),Z3689⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6388,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,(R u109 Z1906 109),Z2835,(R (R Z4937 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5267 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1242,Z6630,Z1242,Z1242⟩,(R u60 Z2259 60),(R Z3180 u64 64)⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z5966,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u60 Z1432 60),Z7678,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R (R Z2486 u80 80) u104 104),Z3470⟩,⟨⟨(R u16 Z572 16),Z6178,(R u16 Z572 16),(R u16 Z572 16)⟩,Z1650,(R u113 Z2726 113),Z3799⟩,⟨⟨(R Z988 u81 81),Z6432,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1975,Z2867,(R (R Z5064 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5318 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1329,Z6674,Z1329,Z1329⟩,(R u109 Z2316 109),Z3258⟩,⟨⟨(R u65 Z434 65),Z6010,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1487 93),(R Z7810 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2526 49),Z3534⟩,⟨⟨Z600,Z6238,Z600,Z600⟩,(R u103 (R u99 Z1796 99) 103),Z2774,Z3861⟩,⟨⟨Z1125,Z6470,Z1125,Z1125⟩,(R Z2056 u8 8),(R u60 Z2959 60),(R (R (R (R Z5195 u15 15) u20 20) u79 79) u84 84)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5359 u20 20) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,(R Z6798 u104 104),Z1360,Z1360⟩,(R u45 Z2337 45),(R Z3313 u124 124)⟩,⟨⟨Z499,Z6056,Z499,Z499⟩,(R u29 Z1504 29),Z2575,Z3594⟩,⟨⟨Z671,Z6356,Z671,Z671⟩,Z1837,Z2809,Z3886⟩,⟨⟨Z1155,Z6510,Z1155,Z1155⟩,(R u106 Z2177 106),Z3038,(R (R Z5217 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5223 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1165,Z6520,Z1165,Z1165⟩,(R u106 Z2182 106),(R Z3047 u124 124)⟩,⟨⟨(R u65 Z233 65),(R (R Z5377 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1377,(R Z7087 u104 104),Z1377,Z1377⟩,(R u109 Z2358 109),Z3319⟩,⟨⟨(R u106 Z504 106),(R Z6070 u104 104),(R u106 Z504 106),(R u106 Z504 106)⟩,(R u29 Z1509 29),(R u49 Z2588 49),Z3619⟩,⟨⟨(R Z720 u80 80),(R Z6369 u104 104),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u99 Z1852 99),(R u103 Z2816 103),(R (R Z4923 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5249 u15 15) u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1210,(R Z6602 u104 104),Z1210,Z1210⟩,(R u99 Z2230 99),(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z290,Z5711,Z290,Z290⟩,⟨Z1409,(R Z7543 u104 104),Z1409,Z1409⟩,(R u109 Z2420 109),Z3373⟩,⟨⟨(R Z561 u79 79),Z6128,(R Z561 u79 79),(R Z561 u79 79)⟩,(R u29 Z1566 29),Z2660,Z3759⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6404,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,Z1937,Z2846,Z4957⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5284 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1255 29),Z6640,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2273,Z3197⟩,⟨⟨(R u72 Z382 72),Z5982,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1451,(R Z7710 u104 104),Z1451,Z1451⟩,(R u113 Z2506 113),Z3496⟩,⟨⟨(R u16 Z578 16),Z6192,(R u16 Z578 16),(R u16 Z578 16)⟩,(R Z1658 u80 80),Z2748,Z3818⟩,⟨⟨(R u93 Z1077 93),Z6442,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u103 (R u99 Z2021 99) 103),Z2877,(R (R Z5072 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5330 u20 20) u84 84),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1347,Z6682,Z1347,Z1347⟩,(R u109 Z2321 109),Z3293⟩,⟨⟨Z476,Z6024,Z476,Z476⟩,⟨(R u93 Z1492 93),Z7833,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2532 49),Z3550⟩,⟨⟨Z611,(R Z6264 u104 104),Z611,Z611⟩,(R u103 (R u99 Z1810 99) 103),Z2780,Z3874⟩,⟨⟨Z1138,Z6480,Z1138,Z1138⟩,(R u109 Z2122 109),(R u106 Z2991 106),(R (R (R (R Z5202 u15 15) u20 20) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5231 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1179,(R Z6540 u104 104),Z1179,Z1179⟩,(R u106 Z2186 106),Z3051⟩,⟨⟨(R Z269 u8 8),(R (R Z5386 u20 20) u84 84),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1383,(R Z7312 u104 104),Z1383,Z1383⟩,(R u109 (R u106 Z2362 106) 109),Z3333⟩,⟨⟨Z522,Z6078,Z522,Z522⟩,(R u93 Z1529 93),(R u113 (R u99 Z2604 99) 113),Z3635⟩,⟨⟨(R u16 Z790 16),Z6374,(R u16 Z790 16),(R u16 Z790 16)⟩,Z1859,Z2822,(R (R Z4927 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5257 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z6610 u104 104),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,Z2238,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z5907,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1413,Z7625,Z1413,Z1413⟩,(R u16 Z2450 16),Z3386⟩,⟨⟨Z565,(R Z6140 u104 104),Z565,Z565⟩,(R u93 Z1583 93),(R (R Z2678 u84 84) u124 124),Z3763⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R Z6418 u104 104),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,Z1948,Z2853,Z5010⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5308 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),Z6654,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u106 Z2283 106),Z3209⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z5992,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z7797 u104 104),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u113 Z2512 113),Z3503⟩,⟨⟨(R u16 Z583 16),Z6208,(R u16 Z583 16),(R u16 Z583 16)⟩,(R Z1735 u33 33),Z2757,Z3826⟩,⟨⟨Z1095,Z6452,Z1095,Z1095⟩,Z2042,(R Z2889 u104 104),Z5093⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z5341 u20 20) u84 84),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1353,Z6690,Z1353,Z1353⟩,(R u109 Z2325 109),Z3300⟩,⟨⟨Z488,Z6036,Z488,Z488⟩,⟨(R u93 Z1496 93),(R Z7848 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2552 113),Z3572⟩,⟨⟨(R Z616 u80 80),Z6274,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1830,Z2784,Z3878⟩,⟨⟨Z1144,Z6488,Z1144,Z1144⟩,(R u106 Z2170 106),(R u60 Z3003 60),(R (R (R (R Z5207 u15 15) u20 20) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5236 u15 15) u79 79),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1195,Z6548,Z1195,Z1195⟩,Z2199,(R u60 Z3060 60)⟩,⟨⟨(R u72 Z276 72),Z5445,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1394,(R Z7493 u104 104),Z1394,Z1394⟩,Z2382,Z3351⟩,⟨⟨Z541,Z6086,Z541,Z541⟩,(R u93 Z1533 93),(R u113 Z2614 113),Z3672⟩,⟨⟨Z883,Z6382,Z883,Z883⟩,Z1871,(R u103 Z2830 103),(R (R Z4933 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5263 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u72 Z1235 72),(R Z6620 u104 104),(R u72 Z1235 72),(R u72 Z1235 72)⟩,Z2249,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u72 Z329 72),Z5958,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u60 Z1423 60),Z7671,(R u60 Z1423 60),(R u60 Z1423 60)⟩,Z2473,Z3424⟩,⟨⟨Z569,Z6152,Z569,Z569⟩,Z1606,(R u49 Z2682 49),Z3793⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6426,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,(R Z1971 u104 104),(R Z2862 u64 64),(R (R Z5060 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5314 u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1322,Z6664,Z1322,Z1322⟩,(R u109 Z2313 109),(R Z3235 u64 64)⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),Z6004,(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨(R u93 Z1484 93),(R Z7804 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2523 49),Z3528⟩,⟨⟨Z594,Z6216,Z594,Z594⟩,(R u106 Z1753 106),Z2769,Z3854⟩,⟨⟨Z1114,(R Z6464 u104 104),Z1114,Z1114⟩,(R (R Z2053 u8 8) u39 39),(R u113 Z2933 113),Z5163⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z5351 u20 20) u84 84),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1357,Z6704,Z1357,Z1357⟩,(R u45 Z2331 45),Z3310⟩,⟨⟨Z496,Z6050,Z496,Z496⟩,(R u29 Z1501 29),(R u113 Z2556 113),Z3586⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6350,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1834,Z2791,Z3882⟩,⟨⟨Z1149,(R Z6501 u104 104),Z1149,Z1149⟩,(R u106 Z2174 106),(R u60 Z3009 60),(R (R Z5211 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5243 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1199,Z6556,Z1199,Z1199⟩,Z2222,(R u60 Z3067 60)⟩,⟨⟨(R u72 Z286 72),Z5480,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1404,(R Z7539 u104 104),Z1404,Z1404⟩,(R u109 Z2409 109),Z3357⟩,⟨⟨Z548,Z6096,Z548,Z548⟩,Z1553,Z2628,Z3690⟩,⟨⟨Z929,Z6390,Z929,Z929⟩,(R u109 (R u103 Z1911 103) 109),Z2840,(R (R Z4941 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5273 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u72 Z1243 72),Z6632,(R u72 Z1243 72),(R u72 Z1243 72)⟩,(R u60 Z2261 60),(R Z3181 u64 64)⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z5974,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R Z1434 u20 20),Z7680,(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R (R Z2487 u80 80) u104 104),Z3488⟩,⟨⟨Z573,Z6180,Z573,Z573⟩,(R Z1653 u80 80),Z2731,Z3800⟩,⟨⟨(R u29 Z1044 29),Z6434,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z1976 u104 104),Z2868,(R (R Z5067 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z5322 u20 20) u84 84),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1330,Z6676,Z1330,Z1330⟩,(R u109 Z2317 109),Z3260⟩,⟨⟨(R u65 Z447 65),Z6012,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),(R (R Z7811 u64 64) u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2528 49),Z3540⟩,⟨⟨Z601,Z6240,Z601,Z601⟩,(R u103 (R u99 Z1797 99) 103),Z2775,Z3863⟩,⟨⟨Z1132,Z6472,Z1132,Z1132⟩,(R u109 (R u106 Z2110 106) 109),(R u106 Z2978 106),(R (R (R (R Z5196 u15 15) u20 20) u79 79) u84 84)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5363 u20 20) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1368,Z6876,Z1368,Z1368⟩,(R u45 Z2338 45),Z3314⟩,⟨⟨(R u106 Z500 106),Z6058,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u29 Z1505 29),(R u49 Z2576 49),Z3596⟩,⟨⟨(R u16 Z682 16),Z6358,(R u16 Z682 16),(R u16 Z682 16)⟩,Z1838,(R Z2810 u39 39),(R (R Z4904 u15 15) u79 79)⟩,⟨⟨Z1157,Z6512,Z1157,Z1157⟩,(R u106 Z2178 106),Z3042,(R (R Z5218 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5224 u15 15) u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1167,Z6524,Z1167,Z1167⟩,(R u106 Z2183 106),(R Z3048 u124 124)⟩,⟨⟨Z244,(R (R Z5378 u20 20) u84 84),Z244,Z244⟩,⟨Z1380,Z7165,Z1380,Z1380⟩,(R u109 Z2359 109),Z3320⟩,⟨⟨(R u106 Z505 106),(R Z6072 u104 104),(R u106 Z505 106),(R u106 Z505 106)⟩,(R u29 Z1510 29),(R u49 Z2590 49),Z3620⟩,⟨⟨(R Z721 u80 80),(R Z6370 u104 104),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u99 Z1853 99),Z2818,(R (R Z4924 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5252 u15 15) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1216,(R Z6604 u104 104),Z1216,Z1216⟩,(R u99 Z2232 99),(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z293,Z5723,Z293,Z293⟩,⟨Z1410,(R Z7544 u104 104),Z1410,Z1410⟩,(R u109 (R u103 Z2422 103) 109),Z3375⟩,⟨⟨Z562,Z6130,Z562,Z562⟩,(R u29 Z1568 29),(R Z2675 u124 124),Z3760⟩,⟨⟨(R Z934 u81 81),Z6408,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1940,Z2847,Z4979⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5299 u15 15) u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),Z6644,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2277,Z3206⟩,⟨⟨(R u72 Z385 72),Z5984,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R Z1461 u84 84) u124 124),Z7725,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u113 Z2507 113),Z3498⟩,⟨⟨Z579,Z6194,Z579,Z579⟩,Z1712,Z2749,Z3820⟩,⟨⟨(R u93 Z1082 93),Z6444,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u103 (R u99 Z2022 99) 103),Z2881,(R (R Z5073 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z5331 u20 20) u84 84),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1348,Z6683,Z1348,Z1348⟩,(R u109 Z2322 109),Z3294⟩,⟨⟨(R Z481 u42 42),(R Z6028 u64 64),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u93 Z1493 93),Z7835,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2549 113),Z3563⟩,⟨⟨(R Z612 u80 80),Z6268,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u99 (R Z1815 u97 97) 99),Z2781,Z3875⟩,⟨⟨Z1140,Z6482,Z1140,Z1140⟩,(R u106 Z2164 106),(R Z2994 u124 124),(R (R (R (R Z5203 u15 15) u20 20) u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5233 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1180,Z6542,Z1180,Z1180⟩,(R u106 Z2187 106),(R u60 Z3054 60)⟩,⟨⟨(R Z270 u8 8),(R (R Z5389 u20 20) u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1388,(R Z7352 u64 64),Z1388,Z1388⟩,(R u109 Z2363 109),Z3335⟩,⟨⟨(R Z533 u15 15),Z6080,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u93 Z1530 93),(R u113 Z2605 113),Z3637⟩,⟨⟨(R u16 Z793 16),Z6376,(R u16 Z793 16),(R u16 Z793 16)⟩,Z1860,(R u103 Z2823 103),(R (R Z4928 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5258 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1229,(R Z6612 u104 104),Z1229,Z1229⟩,Z2242,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),Z5935,(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨Z1416,(R Z7661 u104 104),Z1416,Z1416⟩,(R u16 Z2453 16),Z3413⟩,⟨⟨(R u16 Z566 16),Z6146,(R u16 Z566 16),(R u16 Z566 16)⟩,(R u93 Z1590 93),(R (R Z2679 u84 84) u124 124),Z3767⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R Z6420 u104 104),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,Z1957,Z2856,(R (R (R (R Z5057 u15 15) u20 20) u79 79) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5309 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,Z6656,Z1307,Z1307⟩,(R Z2293 u124 124),Z3211⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z5998 u104 104),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z7801 u104 104),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u113 Z2515 113),Z3505⟩,⟨⟨(R u16 Z584 16),Z6210,(R u16 Z584 16),(R u16 Z584 16)⟩,(R (R Z1736 u33 33) u42 42),Z2762,Z3827⟩,⟨⟨Z1107,Z6454,Z1107,Z1107⟩,Z2044,Z2893,Z5111⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z5342 u20 20) u84 84),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1354,Z6692,Z1354,Z1354⟩,(R u109 Z2326 109),Z3304⟩,⟨⟨(R u106 Z489 106),Z6038,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u93 Z1497 93),(R u113 Z2553 113),Z3574⟩,⟨⟨(R Z617 u80 80),Z6276,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1831,Z2785,Z3879⟩,⟨⟨Z1145,(R Z6490 u64 64),Z1145,Z1145⟩,(R u106 Z2171 106),(R u60 Z3005 60),(R (R Z5208 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5238 u15 15) u79 79),Z35,Z35⟩,⟨Z1196,Z6550,Z1196,Z1196⟩,(R u99 Z2217 99),(R u60 Z3061 60)⟩,⟨⟨(R u72 Z277 72),Z5464,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1395,(R Z7504 u104 104),Z1395,Z1395⟩,(R u45 Z2383 45),Z3352⟩,⟨⟨Z542,Z6088,Z542,Z542⟩,(R u93 Z1534 93),(R u113 (R u99 Z2615 99) 113),Z3677⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z6384,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,(R u45 Z1880 45),(R u103 Z2832 103),(R (R Z4935 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5264 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u72 Z1237 72),(R Z6624 u104 104),(R u72 Z1237 72),(R u72 Z1237 72)⟩,(R u60 Z2250 60),Z3158⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z5960,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u60 Z1426 60),Z7673,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R (R Z2483 u80 80) u104 104),Z3427⟩,⟨⟨(R u16 Z570 16),Z6154,(R u16 Z570 16),(R u16 Z570 16)⟩,(R u16 Z1623 16),(R u113 Z2708 113),Z3794⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6428,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R Z1972 u104 104),(R Z2864 u64 64),(R (R Z5061 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5315 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1323,Z6668,Z1323,Z1323⟩,(R u109 Z2314 109),Z3242⟩,⟨⟨Z406,Z6006,Z406,Z406⟩,⟨(R u93 Z1485 93),(R Z7806 u104 104),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2524 49),Z3531⟩,⟨⟨Z595,Z6218,Z595,Z595⟩,(R u106 Z1756 106),Z2772,Z3859⟩,⟨⟨Z1119,Z6466,Z1119,Z1119⟩,(R (R Z2054 u8 8) u39 39),Z2942,(R (R (R (R Z5193 u15 15) u20 20) u79 79) u84 84)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z5352 u20 20) u84 84),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1358,(R Z6708 u64 64),Z1358,Z1358⟩,(R u45 Z2332 45),(R Z3311 u124 124)⟩,⟨⟨Z497,Z6052,Z497,Z497⟩,(R u29 Z1502 29),(R u113 Z2557 113),Z3589⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6352,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z1835,Z2796,Z3883⟩,⟨⟨Z1152,(R Z6504 u104 104),Z1152,Z1152⟩,(R u106 Z2175 106),Z3018,(R (R Z5213 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5245 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1201,Z6560,Z1201,Z1201⟩,(R u99 Z2223 99),(R u60 Z3068 60)⟩,⟨⟨(R u72 Z287 72),Z5521,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1406,(R Z7540 u104 104),Z1406,Z1406⟩,(R u109 (R u103 Z2410 103) 109),Z3359⟩,⟨⟨Z558,Z6114,Z558,Z558⟩,(R u29 Z1555 29),(R u60 Z2636 60),Z3691⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z6392,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,(R u109 (R u103 Z1912 103) 109),Z2841,(R (R Z4942 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z5279 u15 15) u79 79),Z88,Z88⟩,⟨(R u72 Z1247 72),Z6634,(R u72 Z1247 72),(R u72 Z1247 72)⟩,(R u106 Z2269 106),(R Z3182 u64 64)⟩,⟨⟨(R u103 Z342 103),Z5976,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1440,(R Z7705 u104 104),Z1440,Z1440⟩,(R u49 Z2490 49),Z3489⟩,⟨⟨Z574,Z6182,Z574,Z574⟩,(R Z1655 u80 80),Z2734,Z3811⟩,⟨⟨(R u29 Z1057 29),Z6436,(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u103 (R u99 Z2015 99) 103),Z2871,(R (R Z5068 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z5323 u20 20) u84 84),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1335,Z6678,Z1335,Z1335⟩,(R u109 Z2318 109),Z3261⟩,⟨⟨Z455,Z6014,Z455,Z455⟩,⟨(R u93 Z1489 93),Z7825,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2529 49),Z3545⟩,⟨⟨Z605,Z6242,Z605,Z605⟩,(R u103 (R u99 Z1798 99) 103),Z2776,Z3866⟩,⟨⟨Z1133,Z6474,Z1133,Z1133⟩,(R u109 (R u106 Z2115 106) 109),Z2979,(R (R (R (R Z5197 u15 15) u20 20) u79 79) u84 84)⟩⟩,⟨⟨⟨Z218,(R (R Z5364 u20 20) u84 84),Z218,Z218⟩,⟨Z1369,(R Z6951 u104 104),Z1369,Z1369⟩,(R u45 Z2339 45),(R Z3315 u124 124)⟩,⟨⟨(R u106 Z501 106),Z6060,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u29 Z1506 29),(R u49 Z2577 49),Z3613⟩,⟨⟨Z696,Z6360,Z696,Z696⟩,(R u99 Z1846 99),(R Z2812 u39 39),Z4911⟩,⟨⟨Z1158,Z6514,Z1158,Z1158⟩,(R u106 Z2179 106),Z3043,(R (R Z5220 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21817 ok21817)
