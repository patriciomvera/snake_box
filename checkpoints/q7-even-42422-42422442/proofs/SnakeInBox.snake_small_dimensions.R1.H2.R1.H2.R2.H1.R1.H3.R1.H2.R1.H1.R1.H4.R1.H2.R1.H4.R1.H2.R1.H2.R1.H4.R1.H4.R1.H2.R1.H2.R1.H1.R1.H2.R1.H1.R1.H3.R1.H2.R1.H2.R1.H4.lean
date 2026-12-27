import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s37730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 828744798566744086) (lf 57349)) (node (lf 1302683) (lf 6346436645261274316816) (lf 1302683) (lf 1302683)) (node (lf 4362543159) (lf 16913268948) (lf 4362543159) (lf 4362543159)) (node (lf 1827027) (lf 1071984265065775208) (lf 1827027) (lf 1827027))) (node (node (lf 40133852209159) (lf 3318163) (lf 17181638744) (lf 40133852209159)) (node (lf 8486322021408760414342) (lf 1008900884731887640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16980091061) (lf 1130485979371716622) (lf 16980091061) (lf 16980091061)) (node (lf 7986798663) (lf 6789140484234552836104) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603750411) (lf 138548666195992) (lf 1107986671322202160) (lf 25840603750411)) (node (lf 59926672416781) (lf 1008901985317273640) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035937878814244998) (lf 1130538756467507222) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2105583) (lf 101164465455116) (lf 2105583) (lf 2105583))) (node (node (lf 30238650343447) (lf 123158390014004) (lf 1153055660595642472) (lf 30238650343447)) (node (lf 29140480991253) (lf 954868685796278318) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929188018558074372242) (lf 138001863180336) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141304224719037) (lf 135249460641806) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597579) (lf 3408175) (lf 101166076067876) (lf 1597579)) (node (lf 319523) (lf 954857688666570768) (lf 319523) (lf 319523)) (node (lf 101717107974313) (lf 828747552714588168) (lf 101717107974313) (lf 101717107974313)) (node (lf 843877) (lf 140754334679156) (lf 843877) (lf 843877))) (node (node (lf 110511187370119) (lf 3211631) (lf 7969741127546529169444) (lf 110511187370119)) (node (lf 31338833158153) (lf 1008923974476415000) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819292335) (lf 1062934733740933134) (lf 12819292335) (lf 12819292335)) (node (lf 7047258153) (lf 882780298319101960) (lf 7047258153) (lf 7047258153))) (node (node (lf 783713206245908618) (lf 878297596123529256) (lf 1108016358136594480) (lf 783713206245908618)) (node (lf 1062952877763625100) (lf 1008911880922071080) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119310502125765) (lf 16846225512) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007157) (lf 8707601870102859120652) (lf 2007157) (lf 2007157))) (node (node (lf 100615985504407) (lf 123158390112320) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702591025317) (lf 1008911881727377460) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 1130511270958104632) (lf 65426915254343) (lf 65426915254343)) (node (lf 3162371) (lf 7969876223440722624526) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3277113) (lf 13288128560) (lf 10000343173)) (node (lf 125905692598437) (lf 918839886764048400) (lf 125905692598437) (lf 125905692598437)) (node (lf 499763) (lf 698136016963354636) (lf 499763) (lf 499763)) (node (lf 1990851) (lf 639585917098639368) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3473791) (lf 8560181053094384680996) (lf 1138699)) (node (lf 101716168319113) (lf 783713201815928862) (lf 101716168319113) (lf 101716168319113)) (node (lf 140750441922748) (lf 882790749048438804) (lf 140750441922748) (lf 140750441922748)) (node (lf 1639370194860933164) (lf 8560181037701221892104) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 9731940489) (lf 878297596391964716) (lf 8707755023276515573828) (lf 9731940489)) (node (lf 855780147877691534) (lf 6641611587432091074604) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564270217) (lf 1130511269615927332) (lf 14564270217) (lf 14564270217)) (node (lf 974963) (lf 9076626823570268815372) (lf 974963) (lf 974963))) (node (node (lf 7896026205551489900678) (lf 15033720910) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 30239992635415) (lf 123157516763190) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 1044942876092203076) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326217) (lf 118757188632596) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 17181376568) (lf 4764852231)) (node (lf 88858040197222780681601030) (lf 1008923973939544080) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 2056371) (lf 972862741059141644) (lf 2056371) (lf 2056371)) (node (lf 15638241445) (lf 8559964864919107715080) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743109) (lf 138549405024272) (lf 7969822193439333613606) (lf 95117487743109)) (node (lf 11745468587) (lf 138553498779678) (lf 11745468587) (lf 11745468587)) (node (lf 125908377247941) (lf 747682760361295894) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104127393965) (lf 639588116121894924) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10182836929063844724740) (lf 819750800632234030) (lf 1153040265150922822) (lf 10182836929063844724740)) (node (lf 11215908654132681343016) (lf 112161729396780) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 61028197523471) (lf 891803996086911014) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986913337) (lf 1153051256375050252) (lf 7986913337) (lf 7986913337))) (node (node (lf 84122774184073) (lf 6346364587667236257808) (lf 84122774184073) (lf 84122774184073)) (node (lf 135801968418983) (lf 123158724722760) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973286937) (lf 1130534361642156102) (lf 5973286937) (lf 5973286937)) (node (lf 3293463) (lf 91269531746326) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 7305739397988488773654) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 7084306408210998558736) (lf 1302559) (lf 1302559)) (node (lf 35737953542185) (lf 1130481580922486792) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728715) (lf 1108013062084804712) (lf 1728715) (lf 1728715))) (node (node (lf 40134926016521) (lf 3228003) (lf 17181769832) (lf 40134926016521)) (node (lf 31338833174565) (lf 7084360455804573614104) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362592303) (lf 747682759824424974) (lf 4362592303) (lf 4362592303)) (node (lf 16577798375) (lf 8707601867903835865096) (lf 16577798375) (lf 16577798375))) (node (node (lf 81604190059559036492267526) (lf 810737553727979550) (lf 1044942872669356080) (lf 81604190059559036492267526)) (node (lf 90673421184014633310388236) (lf 7379508369780556333096) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933166964805) (lf 16845684774) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105577) (lf 127552744914956) (lf 2105577) (lf 2105577))) (node (node (lf 47830836371475) (lf 100066497511478) (lf 47830836371475) (lf 47830836371475)) (node (lf 64325255864341) (lf 1008916279371300910) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 138003205521456) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153060609606975676) (lf 7969741115451901263886) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1089541) (lf 3211569) (lf 135250937036836) (lf 1089541)) (node (lf 1368227) (lf 7084333429808762830864) (lf 1368227) (lf 1368227)) (node (lf 101717107875993) (lf 891797947497889800) (lf 101717107875993) (lf 101717107875993)) (node (lf 106994141370981130044981282) (lf 6051162634893771505672) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001325701) (lf 3482023) (lf 1153012775078117412) (lf 92919001325701)) (node (lf 57728186064937) (lf 6715371534432717832222) (lf 57728186064937) (lf 57728186064937)) (node (lf 1581121) (lf 1130538755930636302) (lf 1581121) (lf 1581121)) (node (lf 15638241449) (lf 1107960283043069960) (lf 15638241449) (lf 15638241449))) (node (node (lf 9346855575561) (lf 864783498371137576) (lf 7969876246530466807864) (lf 9346855575561)) (node (lf 61026184060967) (lf 1008916278968647720) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638012103) (lf 16846274670) (lf 15638012103) (lf 15638012103)) (node (lf 139104664576213) (lf 7305658327697637818380) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782161559) (lf 112163609403464) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702322458773) (lf 123157382545460) (lf 134702322458773) (lf 134702322458773)) (node (lf 1540295949653041222) (lf 1044936279022436408) (lf 1540295949653041222) (lf 1540295949653041222)) (node (lf 3260675) (lf 8560262105793049591822) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3473723) (lf 15972810800) (lf 11074117765)) (node (lf 99517413499013) (lf 1135012668877832208) (lf 99517413499013) (lf 99517413499013)) (node (lf 1414164371881738282) (lf 16845471756) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 7315726437) (lf 7969633025762309292040) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 756694357259911184) (lf 8707836070477622345764) (lf 13624254603)) (node (lf 828755251310133384) (lf 1008906382692761630) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 581699) (lf 972862741596012564) (lf 581699) (lf 581699)) (node (lf 16980484331) (lf 8707836055084459556872) (lf 16980484331) (lf 16980484331))) (node (node (lf 3422740499) (lf 864785697394393132) (lf 8707836088069808390212) (lf 3422740499)) (node (lf 1071961176664227982) (lf 1008901985585709100) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15772262603) (lf 1130522264732368932) (lf 15772262603) (lf 15772262603)) (node (lf 7986896983) (lf 8560172032700990390284) (lf 7986896983) (lf 7986896983))) (node (node (lf 31337759301653) (lf 15034122403) (lf 31337759301653) (lf 31337759301653)) (node (lf 65425170161703) (lf 918844288031850560) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804653068487) (lf 1071964473856475204) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244301) (lf 135249863294996) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 129755526299716) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 1008893188150378520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9224227824150015983770) (lf 1062934733606715404) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547845) (lf 9127198728) (lf 16443547845) (lf 16443547845))) (node (node (lf 774698310208405636) (lf 756694357796782104) (lf 7969885243834116915238) (lf 774698310208405636)) (node (lf 15772016811) (lf 7084324435803647606824) (lf 15772016811) (lf 15772016811)) (node (lf 8412670170696942895236) (lf 882790749182656534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960495) (lf 8707502790911056789516) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108257235077) (lf 116561320198190) (lf 9076897071433748742214) (lf 117108257235077)) (node (lf 3691421747) (lf 138552156717100) (lf 3691421747) (lf 3691421747)) (node (lf 1843405) (lf 1044926383417786406) (lf 1843405) (lf 1843405)) (node (lf 7852597337) (lf 675618012652552206) (lf 7852597337) (lf 7852597337))) (node (node (lf 119307280507017) (lf 7379382255796850196496) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651925158) (lf 1008923977697640520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764505) (lf 1130538759688732742) (lf 119311441764505) (lf 119311441764505)) (node (lf 3490073) (lf 108861718052886) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3260711) (lf 9002902903167637831702) (lf 1335429)) (node (lf 1288063580368977934) (lf 7895963147455695224848) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 3825639465) (lf 10402988040) (lf 3825639465) (lf 3825639465)) (node (lf 1663131) (lf 1130534364192292972) (lf 1663131) (lf 1663131))) (node (node (lf 79791760605864921497911300) (lf 3309929) (lf 135255903092846) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 918839887300919320) (lf 26940786663433) (lf 26940786663433)) (node (lf 4228309023) (lf 882790748645785614) (lf 4228309023) (lf 4228309023)) (node (lf 16040911047) (lf 6789149491433807593480) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365063) (lf 112160789782558) (lf 1062958370958917680) (lf 87420906365063)) (node (lf 130303739125925) (lf 7084369471799921393704) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933166964745) (lf 16845832248) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852679219) (lf 135249326424076) (lf 7852679219) (lf 7852679219))) (node (node (lf 84022336846697872777953286) (lf 123157516673078) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93091568025198314593337364) (lf 963865983540903982) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771093) (lf 138004547862576) (lf 134704738771093) (lf 134704738771093)) (node (lf 25636552766) (lf 891790796242944014) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 4630585349) (lf 3375413) (lf 108862791794726) (lf 4630585349)) (node (lf 29140078370853) (lf 7895990169053459496976) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288604825) (lf 1130531058946473992) (lf 106115288604825) (lf 106115288604825)) (node (lf 1876163) (lf 7305541231908302716936) (lf 1876163) (lf 1876163))) (node (node (lf 110512261177481) (lf 3449251) (lf 1044925280483147812) (lf 110512261177481)) (node (lf 89464347826477860678582308) (lf 1008898686111252510) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1441187619047702576) (lf 16845537300) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315742763) (lf 9076626821371245559816) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035244958226898321416) (lf 112161461657640) (lf 8560181064089500958776) (lf 10035244958226898321416)) (node (lf 34637770711055) (lf 138552156684328) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147913) (lf 2097307) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104664461493) (lf 828739301008605196) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488007) (lf 138551887462467) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002839869819446395028) (lf 918839889314185270) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 1130534360702631992) (lf 119311441748167) (lf 119311441748167)) (node (lf 3449251) (lf 6789077440436839301140) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 107764488110136) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 116561923932176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548443) (lf 85221546786828) (lf 1548443) (lf 1548443)) (node (lf 7315693637) (lf 6051198663690790535176) (lf 7315693637) (lf 7315693637))) (node (node (lf 7453250302387237781643) (lf 810737552788455440) (lf 9076843009546522525732) (lf 7453250302387237781643)) (node (lf 1044936279962468488) (lf 1008916278297559070) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1728707) (lf 1071941933398343700) (lf 1728707) (lf 1728707)) (node (lf 16980484325) (lf 8707908112678497615880) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161207443) (lf 112161730093100) (lf 8707908145663846449220) (lf 14161207443)) (node (lf 26941189365777) (lf 918834391084875820) (lf 26941189365777) (lf 26941189365777)) (node (lf 13758980293) (lf 1071946881670430756) (lf 13758980293) (lf 13758980293)) (node (lf 135805928259798) (lf 8560181039900245147660) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48932092846103) (lf 123159664312387) (lf 48932092846103) (lf 48932092846103)) (node (lf 93696104703966975552176150) (lf 123158187851840) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571222) (lf 140754334285892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3375377) (lf 1062930883168043028) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 127556637229126) (lf 10134610055)) (node (lf 100616656707719) (lf 7084306412609045069848) (lf 100616656707719) (lf 100616656707719)) (node (lf 532541) (lf 1098963530625744908) (lf 532541) (lf 532541)) (node (lf 1892455) (lf 118756383326216) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 819744752580083736) (lf 8781623047872106397734) (lf 918828891447050372)) (node (lf 26941055131685) (lf 1008900885805629480) (lf 26941055131685) (lf 26941055131685)) (node (lf 43435608825863) (lf 972862741730230294) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040943791) (lf 666609713886167052) (lf 16040943791) (lf 16040943791))) (node (node (lf 954846693886673028) (lf 138550143377454) (lf 1153049062452035672) (lf 954846693886673028)) (node (lf 12282405043) (lf 138553498894380) (lf 12282405043) (lf 12282405043)) (node (lf 1646737) (lf 1071947981182058534) (lf 1646737) (lf 1646737)) (node (lf 1693418338862825560) (lf 101164599672846) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 119309428007061) (lf 6198817656675055681552) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653868811560468630) (lf 15034122444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622493337) (lf 1130533263338471512) (lf 123709622493337) (lf 123709622493337)) (node (lf 3473693) (lf 135249997512726) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335431) (lf 3375405) (lf 9076843001849941131286) (lf 1335431)) (node (lf 999903581552459926) (lf 6641602564839673528336) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362543129) (lf 747682759421771784) (lf 4362543129) (lf 4362543129)) (node (lf 14967038111) (lf 1130537662861443182) (lf 14967038111) (lf 14967038111))) (node (node (lf 84122371432583) (lf 3244397) (lf 17181884534) (lf 84122371432583)) (node (lf 57727112241161) (lf 138552156553240) (lf 57727112241161) (lf 57727112241161)) (node (lf 516127) (lf 972862741193359374) (lf 516127) (lf 516127)) (node (lf 15503777959) (lf 8707610875103090622472) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911367) (lf 138549405138974) (lf 1071975465952673840) (lf 96217938911367)) (node (lf 1062952877763674276) (lf 1008906383363850280) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729259970569) (lf 16845946950) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577880275) (lf 6789140486433576091660) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301523) (lf 112163071483968) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702322573477) (lf 1008923975952810030) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098997070630109332) (lf 135250333057072) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17249050817) (lf 1107963581577953294) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 135251071254566) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 1008905282241593360) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 833265998702641304) (lf 1130534357481406472) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1892547) (lf 1152998479547695112) (lf 1892547) (lf 1892547))) (node (node (lf 7379454313395251101828) (lf 3359103) (lf 8707691955289546227748) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 1008900885134540830) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197728441) (lf 1130494775867523092) (lf 141300197728441) (lf 141300197728441)) (node (lf 15772246187) (lf 8560172030501967134728) (lf 15772246187) (lf 15772246187))) (node (node (lf 1225005488064790536) (lf 123158389915688) (lf 9076897063737167347768) (lf 1225005488064790536)) (node (lf 91277957943850287122169870) (lf 138552693555240) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107668906181) (lf 137999715532836) (lf 128107668906181) (lf 128107668906181)) (node (lf 1135041812513849524) (lf 1107962482066325516) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 6715326495144419672198) (lf 15034056771) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772796967) (lf 1008916279908171830) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653084887) (lf 891820488761327684) (lf 135804653084887) (lf 135804653084887)) (node (lf 3178761) (lf 9932505108) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 129754720993336) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 123154966626320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564827) (lf 882790748511567884) (lf 1564827) (lf 1564827)) (node (lf 6778560549) (lf 8707529810309797806088) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887652990688889487364) (lf 112163273441296) (lf 972868784883105830) (lf 9887652990688889487364)) (node (lf 3020251147) (lf 138549068939294) (lf 3020251147) (lf 3020251147)) (node (lf 11953940559313576148996) (lf 140754333892628) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906480301) (lf 1153051256106614792) (lf 15906480301) (lf 15906480301))) (node (node (lf 1677893651) (lf 123156846370860) (lf 8560262136579375169606) (lf 1677893651)) (node (lf 35737416605737) (lf 1008911881190506540) (lf 35737416605737) (lf 35737416605737)) (node (lf 13758931085) (lf 137999849750566) (lf 13758931085) (lf 13758931085)) (node (lf 135805122822326) (lf 8707836057283482812428) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 48932092846089) (lf 16913268803) (lf 48932092846089) (lf 48932092846089)) (node (lf 105015777091751) (lf 138553499058240) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 1130531063107223622) (lf 1777753) (lf 1777753)) (node (lf 3277077) (lf 8560117993903508357140) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 127557845188696) (lf 13355901063)) (node (lf 127005875364007) (lf 1008898685708599320) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559221) (lf 140747891376140) (lf 12953559221) (lf 12953559221)) (node (lf 7047274535) (lf 135249057988616) (lf 7047274535) (lf 7047274535))) (node (node (lf 25839664226311) (lf 123156242300952) (lf 1153049059096592422) (lf 25839664226311)) (node (lf 59926403964965) (lf 7379481348182792060968) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217821735768159698950) (lf 1071941933532561430) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17248936173) (lf 1153003977374351372) (lf 17248936173) (lf 17248936173))) (node (node (lf 954862087250813060) (lf 864790095440904244) (lf 9076897081329353392216) (lf 954862087250813060)) (node (lf 16308953267) (lf 7896026214343152943150) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 140754334040102) (lf 16309199059) (lf 16309199059)) (node (lf 2072827) (lf 127552879132686) (lf 2072827) (lf 2072827))) (node (node (lf 972878684850667668) (lf 7379409277394614468624) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 31339772813337) (lf 15034122318) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627905638552) (lf 1130538760896692312) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3440927) (lf 747680004737122326) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 972859988790083606) (lf 90117)) (node (lf 1269907) (lf 6420223621556246741008) (lf 1269907) (lf 1269907)) (node (lf 31339772715033) (lf 138553499238486) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827019) (lf 1130534363923857512) (lf 1827019) (lf 1827019))) (node (node (lf 40133852209157) (lf 3514795) (lf 130857453863016) (lf 40133852209157)) (node (lf 8486322024707295297670) (lf 783709903281045528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16980091053) (lf 10403037198) (lf 16980091053) (lf 16980091053)) (node (lf 7986798631) (lf 7305649318299359805448) (lf 7986798631) (lf 7986798631))) (node (node (lf 43432789794827) (lf 756694358199435294) (lf 140749836845104) (lf 43432789794827)) (node (lf 59926403915789) (lf 1135002774883647528) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 11007123492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17248919785) (lf 107761535320076) (lf 17248919785) (lf 17248919785))) (node (node (lf 47830836387863) (lf 138550546030644) (lf 1153056760107286632) (lf 47830836387863)) (node (lf 64324987412517) (lf 1008911881324724270) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 108862053597232) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664527037) (lf 17181032462) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335443) (lf 3457327) (lf 108862657576996) (lf 1335443)) (node (lf 352291) (lf 1008900884195016720) (lf 352291) (lf 352291)) (node (lf 101717107974297) (lf 1130504670667014152) (lf 101717107974297) (lf 101717107974297)) (node (lf 876645) (lf 140754334695542) (lf 876645) (lf 876645))) (node (node (lf 110512261111943) (lf 3244399) (lf 8560036937906308562980) (lf 110512261111943)) (node (lf 57728185999397) (lf 138553498730520) (lf 57728185999397) (lf 57728185999397)) (node (lf 12819292319) (lf 1071941932995690510) (lf 12819292319) (lf 12819292319)) (node (lf 7047028777) (lf 891787497708060680) (lf 7047028777) (lf 7047028777))) (node (node (lf 783713206245908614) (lf 810740302842593320) (lf 1108019656671526960) (lf 783713206245908614)) (node (lf 1433647) (lf 1135012670488444968) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 15838961772) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852679221) (lf 9076536751577721241612) (lf 7852679221) (lf 7852679221))) (node (node (lf 118208171548823) (lf 138551351337024) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025301) (lf 1008916279773954100) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 891813891691561016) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 8560172033800502018062) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 14496235568) (lf 11074084997)) (node (lf 99517145063557) (lf 864770298527350800) (lf 99517145063557) (lf 99517145063557)) (node (lf 499755) (lf 698139315498287116) (lf 499755) (lf 499755)) (node (lf 1990819) (lf 6789041405042750504968) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 3506559) (lf 8707755005684329529380) (lf 1006739467)) (node (lf 128105521160357) (lf 1008901984646184990) (lf 128105521160357) (lf 128105521160357)) (node (lf 140750441922744) (lf 1130511268542185492) (lf 140750441922744) (lf 140750441922744)) (node (lf 1639370194860933164) (lf 9076689871766028861448) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 79724123619464) (lf 810742501865848876) (lf 9076689904751377694788) (lf 79724123619464)) (node (lf 1071961176664260774) (lf 7084333445201925619756) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15638012041) (lf 891802896575283236) (lf 15638012041) (lf 15638012041)) (node (lf 974935) (lf 1153022669072302092) (lf 974935) (lf 974935))) (node (node (lf 7896026205551422750854) (lf 15033024579) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424633258023) (lf 123159530881078) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 1130531062973005892) (lf 135804116164807) (lf 135804116164807)) (node (lf 3457291) (lf 127553281785876) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 108864805060676) (lf 2617434119)) (node (lf 88859811120685952419553314) (lf 138553498664976) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1400987) (lf 1130522263121756172) (lf 1400987) (lf 1400987)) (node (lf 16443613413) (lf 8707538817509052563464) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787525) (lf 138548129325072) (lf 8560118003799113007142) (lf 112709673787525)) (node (lf 11611234443) (lf 6420241649148895789096) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172896167502018) (lf 85222217875478) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9298226494919463764140) (lf 7231763265011608305676) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516071190675) (lf 864786796906020910) (lf 8707908146763358076998) (lf 99516071190675)) (node (lf 11215841098488869093392) (lf 116561924161580) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 183623744012302) (lf 1130512369261789222) (lf 183623744012302) (lf 183623744012302)) (node (lf 7986815065) (lf 1153056753933271052) (lf 7986815065) (lf 7986815065))) (node (node (lf 101715094462613) (lf 6420151563962208682000) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505322663) (lf 963886881912307784) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549287205854838808) (lf 1098987171132375110) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3375385) (lf 10066722838) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 7969822184643240591382) (lf 1106053)) (node (lf 1288063580368977934) (lf 7379454313390888255504) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 35737953542169) (lf 698139315229851656) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056403) (lf 1130538761970434152) (lf 2056403) (lf 2056403))) (node (node (lf 40134926082057) (lf 3342691) (lf 134156257230956) (lf 40134926082057)) (node (lf 22542605918217) (lf 1008905282778464280) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362592287) (lf 85221681004558) (lf 4362592287) (lf 4362592287)) (node (lf 15638257863) (lf 9076536749378697986056) (lf 15638257863) (lf 15638257863))) (node (node (lf 81605370723237347941498886) (lf 819744752982736926) (lf 140750642249776) (lf 81605370723237347941498886)) (node (lf 90673421238059478307651596) (lf 954862088323760168) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 1269808) (lf 57729259987013) (lf 57729259987013)) (node (lf 140753462198504) (lf 129751768203276) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 47832446984211) (lf 963870386754863158) (lf 47832446984211) (lf 47832446984211)) (node (lf 64324987297813) (lf 112161863614510) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 127553751547952) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153060609606910140) (lf 8560036925811680657422) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 872488965) (lf 3244337) (lf 17181212708) (lf 872488965)) (node (lf 1400995) (lf 7379481334988652527632) (lf 1400995) (lf 1400995)) (node (lf 106115288703145) (lf 1130512367248523272) (lf 106115288703145) (lf 106115288703145)) (node (lf 1892581) (lf 6124949611188743929864) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370117) (lf 3178869) (lf 828752495148138532) (lf 110511187370117)) (node (lf 57727649128457) (lf 7084306415907579953182) (lf 57727649128457) (lf 57727649128457)) (node (lf 11806208975238779568176) (lf 140747891392526) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638012073) (lf 140746615554056) (lf 15638012073) (lf 15638012073))) (node (node (lf 26939175854093) (lf 878307491728326696) (lf 9076680890955053170744) (lf 26939175854093)) (node (lf 61026184060943) (lf 1135017068535021608) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512009) (lf 16846323828) (lf 13490512009) (lf 13490512009)) (node (lf 139104664576181) (lf 8560036924712169029644) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985488019) (lf 963880284506996808) (lf 100615985488019) (lf 100615985488019)) (node (lf 6936804533563976614036) (lf 123159530864692) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1540295949653041174) (lf 1130531062167699512) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 3293443) (lf 8707836058382994440206) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 16375513136) (lf 13221601413)) (node (lf 125906229502117) (lf 918844284810625040) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564861) (lf 738675560435449868) (lf 1564861) (lf 1564861)) (node (lf 7852597349) (lf 8559928836122088685576) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 878294295977984016) (lf 9076770951952484466724) (lf 11476787339)) (node (lf 1044936279962468516) (lf 918839887703572510) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1614019) (lf 1130522263658627092) (lf 1614019) (lf 1614019)) (node (lf 15906726061) (lf 8781623031379431981064) (lf 15906726061) (lf 15906726061))) (node (node (lf 10134659219) (lf 864785690951942188) (lf 8781623064364780814404) (lf 10134659219)) (node (lf 8781505959233624260750) (lf 7084360466799689891884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 1044925283906158628) (lf 13758980235) (lf 13758980235)) (node (lf 7986667575) (lf 8707745985290935238668) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945346069) (lf 15034122307) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424633159703) (lf 1008916280579260480) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 1130534361507938372) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 17181081620) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 135253084520516) (lf 10134560903)) (node (lf 100617059377319) (lf 6346436649659320827928) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548349) (lf 1130533258238197772) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 101164197019656) (lf 16443547813) (lf 16443547813))) (node (node (lf 918813498284261508) (lf 774708756306296856) (lf 8560181054193896308774) (lf 918813498284261508)) (node (lf 15771984011) (lf 918828893258219560) (lf 15771984011) (lf 15771984011)) (node (lf 8412670172895966150788) (lf 1130511268676403222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927727) (lf 9076437672385918910476) (lf 7449927727) (lf 7449927727))) (node (node (lf 117110136316053) (lf 123156980588590) (lf 8707908156658962727000) (lf 117110136316053)) (node (lf 3557187603) (lf 123156845674540) (lf 3557187603) (lf 3557187603)) (node (lf 15101173905) (lf 1130531060959739942) (lf 15101173905) (lf 15101173905)) (node (lf 7852597305) (lf 90169483231246) (lf 7852597305) (lf 7852597305))) (node (node (lf 119309428007063) (lf 918817896531165200) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653869361651925142) (lf 138553499123784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509721) (lf 140754334302278) (lf 123709622509721) (lf 123709622509721)) (node (lf 3375389) (lf 118757322850326) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 8560262110191096102934) (lf 1597573)) (node (lf 122606218043535) (lf 1008898685171728400) (lf 122606218043535) (lf 122606218043535)) (node (lf 3825639449) (lf 16845438984) (lf 3825639449) (lf 3825639449)) (node (lf 1126021966727823514) (lf 1099008061853302892) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 79791760605869319544422404) (lf 3342697) (lf 17181818990) (lf 79791760605869319544422404)) (node (lf 57727649128487) (lf 1008911879848329240) (lf 57727649128487) (lf 57727649128487)) (node (lf 516151) (lf 1130511268139532302) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 7305658325498614562824) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387271) (lf 123156242350110) (lf 140750776483888) (lf 96216999387271)) (node (lf 130304812884133) (lf 7379517376979811090472) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259986953) (lf 13154607172) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577896691) (lf 17181016076) (lf 16577896691) (lf 16577896691))) (node (node (lf 84023517438318590189256710) (lf 123158390030390) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593222676) (lf 123156979892270) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470204565) (lf 130852286480432) (lf 134704470204565) (lf 134704470204565)) (node (lf 25636487230) (lf 972855590743572494) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 127554489745446) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 1008901983706660880) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7084382990303170461848) (lf 1062934733338279944) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1876131) (lf 7969624018563054534664) (lf 1876131) (lf 1876131))) (node (node (lf 110512261243017) (lf 3187075) (lf 1107975676205858852) (lf 110512261243017)) (node (lf 89464347826477860678565896) (lf 1134999475677626398) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1441187619047669808) (lf 738675560972320788) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16040960235) (lf 1153022668803866632) (lf 16040960235) (lf 16040960235))) (node (node (lf 1224988445433233416) (lf 116561320149032) (lf 9076689898154307928120) (lf 1224988445433233416)) (node (lf 61026049777679) (lf 963862685006020648) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564270277) (lf 2097403) (lf 14564270277) (lf 14564270277)) (node (lf 139104664330421) (lf 891789696731316236) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532423) (lf 14228750403) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857884217955877012) (lf 7896071254737473241142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415315) (lf 1130537659237564472) (lf 135804250415315) (lf 135804250415315)) (node (lf 3482023) (lf 7969669061156398088212) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 108863999754296) (lf 7231862348606289805445)) (node (lf 8412526040113757855906) (lf 963882480107700240) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 2056381) (lf 137998104920076) (lf 2056381) (lf 2056381)) (node (lf 7315693605) (lf 6124985639985762959368) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 819744752043212816) (lf 1153049058962374692) (lf 1155085)) (node (lf 1044936279962452104) (lf 116561924046878) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1613893) (lf 1130534358286712852) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 9076842994153359736840) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161436819) (lf 112163273670700) (lf 9076843027138708570180) (lf 14161436819)) (node (lf 35737416622121) (lf 1008906383632285740) (lf 35737416622121) (lf 35737416622121)) (node (lf 13758980237) (lf 1130537657895387172) (lf 13758980237) (lf 13758980237)) (node (lf 135805928259766) (lf 8707754992490189996044) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 31337759285257) (lf 123159665205334) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407757334) (lf 123159530963008) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076770979996205891734) (lf 972886381565771846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3457297) (lf 7231952420594004721684) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 129755660517446) (lf 11208351879)) (node (lf 127005875314855) (lf 7379454317788934766616) (lf 127005875314855) (lf 127005875314855)) (node (lf 4094074925) (lf 1130537656284774412) (lf 4094074925) (lf 4094074925)) (node (lf 7449944167) (lf 127552476479496) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891648401540) (lf 864780748853870616) (lf 9076770953051996094502) (lf 918828891648401540)) (node (lf 26941055131661) (lf 1135001675372003368) (lf 26941055131661) (lf 26941055131661)) (node (lf 47833655336967) (lf 1130522263792844822) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040911023) (lf 7231790286609372577804) (lf 16040911023) (lf 16040911023))) (node (node (lf 954862087250813074) (lf 138550142591022) (lf 8781713147352444665944) (lf 954862087250813074)) (node (lf 12148170899) (lf 1008905284254859310) (lf 12148170899) (lf 12148170899)) (node (lf 1843345) (lf 1130534359494672422) (lf 1843345) (lf 1843345)) (node (lf 1693418338862825528) (lf 107761669537806) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 119309428007049) (lf 6346391609265000529936) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515577) (lf 123159665279062) (lf 1515577) (lf 1515577)) (node (lf 119311307448473) (lf 1071975468972752984) (lf 119311307448473) (lf 119311307448473)) (node (lf 3490077) (lf 7305649325995941199894) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 9076897045045469675542) (lf 1597575)) (node (lf 999903581552459918) (lf 6715389541134645952528) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 3825541145) (lf 1130494775062216712) (lf 3825541145) (lf 3825541145)) (node (lf 15101321433) (lf 1130538762373087342) (lf 15101321433) (lf 15101321433))) (node (node (lf 92918464454791) (lf 3309933) (lf 747687701318516772) (lf 92918464454791)) (node (lf 31339370061861) (lf 123155503497240) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575607) (lf 1130522263255973902) (lf 12953575607) (lf 12953575607)) (node (lf 9076870068535266164902) (lf 9076545756577952743432) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6420178585566483398790) (lf 138549068849182) (lf 1108004263508508720) (lf 6420178585566483398790)) (node (lf 1062944631225090188) (lf 1135007172930224168) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57730333745161) (lf 14496784472) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577880243) (lf 7305649320498383061004) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615582834835) (lf 116561117995072) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702322573461) (lf 138553498910766) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098995421161226388) (lf 138005219033136) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304224555201) (lf 7231952417295469838350) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 17181229094) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 7084369458605781860368) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 864792845495894168) (lf 1130537656016338952) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1892515) (lf 78074452492296) (lf 1892515) (lf 1892515))) (node (node (lf 7379454317793297612932) (lf 3383707) (lf 9076626836764408348708) (lf 7379454317793297612932)) (node (lf 101716168335497) (lf 6715398556030482104350) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115624304824) (lf 85222083657748) (lf 106115624304824) (lf 106115624304824)) (node (lf 9224444023324234301610) (lf 8707745983091911983112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724190736521) (lf 138549740724264) (lf 1153056756886061112) (lf 79724190736521)) (node (lf 91277957943850287122137102) (lf 1008923975550156840) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119310502109321) (lf 828752501791981604) (lf 119310502109321) (lf 119310502109321)) (node (lf 1103514964915290292) (lf 140746883989516) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7895918115861830975622) (lf 15034056899) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 123158994010166) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 1130512371275055172) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211529) (lf 101165002326036) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 130854232637496) (lf 2617319431)) (node (lf 1368103) (lf 138548129415184) (lf 1368103) (lf 1368103)) (node (lf 2056383) (lf 1130511268005314572) (lf 2056383) (lf 2056383)) (node (lf 15906709733) (lf 82472499068936) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 116561319952400) (lf 1044926379994775590) (lf 95117487743115)) (node (lf 7181017131) (lf 123159530684446) (lf 7181017131) (lf 7181017131)) (node (lf 11953940559313576148996) (lf 10403102742) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104127590605) (lf 1153056753664835592) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3556941843) (lf 123158389948460) (lf 8707836089169320017990) (lf 3556941843)) (node (lf 26941055115281) (lf 1135012670756880428) (lf 26941055115281) (lf 26941055115281)) (node (lf 15906480269) (lf 1130504672680280102) (lf 15906480269) (lf 15906480269)) (node (lf 1112522164304265398) (lf 1153040261258608652) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10330573028832560988180) (lf 16913268931) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107859607) (lf 116561924390984) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 1062958374113345606) (lf 5973401673) (lf 5973401673)) (node (lf 3162391) (lf 8560181044298291658772) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13356032135) (lf 3473751) (lf 129756868477016) (lf 13356032135)) (node (lf 6715398561535624495238) (lf 1134999475274973208) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953559213) (lf 140754333827084) (lf 12953559213) (lf 12953559213)) (node (lf 7986864231) (lf 17180983304) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603766799) (lf 123155503407128) (lf 1044936275599491120) (lf 25840603766799)) (node (lf 33538393350181) (lf 918829992769863720) (lf 33538393350181) (lf 33538393350181)) (node (lf 127008023044231) (lf 1130534358420930582) (lf 127008023044231) (lf 127008023044231)) (node (lf 1958125) (lf 90169349013516) (lf 1958125) (lf 1958125))) (node (node (lf 1237015) (lf 864790088998453300) (lf 1153055659521900632) (lf 1237015)) (node (lf 8929043885775664726162) (lf 1008906383766503470) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 101165472088112) (lf 14295916691) (lf 14295916691)) (node (lf 2056435) (lf 129751902421006) (lf 2056435) (lf 2056435))) (node (node (lf 7969822186296669536392) (lf 918821195066097680) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825655861) (lf 123159664312398) (lf 3825655861) (lf 3825655861)) (node (lf 977398781112287384) (lf 140754334449752) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3473695) (lf 6789149499130388987926) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 1107967979624464406) (lf 90119)) (node (lf 1269899) (lf 6641584550441164013584) (lf 1269899) (lf 1269899)) (node (lf 3825655849) (lf 698134917183275016) (lf 3825655849) (lf 3825655849)) (node (lf 2056415) (lf 1099005862830047336) (lf 2056415) (lf 2056415))) (node (node (lf 22541666230281) (lf 3162467) (lf 134155988795496) (lf 22541666230281)) (node (lf 1384489) (lf 1008901984243531800) (lf 1384489) (lf 1384489)) (node (lf 1564735) (lf 16845488142) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 7969732104954111623176) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603750407) (lf 774708756708950046) (lf 891820483057057840) (lf 25840603750407)) (node (lf 90671650296583557193433100) (lf 6715425583125804515368) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1035945575395639430) (lf 16845668388) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941737) (lf 108861046964236) (lf 1941737) (lf 1941737))) (node (node (lf 47832447000599) (lf 864791194952532022) (lf 1153056760912593012) (lf 47832447000599)) (node (lf 31339638464533) (lf 1135012670891098158) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771155) (lf 138001997414448) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153060609606975724) (lf 6125057700878335901710) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1597587) (lf 3506479) (lf 127554355527716) (lf 1597587)) (node (lf 417827) (lf 1135001673761390608) (lf 417827) (lf 417827)) (node (lf 106115288719529) (lf 882790748243132424) (lf 106115288719529) (lf 106115288719529)) (node (lf 876647) (lf 5239505895649074839560) (lf 876647) (lf 876647))) (node (node (lf 84122371432581) (lf 3285391) (lf 8707610890496253411364) (lf 84122371432581)) (node (lf 57727112224777) (lf 6346436652957855711262) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819226783) (lf 1130534357884059662) (lf 12819226783) (lf 12819226783)) (node (lf 13282128667113555558440) (lf 972852292208689160) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 783713206178758790) (lf 819747494782369827) (lf 140753998102576) (lf 783713206178758790)) (node (lf 26941189349415) (lf 954873083440201768) (lf 26941189349415) (lf 26941189349415)) (node (lf 110514274869385) (lf 16846258284) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564533) (lf 1153011673955860492) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615582834823) (lf 138551350550592) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702859460773) (lf 116561924227124) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254295) (lf 1130512370469748792) (lf 65426915254295) (lf 65426915254295)) (node (lf 3195139) (lf 7969885230639977381902) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 15570108464) (lf 13221568645)) (node (lf 125906229469349) (lf 954868683783012368) (lf 125906229469349) (lf 125906229469349)) (node (lf 516147) (lf 698140415009931276) (lf 516147) (lf 516147)) (node (lf 8929278100447367282850) (lf 7231763262812585050120) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1197980591564357643) (lf 3539327) (lf 9076689887159191650340) (lf 1197980591564357643)) (node (lf 128104447385737) (lf 1135002774212558878) (lf 128104447385737) (lf 128104447385737)) (node (lf 140750441906360) (lf 891797948303196180) (lf 140750441906360) (lf 140750441906360)) (node (lf 200118431989804) (lf 1153030365385375752) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 1204243) (lf 810742495423397932) (lf 1153030369411907652) (lf 1204243)) (node (lf 1071952929991475342) (lf 918829993038299180) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 128107668906121) (lf 1130512369127571492) (lf 128107668906121) (lf 128107668906121)) (node (lf 974903) (lf 7305793435686459179020) (lf 974903) (lf 974903))) (node (node (lf 1253401) (lf 15033983054) (lf 1253401) (lf 1253401)) (node (lf 65424633258007) (lf 1008923976489680950) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 1062957274601717828) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 129752305074196) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 118760409858116) (lf 4764917767)) (node (lf 88859811084653856798556166) (lf 6420178589958019465240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 2056363) (lf 1044920335097200652) (lf 2056363) (lf 2056363)) (node (lf 15906676933) (lf 90169080578056) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552868493) (lf 734173610880778264) (lf 9076626837863919976486) (lf 112711552868493)) (node (lf 15772000427) (lf 6641602578033813061672) (lf 15772000427) (lf 15772000427)) (node (lf 7822338331541218279556) (lf 137998776008726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1957999) (lf 7305550241306580729868) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 900827139535339566) (lf 9076843028238220197958) (lf 117108257235091)) (node (lf 11215908654132681310224) (lf 963882481986748460) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1504262753983447054) (lf 972868789379727398) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 7986815033) (lf 81373390077966) (lf 7986815033) (lf 7986815033))) (node (node (lf 119307280507029) (lf 6715299469142098378768) (lf 119307280507029) (lf 119307280507029)) (node (lf 135801968320663) (lf 123159531028552) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 1130537660177088582) (lf 123709622509781) (lf 123709622509781)) (node (lf 3408153) (lf 101165136543766) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 9076626829067826954262) (lf 1138821)) (node (lf 157234323775510) (lf 918826692624318480) (lf 157234323775510) (lf 157234323775510)) (node (lf 4362543157) (lf 1130484879457419272) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 140754334580840) (lf 1728667) (lf 1728667))) (node (node (lf 79790579942186610048679940) (lf 3178857) (lf 135255768875116) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 7084369463003828371480) (lf 57727112241189) (lf 57727112241189)) (node (lf 532543) (lf 137998239137806) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 1153011673687425032) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365067) (lf 864780749256523806) (lf 972886377069330480) (lf 87420906365067)) (node (lf 90673421238059478307602444) (lf 1008905283852206120) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 40136939708425) (lf 2056240) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990771) (lf 130851279847436) (lf 1990771) (lf 1990771))) (node (node (lf 30238650327047) (lf 963877534855512118) (lf 30238650327047) (lf 30238650327047)) (node (lf 93089501971846011145191444) (lf 123158993944622) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771141) (lf 138004279394352) (lf 134704738771141) (lf 134704738771141)) (node (lf 1139548161054703804) (lf 828740400520232974) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1409359877) (lf 3309873) (lf 11140464678) (lf 1409359877)) (node (lf 1466531) (lf 918829991159250960) (lf 1466531) (lf 1466531)) (node (lf 106115288703129) (lf 1130522262853320712) (lf 106115288703129) (lf 106115288703129)) (node (lf 1925349) (lf 630578717843881992) (lf 1925349) (lf 1925349))) (node (node (lf 92919001391241) (lf 3252619) (lf 891802890870849572) (lf 92919001391241)) (node (lf 57728185999369) (lf 7379454321087469649950) (lf 57728185999369) (lf 57728185999369)) (node (lf 11806208975238779568176) (lf 1130485979774369812) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1049465172316979368) (lf 7969822176946659196936) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 26939175854089) (lf 900812289282998307) (lf 1153029269094957112) (lf 26939175854089)) (node (lf 25841409253391) (lf 112161460961320) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906183) (lf 16510050422) (lf 128107668906183) (lf 128107668906183)) (node (lf 134706483601589) (lf 8707610877302113878028) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118208171532435) (lf 123158724673603) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759972) (lf 1008923976355463220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713690646) (lf 1130533261190987832) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3326211) (lf 8781623034677966864398) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 16509747248) (lf 11074183301)) (node (lf 125905692565637) (lf 7896107262643771342864) (lf 125905692565637) (lf 125905692565637)) (node (lf 1548467) (lf 1130493675819008012) (lf 1548467) (lf 1548467)) (node (lf 7047258181) (lf 5534689829625983565832) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 774708755769425936) (lf 1153040262869221412) (lf 13624270987)) (node (lf 1044928033423917192) (lf 864777995108745246) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1630403) (lf 1044920335634071572) (lf 1630403) (lf 1630403)) (node (lf 139104127639757) (lf 9076770936559321677832) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013707411) (lf 900814494413422636) (lf 9076770969544670511172) (lf 12013707411)) (node (lf 26941189365801) (lf 918833291573231660) (lf 26941189365801) (lf 26941189365801)) (node (lf 15772246155) (lf 1062939682415673380) (lf 15772246155) (lf 15772246155)) (node (lf 135805995245751) (lf 1153029266142167052) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 31337759301641) (lf 15034122435) (lf 31337759301641) (lf 31337759301641)) (node (lf 93696104730989123407855654) (lf 123158994092096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 1130537660042870852) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211535) (lf 738671705970737172) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 17181474884) (lf 11208302727)) (node (lf 96218610196615) (lf 6641584554839210524696) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362575925) (lf 1071941932861472780) (lf 4362575925) (lf 4362575925)) (node (lf 15369543845) (lf 107761266884616) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 783715955561054232) (lf 8560262118987189125158) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 774711500119310376) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1630279) (lf 891797948437413910) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 1152999579327774732) (lf 7449731119) (lf 7449731119))) (node (node (lf 117110136283269) (lf 123156979802158) (lf 8781695132953935151192) (lf 117110136283269)) (node (lf 7717953587) (lf 123159530799148) (lf 7717953587) (lf 7717953587)) (node (lf 1679505) (lf 1062940781927301158) (lf 1679505) (lf 1679505)) (node (lf 7852466233) (lf 91268994875406) (lf 7852466233) (lf 7852466233))) (node (node (lf 101715094446217) (lf 684626313432203280) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 15034056782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441666201) (lf 1044953871208480856) (lf 119311441666201) (lf 119311441666201)) (node (lf 3391773) (lf 127553416003606) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 8707836062781040951318) (lf 1138823)) (node (lf 855771350710796430) (lf 1134999474738102288) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35737953443865) (lf 738675560167014408) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101321431) (lf 1130537662727225452) (lf 15101321431) (lf 15101321431))) (node (node (lf 79791760605869320014209030) (lf 3178861) (lf 135256305746036) (lf 79791760605869320014209030)) (node (lf 31338833174537) (lf 1008916277894905880) (lf 31338833174537) (lf 31338833174537)) (node (lf 4228243487) (lf 891797947900542990) (lf 4228243487) (lf 4228243487)) (node (lf 16577781959) (lf 7969741112153366380552) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938927759) (lf 123155906060318) (lf 1044953867785797680) (lf 96217938927759)) (node (lf 130303739076749) (lf 819747496393097256) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333745221) (lf 16845930564) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443662547) (lf 6125057699778824273932) (lf 16443662547) (lf 16443662547))) (node (node (lf 84023517546404981246148614) (lf 138550680248374) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973740197) (lf 138550142681134) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098997070630109380) (lf 138004682096688) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 210014640652350) (lf 1044913185855242254) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 129753513033766) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 1135002773273034768) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 864792845495992488) (lf 1130533257969762312) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1925351) (lf 8559919828922833928200) (lf 1925351) (lf 1925351))) (node (node (lf 6198790635083801870468) (lf 3219847) (lf 140748494602276) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 7084324430306089467934) (lf 101716168335525) (lf 101716168335525)) (node (lf 1441187618913452080) (lf 1130493676355878932) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906726091) (lf 7305793433487435923464) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225005488064806924) (lf 123156577935400) (lf 1153030368606601272) (lf 1225005488064806924)) (node (lf 91276186993368266130636814) (lf 123156577239080) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15638012101) (lf 747687708499165220) (lf 15638012101) (lf 15638012101)) (node (lf 1135041812513980628) (lf 972854491231944716) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118209782210711) (lf 117661435084867) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424645268) (lf 1008911881861595190) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 1130538758749208632) (lf 119311441748119) (lf 119311441748119)) (node (lf 3514795) (lf 90169885884436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3440961) (lf 118759604551736) (lf 1105927)) (node (lf 8412490009117514285188) (lf 123158993698832) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564851) (lf 828747552983023628) (lf 1564851) (lf 1564851)) (node (lf 7852564549) (lf 6789068426640514777096) (lf 7852564549) (lf 7852564549))) (node (node (lf 3020038157) (lf 864780748316999696) (lf 1153056755543883812) (lf 3020038157)) (node (lf 1400875) (lf 123158993813534) (lf 1400875) (lf 1400875)) (node (lf 1459221259681833026) (lf 1130537656821645332) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16980484301) (lf 1153049057083326472) (lf 16980484301) (lf 16980484301))) (node (node (lf 7748434236364146507923) (lf 94568939372588) (lf 1153049061109858372) (lf 7748434236364146507923)) (node (lf 26941189333009) (lf 918839888643096620) (lf 26941189333009) (lf 26941189333009)) (node (lf 112713566560397) (lf 1107975678689460260) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805928128694) (lf 1153030365653811212) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 48929945329673) (lf 16913268771) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107957927) (lf 138552693751872) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 1130522267014070342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3490065) (lf 7305739396888977145876) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 135253218738246) (lf 13355835527)) (node (lf 127004935774343) (lf 954855490180153368) (lf 127004935774343) (lf 127004935774343)) (node (lf 499765) (lf 1107970729880502284) (lf 499765) (lf 499765)) (node (lf 7986815079) (lf 129751499767816) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171471) (lf 864774695835664408) (lf 1153040263003439142) (lf 1171471)) (node (lf 59926672416811) (lf 6715398561528040243240) (lf 59926672416811) (lf 59926672416811)) (node (lf 98531217785703672605851654) (lf 1044920335768289302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407344877742) (lf 1153002877862707212) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230218758660702340) (lf 138551552753710) (lf 1153051261475323992) (lf 7822230218758660702340)) (node (lf 16308936883) (lf 7084369475098456277038) (lf 16308936883) (lf 16308936883)) (node (lf 123158994157712) (lf 1130537658029604902) (lf 123158994157712) (lf 123158994157712)) (node (lf 1693418338862694456) (lf 108861181181966) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 828746454143238280) (lf 6420178585559972954128) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558581) (lf 138552828067926) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622395033) (lf 1130534362850115672) (lf 123709622395033) (lf 123709622395033)) (node (lf 3359007) (lf 7969732112650693017622) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204363) (lf 3457325) (lf 91270471270436) (lf 1204363)) (node (lf 8191210140077751713934) (lf 7084324422609508073488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94298575369917379513745432) (lf 85221278351368) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 17248821465) (lf 140754334629998) (lf 17248821465) (lf 17248821465))) (node (node (lf 110510650499207) (lf 3342701) (lf 6789149506826970382372) (lf 110510650499207)) (node (lf 26940786647049) (lf 963886878691082264) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575599) (lf 1044920335231418382) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 1153012773199069192) (lf 1908841) (lf 1908841))) (node (node (lf 711647915559436422) (lf 774711505823563816) (lf 140751984590896) (lf 711647915559436422)) (node (lf 1062952877763674252) (lf 918839888374661160) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12101460469257547055112) (lf 16846094424) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16309182643) (lf 7969732107153134878732) (lf 16309182643) (lf 16309182643))) (node (node (lf 118207768879251) (lf 123158188548160) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447589) (lf 7084369478396991160372) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098997070629994644) (lf 17181925424) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17248821441) (lf 7305739393590442262542) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630814725) (lf 3473719) (lf 12348489776) (lf 4630814725)) (node (lf 99517413531813) (lf 918834389205827600) (lf 99517413531813) (lf 99517413531813)) (node (lf 864792845361676440) (lf 1130538755527983112) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1990891) (lf 6051171642093026263048) (lf 1990891) (lf 1990891))) (node (node (lf 7379454317793767399558) (lf 3408255) (lf 7969876235535350530084) (lf 7379454317793767399558)) (node (lf 128105521160359) (lf 7084333437505344225310) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620231151800) (lf 137998641790996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1941613) (lf 1153029265873731592) (lf 1941613) (lf 1941613))) (node (node (lf 9731956877) (lf 783720904101576748) (lf 7969885260326791331908) (lf 9731956877)) (node (lf 91277957943849737030778894) (lf 1135024765116530728) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 128106595131529) (lf 1130504672546062372) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135041811574325428) (lf 8560117989505461846028) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7896026205551489900690) (lf 16913105059) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424767508519) (lf 138552156799030) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 972885282054144068) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227913) (lf 107762072190996) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 134152767569976) (lf 4764803079)) (node (lf 30239724216359) (lf 123159530569744) (lf 30239724216359) (lf 30239724216359)) (node (lf 1466539) (lf 891797947766325260) (lf 1466539) (lf 1466539)) (node (lf 16443580645) (lf 6789077433839769534472) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787531) (lf 123154966536208) (lf 1107976775717486630) (lf 112709673787531)) (node (lf 3154468875) (lf 138552693473310) (lf 3154468875) (lf 3154468875)) (node (lf 1459221259480481796) (lf 16845553686) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104127590573) (lf 78074720927756) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3556974613) (lf 138550009159724) (lf 9002983994349209714758) (lf 3556974613)) (node (lf 35737416605713) (lf 918844286689673260) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886822541) (lf 882796796832153638) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913385) (lf 9076842996352382992396) (lf 7986913385) (lf 7986913385))) (node (node (lf 10330573028832560988168) (lf 5829855753602429288464) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 135802102669479) (lf 123158994157640) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106505241) (lf 1130533262130511942) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211543) (lf 8707836061681529323540) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122313) (lf 3490135) (lf 134154915053656) (lf 1122313)) (node (lf 8486322024707362447522) (lf 7084324427007554584600) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16980123837) (lf 698139315632504846) (lf 16980123837) (lf 16980123837)) (node (lf 7449927751) (lf 6125057697579801018376) (lf 7449927751) (lf 7449927751))) (node (node (lf 43432789811215) (lf 123158389784600) (lf 1062950674377408560) (lf 43432789811215)) (node (lf 26941055082509) (lf 783718699374067752) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575462789314) (lf 1130537656955863062) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 17248936169) (lf 91268860657676) (lf 17248936169) (lf 17248936169))) (node (node (lf 17044108140563) (lf 123157383241780) (lf 1153056759033544792) (lf 17044108140563)) (node (lf 1482805) (lf 7379562416274619760686) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 138001057775664) (lf 16309215443) (lf 16309215443)) (node (lf 2056427) (lf 130851414065166) (lf 2056427) (lf 2056427))) (node (node (lf 972878684850667656) (lf 1008893187613507600) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737953558569) (lf 16913268814) (lf 35737953558569) (lf 35737953558569)) (node (lf 1008925627905540248) (lf 1062977065811017832) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3490079) (lf 7969741119849947774998) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 548871) (lf 3309861) (lf 140747555078166) (lf 548871)) (node (lf 156134677839884) (lf 6715371526736136437776) (lf 156134677839884) (lf 156134677839884)) (node (lf 3825655833) (lf 1130480481410842632) (lf 3825655833) (lf 3825655833)) (node (lf 1826971) (lf 1130537662458789992) (lf 1826971) (lf 1826971))) (node (node (lf 40133852274697) (lf 3195235) (lf 135255500439656) (lf 40133852274697)) (node (lf 26940786663461) (lf 6715425574329711493144) (lf 26940786663461) (lf 26940786663461)) (node (lf 4362592311) (lf 738675560569667598) (lf 4362592311) (lf 4362592311)) (node (lf 16040927463) (lf 8560027915313891016712) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863667727) (lf 783715955963707422) (lf 972885277557686320) (lf 43433863667727)) (node (lf 90673421238059478307651620) (lf 7084360464600666636328) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 11141341222) (lf 1646665) (lf 1646665)) (node (lf 2105581) (lf 118756651761676) (lf 2105581) (lf 2105581))) (node (node (lf 30238650327059) (lf 900827140072210486) (lf 30238650327059) (lf 30238650327059)) (node (lf 64325255864357) (lf 900815588220796974) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530389) (lf 118757658394672) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445872513900345131196) (lf 747675606690611214) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 129753378816036) (lf 7158066364012550996100)) (node (lf 1351843) (lf 6715398548333900709904) (lf 1351843) (lf 1351843)) (node (lf 106115288719513) (lf 1130511267736879112) (lf 106115288719513) (lf 106115288719513)) (node (lf 843843) (lf 76974940848136) (lf 843843) (lf 843843))) (node (node (lf 92918464454789) (lf 3342703) (lf 9076545771971115532324) (lf 92918464454789)) (node (lf 31339370061833) (lf 6420223629252828135454) (lf 31339370061833) (lf 31339370061833)) (node (lf 864796144030826654) (lf 1107970730014720014) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638257833) (lf 1044909887320358920) (lf 15638257833) (lf 15638257833))) (node (node (lf 1187857) (lf 819747502097350696) (lf 7305793459875714990136) (lf 1187857)) (node (lf 26941189316623) (lf 7896107275837910876200) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564270279) (lf 15973179502) (lf 14564270279) (lf 14564270279)) (node (lf 1675403390463279156) (lf 747674507178983436) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118207768879239) (lf 112163608395843) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702859460757) (lf 123158993993780) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426780905495) (lf 1130522266074546232) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 8560181040999756775438) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 15838576688) (lf 10000375941)) (node (lf 125905424130181) (lf 1008911879311458320) (lf 125905424130181) (lf 125905424130181)) (node (lf 417835) (lf 10403020812) (lf 417835) (lf 417835)) (node (lf 1876069) (lf 7305550239107557474312) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 734170311808974864) (lf 8560262117887677497380) (lf 9597722763)) (node (lf 128105521160329) (lf 1008905283181117470) (lf 128105521160329) (lf 128105521160329)) (node (lf 565315) (lf 1130512368053829652) (lf 565315) (lf 565315)) (node (lf 200118431940652) (lf 8560262102494514708488) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 1543675923) (lf 819749701120606252) (lf 8560262135479863541828) (lf 1543675923)) (node (lf 1071961176664260750) (lf 954858790057263148) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8560262138234951729288) (lf 972867689868099620) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986667575) (lf 7969876222341210996748) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 16912072771) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 138553498976310) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116164759) (lf 1130533261996294212) (lf 135804116164759) (lf 135804116164759)) (node (lf 3195149) (lf 130851816718356) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 127556503011396) (lf 4765048839)) (node (lf 88859811120682653817520134) (lf 711652309242986520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 2056347) (lf 1130531059214909452) (lf 2056347) (lf 2056347)) (node (lf 15906676901) (lf 91268592222216) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 711652308504789016) (lf 7969876236634862157862) (lf 112711552835717)) (node (lf 11745452171) (lf 6715389554328785485864) (lf 11745452171) (lf 11745452171)) (node (lf 8412634141899923931268) (lf 1130504671606538262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960527) (lf 7969633027961332547596) (lf 7449960527) (lf 7449960527))) (node (node (lf 99516071190661) (lf 112163273687086) (lf 1153049061244076102) (lf 99516071190661)) (node (lf 1466419) (lf 123158993928236) (lf 1466419) (lf 1466419)) (node (lf 1679561) (lf 1130522264866586662) (lf 1679561) (lf 1679561)) (node (lf 7986683961) (lf 82472901722126) (lf 7986683961) (lf 7986683961))) (node (node (lf 101715094462601) (lf 7084234350616960499728) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 138552693817416) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764553) (lf 1107994370387132486) (lf 119311441764553) (lf 119311441764553)) (node (lf 3424537) (lf 107762206408726) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 8560181045397803286550) (lf 1204357)) (node (lf 157234323775502) (lf 756683907470262288) (lf 157234323775502) (lf 157234323775502)) (node (lf 31339638497305) (lf 1130485978969063432) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056395) (lf 1071986464089030764) (lf 2056395) (lf 2056395))) (node (node (lf 79791760533807327459983364) (lf 3211625) (lf 17181802604) (lf 79791760533807327459983364)) (node (lf 31339370061863) (lf 1008906382290108440) (lf 31339370061863) (lf 31339370061863)) (node (lf 4228309039) (lf 1130504671069667342) (lf 4228309039) (lf 4228309039)) (node (lf 16577847527) (lf 747672308155727880) (lf 16577847527) (lf 16577847527))) (node (node (lf 96216999387275) (lf 864777994370547742) (lf 1044943972181000240) (lf 96216999387275)) (node (lf 95119232770189) (lf 1135006073418580008) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745223) (lf 12349300792) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986913395) (lf 134149814779916) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447049751) (lf 123157517459510) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593337380) (lf 116559910125614) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307415701) (lf 129752774836272) (lf 119311307415701) (lf 119311307415701)) (node (lf 210014640652350) (lf 882783596853985294) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2483101701) (lf 3326257) (lf 101166210285606) (lf 2483101701)) (node (lf 1351717) (lf 783705505234534416) (lf 1351717) (lf 1351717)) (node (lf 101716973658265) (lf 1044920334828765192) (lf 101716973658265) (lf 101716973658265)) (node (lf 1990885) (lf 7231754255613330292744) (lf 1990885) (lf 1990885))) (node (node (lf 110511187435657) (lf 3424633) (lf 972867685371478052) (lf 110511187435657)) (node (lf 89462576903014139050622984) (lf 756691604051656734) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1441187619047702584) (lf 10403086356) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449976939) (lf 8560117987306438590472) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175837705) (lf 900827139132686376) (lf 7969885253729721565240) (lf 26939175837705)) (node (lf 61026049810471) (lf 123158993895464) (lf 61026049810471) (lf 61026049810471)) (node (lf 119310502125705) (lf 16846340214) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104664461525) (lf 1153012773467504652) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782145171) (lf 123158725681224) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424759956) (lf 138553498959924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1540295949585793046) (lf 1071957876786708536) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3350935) (lf 82473304375316) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 2097200) (lf 13221666949)) (node (lf 125906229436549) (lf 1008916277358034960) (lf 125906229436549) (lf 125906229436549)) (node (lf 1548459) (lf 747682759690207244) (lf 1548459) (lf 1548459)) (node (lf 7047258149) (lf 81372987424776) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 783715955024183312) (lf 8707908128071660404772) (lf 13624500363)) (node (lf 8560118005452542083208) (lf 1008911880250982430) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663171) (lf 1130531059751780372) (lf 1663171) (lf 1663171)) (node (lf 130307900154029) (lf 1153040260990173192) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161191059) (lf 112161729118243) (lf 1153040265016705092) (lf 14161191059)) (node (lf 35737416622125) (lf 1008905284120641580) (lf 35737416622125) (lf 35737416622125)) (node (lf 1053954476615417994) (lf 1130533259848810532) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 135805189939383) (lf 7969885229540465754124) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 48929945346057) (lf 16913170595) (lf 48929945346057) (lf 48929945346057)) (node (lf 93696104730989123407855638) (lf 138552156880960) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 1130538759554515012) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244303) (lf 828743699055116308) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 118760544075846) (lf 13355786375)) (node (lf 127005338443943) (lf 6715371531134182948888) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362575917) (lf 1130534357749841932) (lf 4362575917) (lf 4362575917)) (node (lf 9003074085041038983332) (lf 108860778528776) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828891648401546) (lf 810737553325326360) (lf 8707836071577133973542) (lf 918828891648401546)) (node (lf 1417261) (lf 954857690277183528) (lf 1417261) (lf 1417261)) (node (lf 47834058006599) (lf 1130512368188047382) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503516619794991923246) (lf 81373255860236) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 810731505810817156) (lf 123158389964846) (lf 9076843038133824847960) (lf 810731505810817156)) (node (lf 7717969971) (lf 1008923975818592300) (lf 7717969971) (lf 7717969971)) (node (lf 1843401) (lf 1130533259983028262) (lf 1843401) (lf 1843401)) (node (lf 7047159865) (lf 9529851918) (lf 7047159865) (lf 7047159865))) (node (node (lf 119307280490633) (lf 1008889889078575120) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651826838) (lf 16913104974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622493385) (lf 1130531064315183192) (lf 123709622493385) (lf 123709622493385)) (node (lf 3440925) (lf 129752439291926) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 9002983967960930648086) (lf 1204359)) (node (lf 999886538786652302) (lf 6420241635954756255760) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362543145) (lf 1130493675550572552) (lf 4362543145) (lf 4362543145)) (node (lf 15101321375) (lf 140754334613612) (lf 15101321375) (lf 15101321375))) (node (node (lf 79791760605869320014209028) (lf 3195245) (lf 17181868148) (lf 79791760605869320014209028)) (node (lf 57728185999399) (lf 123158993764376) (lf 57728185999399) (lf 57728185999399)) (node (lf 516143) (lf 1130512367651176462) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 8560036922513145774088) (lf 16577781927) (lf 16577781927))) (node (node (lf 96217938911371) (lf 123158389833758) (lf 1062968266563715120) (lf 96217938911371)) (node (lf 846771849111306380) (lf 7896026211044618059816) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933166948361) (lf 13288824902) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443662515) (lf 738667307924226060) (lf 16443662515) (lf 16443662515))) (node (node (lf 84023517546408279781031942) (lf 900825483422752832) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 134702591025331) (lf 123159530815534) (lf 134702591025331) (lf 134702591025331)) (node (lf 972894631594852500) (lf 138005084799024) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17249050849) (lf 1062927584633159694) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 130853024677926) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 918833289694183440) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 864792845495992472) (lf 1071941932593037320) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1990887) (lf 8707493781512778776584) (lf 1990887) (lf 1990887))) (node (node (lf 7379382255801213173892) (lf 3416479) (lf 8560118002699601379364) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 918828892587130910) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744825) (lf 747682760227078164) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040943819) (lf 7969876220142187741192) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225005488064806920) (lf 123156577148968) (lf 9076770962947600744504) (lf 1225005488064806920)) (node (lf 91277957943850287122169894) (lf 123159530766376) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13490495625) (lf 90170355744804) (lf 13490495625) (lf 13490495625)) (node (lf 1135041812513980596) (lf 1044912086343614476) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118209782145159) (lf 15034056867) (lf 118209782145159) (lf 118209782145159)) (node (lf 1499191) (lf 7896107283534492270646) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 140754334187576) (lf 122610110881991) (lf 122610110881991)) (node (lf 3547567) (lf 91269397528596) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 127555697705016) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 138552156487696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564843) (lf 1130504670935449612) (lf 1564843) (lf 1564843)) (node (lf 7852564517) (lf 7969660047360073564168) (lf 7852564517) (lf 7852564517))) (node (node (lf 3020005381) (lf 864770297789153296) (lf 828753594659766310) (lf 3020005381)) (node (lf 3154485291) (lf 123155906150430) (lf 3154485291) (lf 3154485291)) (node (lf 1459205866317692932) (lf 1130538756333289492) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16980484269) (lf 9003074032256896827400) (lf 16980484269) (lf 16980484269))) (node (node (lf 1220629) (lf 963864889196724268) (lf 1153051260133146692) (lf 1220629)) (node (lf 35737416622097) (lf 954868685662060588) (lf 35737416622097) (lf 35737416622097)) (node (lf 15906480325) (lf 91269867372582) (lf 15906480325) (lf 15906480325)) (node (lf 1112522164304265398) (lf 8560262104693537964044) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48932092846101) (lf 16913268899) (lf 48932092846101) (lf 48932092846101)) (node (lf 135802102669491) (lf 1008923977160769600) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 1044943975603830854) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195157) (lf 7969822183543728963604) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208417415) (lf 3408215) (lf 17181491270) (lf 11208417415)) (node (lf 100617059360903) (lf 7895963151853741735960) (lf 100617059360903) (lf 100617059360903)) (node (lf 499757) (lf 1130538755796418572) (lf 499757) (lf 499757)) (node (lf 7047274567) (lf 134149546344456) (lf 7047274567) (lf 7047274567))) (node (node (lf 25839664226315) (lf 900827138058944536) (lf 8707908129171172032550) (lf 25839664226315)) (node (lf 24741897609229) (lf 7084333443002902364200) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821732469624815622) (lf 1130531059885998102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960233) (lf 82472767504396) (lf 16040960233) (lf 16040960233))) (node (node (lf 954862087049461892) (lf 819754099167117364) (lf 1153052360986968152) (lf 954862087049461892)) (node (lf 12282388627) (lf 819750794927980590) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 1130538757541249062) (lf 14430150867) (lf 14430150867)) (node (lf 1693417238545760312) (lf 118756785979406) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 972861642219094152) (lf 7084261372214724771856) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772813353) (lf 16913268940) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008925627905638600) (lf 1130537661385048152) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3408159) (lf 9076536757075279380502) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335435) (lf 3359023) (lf 11006246948) (lf 1335435)) (node (lf 303139) (lf 918828891647606800) (lf 303139) (lf 303139)) (node (lf 106115288719541) (lf 137997836484616) (lf 106115288719541) (lf 106115288719541)) (node (lf 140752589668568) (lf 1130538762775740532) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 92919001325703) (lf 3162479) (lf 7305658340891777351716) (lf 92919001325703)) (node (lf 57727649128485) (lf 123159530635288) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575583) (lf 1130531059349127182) (lf 12953575583) (lf 12953575583)) (node (lf 7047274537) (lf 828737101985349640) (lf 7047274537) (lf 7047274537))) (node (node (lf 783705509597364358) (lf 783718705078321192) (lf 140753058463792) (lf 783705509597364358)) (node (lf 8707709974640019669132) (lf 954868685393625128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490512069) (lf 15570526312) (lf 13490512069) (lf 13490512069)) (node (lf 9224480056519836713138) (lf 8560027917512914272268) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87421443301511) (lf 123158187761728) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973625493) (lf 1008906384169156660) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 882806692436803640) (lf 1761367) (lf 1761367)) (node (lf 141304157438144) (lf 7305793436785970806798) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 9463472261) (lf 3506487) (lf 13153894448) (lf 9463472261)) (node (lf 95119098552453) (lf 1008906381753237520) (lf 95119098552453) (lf 95119098552453)) (node (lf 516157) (lf 140754333794312) (lf 516157) (lf 516157)) (node (lf 1925283) (lf 6124958618387998687240) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793767399556) (lf 3441023) (lf 7969885242734605287460) (lf 7379454317793767399556)) (node (lf 128104447402121) (lf 7379481342685233922078) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620231151800) (lf 1130504671472320532) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 200118431989860) (lf 7969885227341442498568) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 9731956873) (lf 783720897659125804) (lf 8560181070686570725444) (lf 9731956873)) (node (lf 131403384938639) (lf 138553498861608) (lf 131403384938639) (lf 131403384938639)) (node (lf 15638143177) (lf 882795697320525860) (lf 15638143177) (lf 15638143177)) (node (lf 2023543) (lf 8707691942095406694412) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 16913104963) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424767508503) (lf 963870381587415094) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 1130522266879852612) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 108861583835156) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 135252279214136) (lf 2617368583)) (node (lf 56628540153895) (lf 138552693358608) (lf 56628540153895) (lf 56628540153895)) (node (lf 1466523) (lf 1130512367516958732) (lf 1466523) (lf 1466523)) (node (lf 15638241477) (lf 7969669054559328321544) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835723) (lf 123158389719056) (lf 140748628820006) (lf 112711552835723)) (node (lf 7181033515) (lf 1008923974879068190) (lf 7181033515) (lf 7181033515)) (node (lf 117111747322053) (lf 738675561106538518) (lf 117111747322053) (lf 117111747322053)) (node (lf 130307497500845) (lf 6051171644292049518604) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3556941829) (lf 810743601377476654) (lf 9076770970644182138950) (lf 3556941829)) (node (lf 35737416572945) (lf 1008916279237083180) (lf 35737416572945) (lf 35737416572945)) (node (lf 1062962225558880396) (lf 1130511269750145062) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986913369) (lf 1153049057351761932) (lf 7986913369) (lf 7986913369))) (node (node (lf 10330573028832560971784) (lf 6198790635077291409424) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135802102669463) (lf 138552156946504) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401625) (lf 1071965573368102982) (lf 5973401625) (lf 5973401625)) (node (lf 3277079) (lf 90170020102166) (lf 3277079) (lf 3277079)))) (node (node (node (lf 22541129293831) (lf 3211609) (lf 135254426697816) (lf 22541129293831)) (node (lf 8486285992611741450374) (lf 918828892184477720) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12685058221) (lf 698140415144149006) (lf 12685058221) (lf 12685058221)) (node (lf 7449927719) (lf 738665108900970504) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863553039) (lf 138549405089816) (lf 1071957873766367280) (lf 43433863553039)) (node (lf 59926672416805) (lf 954858789788827688) (lf 59926672416805) (lf 59926672416805)) (node (lf 963880284776317062) (lf 1107970730551590934) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958121) (lf 9395634188) (lf 1958121) (lf 1958121))) (node (node (lf 30238247673875) (lf 123157382455348) (lf 1153051262549065832) (lf 30238247673875)) (node (lf 31339638579237) (lf 864786791201767470) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 107762541953072) (lf 14430134419) (lf 14430134419)) (node (lf 141304224719085) (lf 134149948997646) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 972878684850651272) (lf 1134993977179881488) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953558553) (lf 123159665344598) (lf 35737953558553) (lf 35737953558553)) (node (lf 1008925627771322520) (lf 1130533264412213352) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3178789) (lf 9076545764274534137878) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p37730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bd634085a709ed4bce44880930f7f22043df52f183d201ac05d43ef8d2a01bc28143ed87da11541f752ef807e04ec95d52ed8cba1ab292bc21f24ad4bae11092e0a5d3042440787cf915a1f3a973c00f001606e2972c00b03754b8e110829504ca4a2c04952e18cf2018c13344fd899a13f296fc221028e07241dd8267032a229640887df914a1f7a96ec2c70a8a02f21dac0750a010ec61da844d07614b6e3c89195041921d603d8874a5b3068c30c85d0a5af16f427e41c183823eec0ea90548383074c0ec8fc0837b070400b81bca5ab4b5496b90250542415a96bc2a5055a408296ace731cd60a8c7325097a12e40ac1c58fcaa5a7393c73b838b1cc94b46113804904a14b3e20d841715111cf60a5816e8e731cf43178738903b22a440e52cd85ae0ce2965c66d04b14b261f283df05954b1e2c58612a58b031c07452c38e261cda960c7130cd21cda10dc4510896185c10d52bf89420f9a449c84f112508de10f8035060608da95ec0c702354aee06380eca573052c0638026a56f1de43cf4759a3ae11a438d837a8eab1d5431b8758a37f08048df8612a56b08a4141c69705054ace24e920690bb047c17180c7063d2136462844910ba2132958c3cf255f22fc41dc8b110754ab618c832105c603aa955c7530ea20f942e752a9818e03aa953c20501d54a962bc871ea547031c08e52a184560b8c013527980ba49e294fd191086205ba94ec3bd04cd4a6e24e84baa533006432252978d0a13d626484f4a52b132403384f6a5270dc4234529188a2118c18b528f84521a4c322528d84ce4a2e44287b8a51305442da8580a50f1144309528585761a4c036827ea5070b0418b528181222006400927f916a1eea415c8ad105549f6352826524f7221444648279166209a93cc4c909ea024493bc86911661ee293ac75d1a5549ce00b801d023949c63ae8d9aa4df0b841a0526d9b660e1466a526b899614ec02284e8a4d319143bd87190c2522be24484ac8f631ec445744d9898e1362779c035007a3bca933c8b310d14996932926720660a1c8125267853e0a4c80e5265a03e4114146902ca4c7087c11b526180d602da92cc77b24b1497e6968d1b0ec6347a92ec7c91005496e1708468a4b31c543095257870a193c01c8238a4ab0b84065811aa4a71ccc3c45251829605c2079c1a30c320872077c0ef001a03ca8d7c4a3235d493e248818104191e2e24a8107041d16ae39787290c8908661008218898b16ac43c87f882f31de43c4878b0e26198c322417382e6003c0bc44c3844e010c33583a10582095a05fc4c50896130a05ec0bf001602f2926c04f09c91e9e2bf8025002e17442e786950a011e9600487a70f49492e35b854e8a0b01e428247e791621f9a282c4cd0b961a5428252498cbe138a923c22907b60af4140523980ba04bc91c9040a48b193c11b5239825e01647f1812f00b6015491c5221899a488291cc4cd205a1a6491c52438b7a140a2c4c5890c25489e1f29226a4830de423450e1a1c21d8c872523f8ede1d94879523d86e20fa291dc14b037d2106452884089ff133427f5239a44a486428290450a4e172c8218763209948de265822700a2009a91ac5770c2548ce2919222a4630b8418b47d7916a1f5a44fc8b3113d48be6528ca30c2548b6914888ea45719b402884e690cb22044325229916a2002913c7130ead13fe2df852709fd489629492238d164862910c5bf0a4e140a90fc14b009a0ea40ba48098b7a1d5a3d7c7af1011034610280d0a43b033408e521b899a13fa90cc4cd0a01485e34892158d320d0a907c4cd241d484e11f8026a4231b941a3520f8d321402906c2290505482e0a581b8a41305940b48026a40f0b841a35205899a1412901c4cd0d321412900c2290d320a0a431c8630f9322b43e451ff88fa13023ecc8a50fb122664568898a3fb1c4c39a51fb8daa1b645b851f98ef21e2a8fbc8b510c121d634c8280800f001c00086510d86136444c88ad10c51ece3d98874903722dc40d487d910621f243cc7b110f147d64328881100d47ce23d91d490ff218445a887ea3e320d445887eea3df068c0fe51ed90c222d444751eb8402081408e48b9917222ec41851e985c20d0a8f3c62b0ea547968f287690ed641528f2d0570eda41e28f1d05d20fa1dbc84251e18d1e1d4a8efc47b0975477621884baa3b710b48c751d987e211741a551d7845608b423451d1a3a212ba8eac2e10639474e0d481f6a3a312d43c951cf8ef2120c370878ca39b1d7c3ae9078a39701a405c800d023947263b19042a38f1ecc3e981348fdb214c3eac8b70fd91ed63da87d4a38b10dc81e51c3847a11fc18b51c18232086a8dfc151043146f64298833916e20ca8ddc4cf09a2184a8dcc369072146de1b891b585c211fc23451b3885207f28d8c16b03fd46be10081a1043146b633484e8a3571ffc442c8b31015048e07d8f6e8243048400a812290b7231425687b78f6e216a3d1c7a3110a18a28d4c429013e06940fe51a78f26469619c91a39182208e4548822903f22ec40f51a18296009a8cfc201043546762bb8598a337083c8ccc8510feb22ec3fa5197841e465646187fd91061ff28c9c8bb11714646215918f88f212ea8c6c47f0631462e25884b5917222ec42844b38f6a1fca21fc4b5087e12ca8c4c0b303fd461e35d84630c25) (ReplayFast.packedGroup 6 0x4ed68fb84d8a75319dc27a539180be0c9c33c8264a7031934352535da60a4c5a9a7c66509cd4d0e3ce80bea65f128c989c617233d4c3e98790b1051e428a987c2970552426a97cc69304fd4bd63ec8008a5c71a6428152ab8d16140a946c1cb268549f68dd9390a4a71a5c955524580b64b8a91fc2952519479633c927ca3c719249d451c18cfa4c3a8c3c067269d438691f90e091771df48c348b7a3ca478a45ac4cb277922ce02b93809163016c98948a989964be2445c067265d222626492f49107019c9ae4881843e4912439c77924a508d610f82348477087c11d4233843e08ca11cc21f0471135626384d489af131c26b44dd898e1372134c22104d10986110826089ef132427b426584420992131c22104c521be25291c089f3132427c484f8a2a4ed23f4c8830fd11eb642787ac905f213c41747c1909e1f023d5c8810f55212e440886e8fc322043f040c591520312424c8a910e5205e45488168fa722a43e94835916220d23d4c8b70f5120de45d88368f8f22d43e347a191661e82314c88b0c51211e44486288893212c2244845908e11223e1c84908911ea64228448818b1f0c06240098f5200223d0c7a100111eae3d580088f5b1eb400453bf8d2213f29b0c06126c14b760f992dca62f019c98b43ef899a0fba994c51126510ed626683b4a597089c965528584524a12952c77b254908de3298236a5131344944529780ce4a5a779c0391de503ce10080f2a497133c92552578546495a926c4cb2499477e24e91de89ff01e427f524989964922910c0792441055610181548e3f1dec38f42ed84560bb213fc22904fd09f6114827c8a9f133c2a74259844e096212bc22704ad094e113825284ab089c12a427b845209ea272c4cb09c913ae26584ea8d771df435d47898ef21e223c3c7790f0d1e163bc87848a071334281437b845a0dea2c0c4d10b0109461138250842f080410b421d8402087210ac20104291e363bc878c89cf132c27344e38996138a9b8c69526e1491e03b9246a40301ec900522b899648aa9dec55909cd4eee22e845707d14dd62bb85cc86430664013431b8636113c19052e18a4a4862452c06304424dd445292e0a773145426d53b78d2a48629dac03b09b54ece0b7801d01d149f6149927ca76301bc9d7c69124314eb629784cd0b7a0fba996c665265946de25091b68fe71fcc224888310954eae03682bb264520564278814a7530aa4352533d852e4cf29d3c3d508d14e96321863b0ea14c06347930123c14e8e3478750a4fb0884194927ca4f749ec35253a1837e007408f539f819a047a9cec0b52737003408f53998f4a21aa9cbc22907ba1a5c13e532384524c8a96bc69525ad4e561be816089b7131c32684daa7271fb4255538589924e129c8d2590c2605442c0538f829e184a133c22104cd4cf6110867926794e362408468a7170f7c3aa530f84424d84199930ea71304a4048428380ee08a41f28282a63f198c98f538384524e0a9c3c02d03aa024a9c2c5a309ed1956110865490eb08a41ee8874a7070f6c43a53818cf24c4a9bfc64d0ce61a929bec12f01211a0e38986690d054c8e34b9322a6f71a5c3a85379809e4942449c7c111261a929bbc8930f814dd60a381cb03294d9e0f69366a6574a2c04645c98b924caa9b9c8150c52213c44545878b0e184a9b8c4cd00f2172c28152df80c64b7a9b7c68b0a0313340378500915b1abc3774897916a225a3e5c8b30f95228e45688a2a6db0c043289338a6d7202c1b1436584420d929b4c1ef26cf010405d48a78dde205442788a6a62b197c98a53658602036298ac58f2629210e45d884308914d8e34486ad0c5e1d4a989c22105224c4a9a7c5a3269d4d8633e856109e94d3e264934ea6bf12041d5534f852a1a149a7935d87764c5a9adc1ef26b3010405b53578e261d4a9aac4cd0d1614c42805353845221d29a8c1e101754cee033933a89d3132c274534fa60a13da9a6c4f50f9f042c3e7886c904f11741a0436584ca0d94405c82710154d2e2278340a6931ab43178750a68f126c1f3844d09754d1634682bf253b14f494e53438076051c26d81952683217c3edc8b30fb54cfe1ef81bea67b0eec133532d8996012c996533ba61a4c1404bc221012d4ce635786c2a66f031c093811ea66b051c0ca53338c7218ec01353318646047a997c4c907964bd498b9305a60a21ba996c55d09cd15562aa8612a657170c3095243899a1a242969242a653017498653278e2e11a21f0c3e107c611a2443c8b5110e18a2140c22905014c963458523253b197c35646838b260e8c39d40978d064a7204ac0950002025a991c3dd05014c86263803109b548ee0f1923aa62b132c98a531f8e261dfc39a527f85d211a2430d27f10c14c7601885d4a637088434183cb04cd4c663898750a62b013c98a531784421a1413352478d1a491a98ac53909d14a3611081cd07764a3404a5313864e0992988c32302494c3e437930504c94c3626486810b4213da985c59f0ea94c26005801b0cd21634274486990d2073445987b901254c1e8fb886aa60b220440953038d1e1d6c980c63d0de916ee2dd85b50c254bfe933888c8cab0ca413245d5898e195426d45d38ba618042ea520f80f6483a97ec5e925f715dc2e852f98e2619a4322526b8cd2163493551ad899646b297bc3cb25d5)) (q (ReplayFast.packedGroup 6 0x10441c9556f8cce0952ab6c49d23b555ae3cd91f8909b1d141b4884d0f2155a613682770871559e38c8580aacb0bc41c6520b87b601dc90547758eea53ec3c855638f2a55868ca8210a42303d4908555f8cce094aaaec7fd1049556e223838eaab309ac1a155578f3202faaaac42d017d554e13b92beaaa31b4c3658644aa9f1234a96554d891a1e42aa5c409115d501624d9404aa93109425d5547893254b2a97c4832a5d551607080db004d550e33284e8aa831cfc0bd83ecaa7f096c1e6553d8922063c3a38211079e54ee41d87f8aa7319a4273553780e60d1aa9ac57b02a954ce14590daaa63050418e552f8f2e5432a96c7430f2154ae0838210aa530c5ca93c66704ad549611e95230efe0c62a91c23d0759548623d94f8aa3f15dc2e7551d84ba0f32a8dc3690e8a0974a8cc3cd107622fca784bb78e861d145db55178c2a17ac30f551582d60ebaa89c073004d544604f82d2aa1f0c941e6550d8dae47e2a71c2c129c5542e36c80e5063954263a283ceaa0f185c8d7550588fa53e2a76c4a529d9465e24c91970f21540e34a84fcaa031bb43c954ff81a60c6aa7ec77529f71ec445f54f9893a1302a7bc49d068d16b627785aca9eb1d2c3c854f38e8a06141e754f1892653be3a28790a9cf1854a7354ed822a4c4aa75c5f10c3d53a621880bea9cf179430f54e5822a0d1aa71c04301755386056814290fb21f446154df8d2a1402a6ec66b04a5536e2a78612a9b31f543f2518f8936107c8c754d7809a0942a6ac17b0e7e0faaa69c26b068153463308252a99f01e490d54cd8936109c25f52ab8fa61fea93bc05b0a221a14049927709ed27b632c944893bb27b44f1810713b91f0e33083c78086095217dc5312555062e02b812d0119031610f84c90f761ee4914888524ce498c98b84f705f60bc41e383c103161f0c06287a4a34301c48d054cb8d0a09929c6c73b0e6a0dc49c654c9a89204bc94054c78f7e0252a62c14d06f54be603992f8a98700bc09792812935530630c8218a97f024c91c8094a97b19e4a5dc64f0d4952e603a93aea96f00b49c38861277152d68fb94b38062136a865c66d0a6622d2198c07321950cb6421883107210c2e327802f0cf2015c3dd87b92452221444082391166502c133836908e60cb4198884310320c2aa58c02d0a2e1362a57c04904a952b61c28232a90f19b4a4354ab900208e2a3bc04d28ed503632c940ca953002c12b54a78e2e0deaa52c66d00a25082a51c27f236e0a02a50c07707b60a02a4fc04d0cd60ea412b549d80961392a4dc64f28915266336805109d5525e24d91daa92b19dc289802f2927193ca4254918062024aa47c64f0ce650b4a2453898056015c9c4548d82960e7c0ba548b856a4e0aa44c5bf0a424b8aa43c05109d152164498090a90716dc2d88612900b201411c54818a3e22d2a3fc559255151f62c7924ca8f7197c29a88b4a8f30144a1153cd809e4f3245ac04b1169508e15c94228cab19fc32a547785861984a3ac39f04ad51ce03d9232a8e319fc458546b870e51aaa37c079244551b632c84d88a531a2c29454618cfe00ac0949460a8d7195c11c54698a921aeaa33c37107d551960389330900b20140b047d98fb22042a31c65f0a721ab2a30c33328bf0244a2ed28b04c9516e33086ac8a5314a41da452d8d1614b435654598d1a1ab2a2bc0772845515634c827ea8a7015c9b09277011d514603680baa89f04fc9cd80b6a4c307a4930544da3da1a92a25c0690276031c9985449806a0bf4931544780760e1411c54458a8a010c16292f0a887018c1dd8266a88316fc9e5543f8cd6095aa1ec37109420faaa1dc62b243150e623f91d4a86f06740aa543583364a82a19c293064e2be2a18c06b03ce02eaa17c66104a950b6914888f0d494b8634c92e0a85700f432c84d9070a219c3d78238a853019c3428654a84f0a7c28a94258cb2498c8fa84d8a8471a343309421850209fc12b91b704a927e6336825693d329344f4818313f1507e22b831ca83b011429b80b8a83719b412a5399828e030c0199398a83301ac0f380b4a73313249cc9384a82f010c1285415a4520fec11c541380de14c405c535580de4d52402c7d910095046022853d0171503e1f983ed07762c5aa06c03d09b1502e33c829904c9502602d8299270d4cc63428067110a4cc413252f9867e1a4c90650cb867e4be27facff50b46432aa03c4a307d54e160329384a44f1a5c9135405884e12eaa01c7130f061cdaa00c49b09791f3e030936106561f3a9ffc37107554ff61bc92a4a7f70ba432253f982aa009a862c59309d53fce8628ff2a7ef0a3c44153f5893e1302431c651018600dc18080d910c613629f9c59502e94fc68db843aa67b018c99e53ef874616529f6c49d097d4fae3489204a7d31acc45453e78e264e8a556c18509ed29ce5398b2703062ab29f2c64d23c94f8e1938264a7c3112c1f853df808a4f7632f84e6a7b71a2435653d9893e0852865c5a721953fd67fa85a11fed4f5e06480eaa6931a249a453d59722063c5bb53d3857e01b405c53d18d124c62987d30f216e427414990aaa60f4c1c27b50c58b46169486253cf8c2e085a9e6c59323594f2e037921aa55701bc95553c98a9603429e3cd431a8a184a8ecc4a123b14f1622e83f0a7871eac40953c1a702193401d93bd911e) (q (ReplayFast.packedGroup 6 0x1144231831d0d5e25046348c59180a310c32888d9189e09fc338868d18ca0aacad748d985222362634c30118672d143768b60928301340218205040648dc014828512820c044a98c25198204bc6198d5d065219fc02d836310160992619c285040a080c91b82b50572367c6e081d30ce630cc8f19377297d30ce22c845f0a0e144c28d8db91b7a480497186992442259e2de83ea92a719449b6889b10ca13724a0c2850d5e01340218205040648dc0148c59180a310c32888d9189e0ae463286732b5d23661028201065219fc02d8265101a203c40991f711461efca5886ef18c204946208561031631740e384ff188902c62288463063a18441018459040a254c46c8227045e48dc65080b1004e157c266894112ce0c04adc8c6d18b2317462795b706860ca463282c50d563014286896492cf1334308855f08c611646348e0f1b8a376c61983431ada0ca44b34c338cfa00dc14282b7057230cc6fe812f0a1a0174ae349419a461144231831d0c22081410188d9246e157c1138027016208bc4a984592b720d0c4a048d988a2118c18e88d926223534ae6494192820814100812504060814adf82292b9d56d61958125188135366a695b518d14c4646c895308a2118c18e861104061164102855f0996009c114834312ea56fc4a08d4d262231a26a6c2fd06023532adfd5bf06560c9c6b855bf8c22181c3068c891b1f0ca49174975840a080409248d992a61144231831d0c22080c22c82050402363c6288d931a6e2364181855f0996009c11483431aae250419981251915254e2288463063a18441018205040225d46c78c51016234dc18188d90abe132c01382290c7624146ab8953050a571411b8d830ffe1a14033888504ca0c8c0928955020e322a4a9c2291aae247414686ff1b15236669b83032b9902c66288d8f08a2118c18e86110406081411392371942009c2af8d7f050a133432880371b06254c06a88d92b7e26a426c80b110ce30743e095c0ab7f142c2868d8b058a3072988cc4f1882312c19382ff1281328610182052ba525d6650845108c60c74adf8203040a4c4417f83011896089c013863104aa0a1418084cd18ba081410182ff189648dc62c8c4f12ea019c3428e13180a00c4286945e92eb313c231845108b20d0462083270e0247e44ba545f840a080409291eb0646049ca2f55d384aa089c3188026a6231144231831d262218442af95ccaba3122c25755cf92a6009aae6c203040a254c4a88026ab97572c143829d1831572e69a82911829570eae1829f052634d2ae1cd4b050e35a2988c45108c60c74adf95c326220a7c14386ff1ad1570e1028203246e340a988c2050406132c013891d040224144aa923708b21bfc1668e132b42250438081071955384e09f91ea99431144231831d2b7e080c1028c691ada384c01382270c76353417e8287123a4c446e295c51bb6328440692292936570aae2d2190a4a148c166531188a2118c18e82271a9a31a417e861109a6157c4a84ca1840a080434280671941384e2288463063a56fc6b68c69040a080426584cd1b8a376c01b868500ce384c6a682fd0cb20a1c93193110ffd384e6b684cd1bb6019c34284cb1b8a00dc31882050402095412c82851c2637f41628c33025e143404887b926232214650d3e304ca4c446504e13850a35b42668ddb0996371401b850b0c9a384cae295c990ca1362ae2c0670d0a08141008813272209946508323027e046a709c4cb1b8a13346ed850b0d3a0a146b68067006e30cc168812f0742024470987bb23ee1752adfc61104060814114802709961334318855f2b7e31a46e28ddb006e57146a68255050a0adc15c8c331bfa04bc28c805d0cee571e3269484ab8b0bf44a955c38dfe37f2ae0c05d012156fe30884cb0abe56e417f8952ab7b0a7caddd42d110156e631884cd099656e41808952ab73316462e8c4b0ca2095414282b70572301463280310a3219dc9de86a4ab6f31b4634864908a2118c18e8c51040611641028c4f06860ca44a082ff1896089c91b802718b2133462e80670a1647924a0c203040a250449e8026ab6b0bfc62555b38452080c10295b3050a0aac6028043004e18c412a55b3840a080c91b8c590ce608a4ad78027099a18c462e82550a164d8415b86a518823014448803100ba1efc04895b1824e47aaad7c205040648dc62c8043009a30146218519278121ce2408872a94b1a6403d94a4ab5b0e8412955ab84d610a416855a989a213342e755a784de1a6aad2c83b10a9568e3be86b70c25568611582290681567e0d681b3004d1b2636886c90c89567639587310c89564616b80ff2b21566e2518619036a0862accc6370c561ceaacbc4a303420852acac6190346085a2b1c74309de16a42b187b310f5564e30c81a3043156461a891a7892e1bb48d34443894606c410a430d8daa157a184c30d08860c22ac7c6f9068556361358344aac309c41f646b58d6a153a867c4992ac1429674490cf05324292ac5c66b04b10d26214827105910d161a484570689562613583ecab0f09acac2d3bb0685560e08383398dda0ce2ac0c4b50f2154f61b4953ca34b1bb48d28794aaff12741a1557d8d2e09f2abdc57f02a955e623e879b299955de23e91f8aaeb11f43cd84c0897f11e421684beaae701cc13d479389321e4aab8c4730462) (ReplayFast.packedGroup 6 0x34fa91bcc4b18ba480e02e94949c1f019c8f24dfd818604ac3e7c5610f9d376e030934c9b8b0a7ca4d4daf80ba13da6aac6b3251d34ee1468d369993080c306817127de05ba634c665129d30de1ee87529843080c10085bf0375301612483169683017402d80591b06355c9c18ce292eb0a1415682a51af651d469b49538cca14cc4a7c55709cd22ee02e82a11175236614a88bb83b2024a44dc203040a4cca449c3bd160919ee32f853928b114b6400808c82b314b411b40059a16001469140b18a4e4eba003c059038e0232002c0b108a2118c18e8005000e19ec449860d008a01042cb86110abe05641808b62912b030c09580d89127001c608467b88a2118c18e80b1000a001c6088159008a344c30880450abe0104180867b0c22157c2a093af16ba331428586ff199919ee2a093af16ba19ec431cd170a16347a33dc0450082218c343867b25d9218e306859b16c519ee020804308a2117c05482c714fe0eac0ae8b4c82b300a46028045008631646a68c4b02b21bfc63241598ca20a7c44088072452219444793b918c215049d78c5d0a1619dc3524007988e0014058802908a2118c18e812f000e19ec02e81590e1a32744ba8323067e35a4148868504ca517c406850d2452370411b80511a951c3602e86490556144c33b948482b30174264812f0052030c38688631b8201440278d4b199a087c14e82370ffe201c3d087bf02b20232431c12f0a1a218a386c6490556144c33b8893271119ee014867b025e0c046eb82ab0e1a1eec406882906c60c8c44a804f198a25d464a9391031635840e381d30d26483467683db1b452256308855f1b72146450f857116b91c3632486110406181c306820523ee48a411b93c7246e36e428c84d88cf704bc30886912432147c2af83010ae2287a296c8070f7e52fa053c20504020cfc09240078dfe0016058801100261144231831d0c22181c22c845f0c1a22ec33d8343000a0a14003829d05560a9c38680a71aa238042968dae8e1b117c3068c4b18ca3154296c6610d1a4c8c46c40a78c2202c4303860d1176118c22c867b068600141428007053a0aac15380a70abe00a4008801308a20c743868d1f0c0e18344a98d3f1b3e36e4330948b2646480c29685d08e1b1c346e0865126da1434416d5c911351c3633e84c906021abc346882d1a76367c330865126da191444a894f0e1a1e8a416c68d08be18349239323105a198446cc6452b5a1c7a416c60709da18342eb8cdf1aaa169c5b240a78022004c22f860d00a2352c46c8d3a800f0014142846308b219ec1a186070c22183445d80b10022004c22f8007014e134c416829f053630bc61088d98d1a197c99186450e3e14d497640a7800e30140588d270052254c612400788c6116433d8347027e0814100846308b219ec08e8346800b118c22c867b068e0c8c0588451063a08141008005000e00a405388d9180a01140218c591a9a312c328836324c62516914882891b30c041b18829112e48a49b68237105b20b40288045182920b661280431a7d029e3088c6d186e0c04022855f15d6029c50f400588c6116433d8343068e0c8c0588029000a353446c865324c6200c415836308c61164ad88346800b118c22c867b06860d1c0588451063a18441018205040248dc2af8005000f049c08e4005809a08141019237064600a41008005000e25145a0830106c620a441688970f7e4db40468cc1038a071c0e98ce91b3e30ce1ed92e6968331642868c32928b0814101923701221eec3dc87bd23ee499c4158363060231646218651296217546308c712b66319415c868d0a7e4bb2003cc6d06022bac121826b056a2d345a883fb1b5d00161028203246e00144a28b41012a1eec3de91f70f8e20ac003936518d9001e02c805d000e0d8c1808c591886317432894b10d3248846304b4180b201741028203246e08040e28b41000e06ec0dc8c6907b633140e98da298d30164003948b18d216fc0e981d91991001e3578c45000e33a2634c6af18aa367c003c301000d2d0602c805d19a2377c67c81d3291636ba4a2c05d0a0e30cc5a089451bbd30ce283894518b92d0618083631052225c9b68db9128b1a641da48d980521844303860d1a9a312c6a8812f128a0d8c414882d112e1efc9b68d3f009e32cc46c94bf011a141c02e8b4091b3080c10081c503a6071c69d8cdf07b606e233dc8d90cf6340a5a0c3b5278d251633886990d1a350c6a5805d0c92144ca42467b9866236433d82852b960a7414f827f0d1a30ba33dc67b11b2349c6a68237100620ac4a0820504020494641467b98661144231831d016223646938d4d0c0e184430688bb0052312c6028653053a498c3ff888518d219ec627805b0ca919ee3578c4b0ca600a414e92632452223c40387bf0ffe1f6c10f801100263714632868d057a31544a28c59098e19ec3d1870d0d52191233dc67b0cfa31d462e92430a52318462081d90315251662a8c4b043e0044009845108be013c32f8c43075619141c2870d128a2d0437587a29b8b19cc35285070a32144c28d8c5918ba3184027948925c648046218c450b3e0edc6b6c059038e4cd2634c45108c60c7410282012b6a2b8a619c611016201142af845108c60c7446c8d271a9a30ca4a0c32b02560d8a46ccd270c22081410192370abe02c402680430052)))) (q (q (ReplayFast.packedGroup 6 0x14646bf48b38cfe195413284f58666322a0c3c00500ea01ec03c80552b8a01f40478d2309ea0b4437d8d3b030e364c6bf8d571916362c628851928c1061e04781871166328c64e8c8927ca3242459cb910f721efc44288911af622cca388e009af735a46b8937f1ab934ee28f845e830f023c691850708be497467f81870a3236f46ae8ce927de22cc66088130f7e001a0c3ccff24ba319467a8d692b6237040618517030d33fe64e85191921061e0c38ded0f724fbc0038ccc97234e246234b418c961a9227ac4f51b1631440028075191601ec6ab8055011e348c5a094610216364a5a0c5070a32117c6bf44f5800a116403a846300f60d04ae2807d011e042cadf945888bf155c915410babae348a047cd23050a1c1422f95d909ea2e3c002807b050a1c1422f84f5171e001469d95d900e601dc231860708b2183404782ab1bae33d464e8b41021633fc1a38e010bae38241958b909683375c2b08a9d8df63802047c70508be576414284f5171e001403980771b06322c047856112eb1bec6c944f589ea362c1528d3689eb0aac14e8d4a88bf2a74608410b8d661c14142845f0c1a57643498d3b2942023c155829d1bae32746a5805d025a199c5c7800518ca006c005802b01864a3c12b825507420bbc38f93970646042c3e687c71129023e3828d3b050a57846718d831b162d0415286771a6e13d43338b8f10e20014ae28c510f82002c015808f12ea071c65d4d3b9a760ab41558d7a9a7736a46c54b8f80922e3a67fc46308b24e5ca9b932299e3572c6ab8d370516307260accf1182a30ba678ccf11ad20a2c6a54cf185320a9469a4c1598320a3460a4ca19bae14346e04bbf835207e25c7c667062a095254ecb8f1a0e01b454e82851a16001465095b4971f2a74687828f1a152a761428a9d03e62efc5c793230e0a497a664c55b254d2e3e54e81e703e60a14303860d171e332432d8531292a0bea664cbbf171e1334a588cc8971f2efc7098b8e99db04ec0024b8f977e2a7414295db171e02bc0558ca7840a34ec0024b8f8cb6079c303860d03e6173c231845908be2e3a5dfca9d03ce07cc14280a100d201b403795db0c0e18342e7846308b2117c32d8b8f8dee4f6c1a583f1171e341c5df8c951bce377c6e98333079616945bc4bbf9a4e08046598c99194e168c1e58b790dda2efa659c3330ac24f545604b8f8c0e118c22c834b0c1a173c6788c7f19c233b467c8cff0b420cccae44a9d850a118c22c860d153a4e64034806d00de01ac1a08ce119c631fc6768293050e0c9c67a8cdf0dee1f0ca3b84c319f232cc2cd8561171d4e6654e828504060804002803f0176226c65095c319b606ec0dc83df2731570e1428cc92942337c671829f19e9328618a8ca0a733181c30685310a8a173254eca9d1a8f002c01f80049a774a9c36c80e89723169c5c84cc9ab86362c69d8d56996714f436c93de953b2a740a0800500da1c14aed4a9d929e05ec14286070c1a02f405a85070a82150c295805500d201b42e78cc90b2e580c659866704aa0c546a38ccd1bae2a746f64d47844219e41498c8b18a2361c6c19399197532ce30685970c0e05ec2e78cb32c0a2a746a3828d1bd958166eb828d1a8532ce666828d1965580e30685970c0e05ec2e78d651ac232dc54ec5a303962a72402c65707162012b00c291064e07341dd818b25160982999c669266557fe0258559254d57f62318451040a03ac0778049063157ee02380e8abf30504afbc03f017157d61018205045201ec01352818cb200f49409262abe70a2c04854b184060814a584627873e16620c3c2210f96221413282610212189c0c387a0abe3226c90c55ef824e0482af6cd4d060634daaf5c64905321a92af4c0730249579e6ef8cf91ae2571c6f955e58f16578e8cc84aeabc3362c2898d829b7b146428d8dbca8ab01eca2a55df90a612aaaeec5dd030633c2aedcd0b1a3e0a4c68355d9abb2355c1558d68abb30a4414c8d8aabaf1be469855d5a9e246549275237a46e3192ae9cdc5128b25141b15377a6ee478a576caa5020e2bb29b5c32926d61952ae7c3e7051e0eec57a52f5a5ea0582ae6cc25185d57262b08b90a30f14448c355c7839e168c93b55c5800a342c623812b025e320c0348c10ab735714adc850b0a2a374aae2cdb91b82143c6de55b9ab72375a002c0052b831c1c698494f8cca011429b894e90c7218c68955b98a1237b2a16cdc50c9e50b2650c043194156de63282fd1a9556b6ad68c58ab6b340c14d8d0eab671844303860d18ba0bf49e355b1993a0c9c6b455af9a6a0c9c64355ad85fa34faa58c2270086009a296c52d2959526e21782c8a92b4f6c2e85485835207eaa2fc09125161952995c05b26561952a2cc14314054fbe101804d073e07c40b74da9854e36a2999c53326654ee66278d711ac237f4644525d805600c462c40d9a4ba036299ad1ab0ca9378e017802b189530a628393af184a146c28c851326693096614850b18493316097802b05561844303860d278e36e46ef8dd305fa526c33289530aae013c2718803100e33142c6882b0f7e378c1b180070eba0c8c1948ced1bce0a0c6b0521588c611641028201024a48541da5383a6fe4d84648534d80ae016464c922118fd4cd66de80b11b714cce2c684e298433084674531187b60b4a921cdb92406) (q (ReplayFast.packedGroup 6 0x4a0469b95af0161029e69186fb012a1934269810b099a061c03e808f08c611641a180a71aae364c02d8b91008e012465d82cd296e361c293921509ea2be25c8cd230ab6023c10182051992009c0788127044e0bbc9408d36814f1a0cadf80a700ae02c454ec12d012102c63dc87bf110a2244a058d7a814f322454e805b23c9025608584cd030e01ecafa8047012a049c685812d014e47ac63e40a7814e01ec047812d153a19cc9e040a7899a57d4024804700f6029c5c88127011e348c2ad80b101de0bbc6208057025a52dc6c34c41a84a321a5c8ccbb025a31f204ac18702161334afa80470c9a023c69193bd012a4dfc37d8cd0812b023c08581870c9a0254576d3b50f75025632693bd0d3201ec048809500ae07549a680a726fe2a7630886070c1a1a0c9174975840234fc660864f1b9219cc352888f112248a43df9257012a001c6cf81c5186633a23e7c64d0c4319e435241899a7e33043338b8f062a09641cf82d08217042c0c38d230312049c3108cc90052023c691804b009235fc69b855b01de0bbc440880710ca136a310c1271a461844303860d025a18843e7922f1992222e00591ea8f9f19dc0478d230f9e156c95380ef0052012c02482ef1a7e193cadd47cf811e00c44ba47bda3ee136a310c08f1a46377c2ad8cc92bfe03bc01480491b720bbc6a1937f245a22020c4c187011e188411487bd03121f3c6ef8673111625d69bf89258c9a4ef2445c08f1a46080c1028db90996012c013888b00aa524a3e7c08f1a46081402e867724f202443dd87bf23ee48a444887cf124a136c6e489750aba220417780f0924b012c0248dc928da35423e7c08f1a4615849bf92030f9e012c02492428f9f156c1028925027a03aa0c4c229011e348c10182050052000c018802f12ea222c3e7892500e6009c2659243062a0622445c6110c0e183410293c7111636e24bac2051b92222c6a84925840a32444458c868f7b18840c3808f1a4608143de8cff005224923dec0730d0704f48f54621830e023c23184590686188402d86831b06364c8e087bd19152496018802f1afe34dc445c55d062a03c23dec201027a0482341c621030e349c02d808f1a46081432a936b10260bbc3df809100520622310c187011e348c1028d61240634d418a80490313156c0784187811e348c00295c5001601540c3818900e601c408587bd111618846278d6119c200ac33b80910f721efc9338891270a35ec4a98d648c43023c002818900e6042c69181870f7a222c03880552b8a19e4492925d005600b46288c5d188a18846368c431c1e48fc3258c550d0631c2492c679000a01c402a800b2b8a023c69180910f721efc4428891281624941948d8319c6571c6c38953270235fa492c00500aa023cae280910f7601cc038800b1a46579c4a994b51b91222e00280552b8a362c6328d691c0200aca2f47bd800a002c66287bd1bda375a3dec513124918866328c45189e31d4289888a8313061c0c486211bae360c0028055001657140858c5d192a023c6918ddf124a51843de93b8924b141c28c845f1b711ef61958d230cce023c9c487bd0f7e20ac448836326fe0bbc6dc825512a60ad46e9876f1b4518866918187000a015400595c5011e18842898677124a01dc4ba802b012249e43dc87bf24ce22445768c7f270a326454e8ca312a64e0a54ec07718fe1b9454e4aed800a01dc6918561153a1bec67c4a9d8cee348c9c28a9d15da1bec6f94aed8016348c4a986fb1b912a7633b808f270125d633b8513011e348c6208c4517221eec3dc91f724ce4e14630895324ba136c62c49258a26001402a808f1a4624940158c41189e470437d8c6c924b001428980552b8a023c69186110c0e183404887b9110a24946458c890caa48bc37c8caa924b144c00280552b8a023c04887b924ce2214691936112ea023c2898d2327221bec9dc47cb8d0a22c2310cd231b1632746328005001637b46fe8a9c8313061c00280552b8a023c691846308b208049488de3198a02443dd87b92452499c6e084c915da0c8c1a0827700ee09b43e58d8b1a96319464e8cf5043e532417e80c30f4a1884552818909ed1f2e26495c5000a01540478de301221ee43e592670cee13dc6f38c871896337c06181090312063c49287a09bcf571404792029b83375c6c195b31102350a576c00515da571402a808f1bc6348c0c38cc501221ee49338dc10216480c6f34dc1800a01f4166827500ee571402a808f1bc6348c0c38cc501221ee493387bb245200646c58d4b18ca327467a89ed299237f44448dc10cae380470493e91c093316002800b2bc237b42838dd718ba146428d86fb19892bb66f19291030e001400595c5011e348c100810b19fe48dc6f695b3192a2bb45714ded8a2614442868ded12a6370291bc08f2b8a061c6f1810b0c22181c03e800500aa183404887b924ce516491b8de7278d48deae28de319fe4a4400280552b8a080491b94c305fa2bb464e4de7990e4d846a84cffabc2360c6458d8b1b2619cc2b09278830f01f4002807b030e0b3422c807508c60d0402a800b011e348c37d8c6919fe35a469a8d57189e379c6ae4c698a3e31a267fc00500aa33fc6c98e011aa231b46e48de78a32530a67fcde32522001402a95c51166204c3df809119fe0ccc5718da92b5a1464adb4da99b16) (ReplayFast.packedGroup 6 0x4b12913c489244d4a062458dd2a4f701cc991525f80e60a0292ec7ed087d490e5c18b2106aa3dbc5908b83176a55cc91fc25d06aa40b291bd53b07a148be11e82cca45b495495e91c2a44f121c5bd521586ea11a2905c0fb041d480e7bc8f810ec63dda6d4cda9076547fe44c8802a3832c0459a878b156143168628b9301fa2b0a862c0fb01fe2b5a7c5c219233e38fe038811e90bb01a442e44eb809613aa71ec35f06ae2c02709c25d21bd382612e8e059cd240b4700c06d04f50cde22383369be7137c2f9859c9bdb34c48db4395872a11a26f3c41920c1378e13580b305a1377e17294689baf122c1074dd381fa083a6e4c23d18860eaa6e0c47f047a310c1d94dbd9b161c2a6dcc2e1231936a622e831e861308bc1844da3816629ca6cfc47f0496364e17083189b171bc437986449b0f0a74a6443d38a160f4a6c1c291265535fe02d96009af719e4af548d980b6236245dc5111175056601a81589ae30a7ca614d698a2a52da6b2c03d284d309615c9456824b195c0924349813e0d22003c02d000d06260c48c249ac300aca5f4d5d88fe548a6abc51b2811354601c94ac9a970a7ca474d43854a480a69fc03b09b134d602f93e29a4f124ca7a4a2f80de28ba68dc0672995345e0348e129a27145c98e4cff8076175267cc1e3241533d62e0922699db01e4a444ce985264e42671c4cd25ad22260328888949b127c98948ad8ac219f419588ac90df0804437439b8cce29320a6c39b029927d633489f499c31334afa4cdf80a2506a668c47d2ad51f0e16287c2999314f49ef4cc580f64b8a660c051259532ee3bc85570aa24a1c8fc4cab893e564a653d55b0609328e30b94ea993b48ac9968316993312643c84c95890205ac39983ae992309ac95f4c8b891a1d0cac08c7c99131a542e18502990f31fc322877b06ea46d263fc26f0de647a263ec419087d31d66318c610c251316262820c98e3112c18c4c6d841e4aac09b4c69818600cc97a4c5d8306083262ac0f5041d313e3cc91fe98971284a694c458342128c1f34c4388ba1134620c23d063130a61a18347018e544a610c6d906392e4603992b495db1b848fc4a73847a0b4a1dcc487069e0b5c255844907720cd2526c049062a0962222c6631aa90f4e018864d07a62bb404943d38cee00c432685df260e13621e8c3d3088a0f420a6c14d294d28c602d940a945f14acafc4a11a3ee50324fac04f218927a629e936e93c701ac0a581e1037d22ce45989e305560a647c349e39f2a0a447c548b39c7e39041498e4a916338fc1438e3c8fb717842ef8be8814f080c10280a689f316f43aa430b988e04a464141898a2614646dc4125871608e2085d27b04c9028e0388124812b193428a91e4811f02540478c10813b10c4164408f8146023c04dc06919d9023e6918189011e0274037894f013502766a3809c8137344c68d85091a2d023e0518d470312023c691809b013b22c4002409b88c6181c22c860d040201bc04e806d00d6026c04c83410b9e2be453984f88147348c6a38ca70216351c0c4808f1a46181c306806f00da028c050806900d6173c185845908c60d041008a0313be27c4508818309f3278c671410b8312348c303860d0fb60014ae2806f00d6173c08584f91b06338c6c388b30b46293227cc08f03121f6c00295c508b201b42318069068213e4085806f0c0e183403585cf1a46080445989e31416027c4f449e399c20c9c63f48b3929e56e227cc06f0c0e183403585cf040228ac5018a3113ea027caee89e282171f6c002806f0c0e18340c4806b0b9e1164036846300d20d04ae2808f1a461bdc08595bf11660b14501410b88b201b42318069068201bc6c18d57021613e2459c00500de01a422c806d08c60d04ae295bf116628ac5188a2f09de56ca3edcd231a8e33220c4c7db031201bc2978d472be125d60c08cda90c702dc05c81f30595062604a8c111a8e2e444ba81891a46118c22c894f11620c2c002806d00d20d0461088631a1530860348c8290c701b44318d0728660c9c04d8a2a9723062468f4ac180ce47024bac5410fb522ceae2846308a2285c50182c5062d22c60a08cc88fb702546084683807a196493144f99b06019c6c9820100d201ac64588b319c61584199881315822bf4425809f09f2060c54144f58db203aa185c1271992571204ac0950313348c3818d30830f006c94c410b8cfa1a146b840b18cb2511a04ac07d011e348c2318459030e0254283932d1b52347c28985191b7a156c6dc80b1001600a402380491852330469f8dc9242a0d1c3278c9100ae04b4085808d26561eec3dc8d5d24521f6c34c92e3240208e4910859f076e056c0ca8ce8821707140e38c20816313340478d23040a57d466480f11aba04f417783150cf2324469f88b1005e46ac44040a7844e012401340959a3e061c03e8d230216133404a8029006200bc01695f50616062204acd230df6061c0858095014e133404780b12bea012c02380491afe25d4093812d23d63242058c18702160254053808f1a460c2c6ae868300b635fc648812d01620242185c665290102c66bf95bf0161029e691855b01a6023c102800b00aa01ec03a80f1254e0c540938c691a7e02446ae830b192102560858187011e348c10284d3012a029c005805500ea156c37d8cc901e2049c17783150122))) (q (ReplayFast.packedGroup 6 0x120436b814885db0e8418c40f9a80e03e4176835d25224b5c5b3842f12b2256c24091fb0f1a1ccc39587311b160dbc1b884a1192209acac681a107d203d455c873f232d0dbe238848d16a61004184d5f5095d0bb624682ed07e6108ca69885123260c24a778bba8613501c17683f308461234a6988512326120436a878d0e6657c2176c0f9280e0bb41b78471091a12c4184885286df11c4240848d0daa1e3439984b110a2464caf884a106e2123424084b110a2464c36a878d0e660dbc648826b03420fa456d85b98e7e32621b7c48106e212c442987d52b5e0eac25088510fea1b543c687310e561de412a8cdf00260124186861108d24b2c16a8279281631149dc42ed81f211c4a03848d0962214c17683098faa11c4ad7830885db03e4238848d0962501c24086d50f1a1ccc395836f0d420dc4429881b0faa21443fa84810ef256bcab983ab24162b6c0d08c45094609cc15b83eb03f61d442d985b904020bb2350c4810daa1e343998471091a57d4258436f81f211c4a03836f06e21234258885110a61f5424086d50f1a1cc4ab595af0756095420b804300923a7c7988567011203545af436f89021b543c68733091a4f7cadb885110a6464c3ea881b08e21b1c5e1957304ba435c3a2957d220103e6a03848101f20d7c1b7842f1c7a0b8436b83190742473c597436f81f2501c2408779024e0dbc57695232a2637b4a23436f86be049c1b79513165d0dbe36b83570902473c1b7823d1886572c18c83ab2a4a039c06f822b05ca058c4b7959d004e1a9ca88436fa39e1ccc0c9c35f166d03e6362940709021b5c95380f905c205269e3831881f31b5c211842f07e6120424681c52c0610fc42888550fea464c41b87b117762cbc5c68d270e8a09749f7920b2a3a1e3c1e880f906ce08940a4836f0dd21bac0c987dd29920ecc39087730d4226e444354c989024f1e1d0878ca54f501c3628423239e1ccc1f99600a3831d145e146c7a9de2c62362c6c502ce501c2408779024e1b5c36382e1207a0c64a1c83a9047a473c9ef92a7236d1b1ea0386d70d8a055c24693c7280e1b14b0286d723821b1ca64553bab3a1e32a64c48d087e21443fa837109021de45c6920b29921cac398953b15a95326240878ca383501c362960506e212043bc848d239e1cac398953b299211c425888510fea4702b02c6d702ae1234b0193c7ab96034c23893c7040d4e4e9c98206ac074f7c0b59601891a10fcafac851232657c6a778bc28d8b57c4a2f9407090257c41b883ab047a0ebc398872b0ef254ec36246c7882e2cba362c127218a509a311c6c70c461b128e0c417238157c6a0384812be208f41d58c438dae310a197c32f0f1d57c6a0395f11776473c3998bc2abe34f7caf5c43f2bcf21448c995e1891a53ba9f7c851091a4fbc59755dd834607e2a05c0d510a2214c42187d510360d9cad7940b0609575e39f86e50f29572e11e831aa80f11c4246940716e20d74258885110a6464c3ea952d2b5e300c60087910bd21d145e3946188462efaa03c79f1a6211c4a038b9b2b9251845e355c9891a1004ae1c7452b7f5604257540788e212341ab84b110a21fd48c9920b2a5a2b8460181a30f221cfc3a28bc706e2108ca0355bb8db20c6aadbc43f096210042378b52ab6b0eac234822f05aa0c12a92c2e109025492ad9c0d51dfd56c612183aa8613206c2408bf116ce1ccc06a8308ab5f055c0b582072b5b03545b6557389022d2406a8207172e055c39983098f1a0ec435e8308aad72c0457882d710862cdc1b38c94aab709ac622553b8402068462284a308d20fac34b82e5030e09faa9bc0b30ae9310623f8bf7167e1b646205523824e0d5c71e9291173611fca659513890208f436b94f5a55a310ca6ac1670755534e23884aaa9971b548fc54c9824e4feaa61c6d9063152fe59f825d173552de3cf904ea96b17a42ce53ef8e8a4fbaa58c0f5026952b658080fb1561529e034807103ed52860f58218a92b0b9c2345493a9e22d4aa47d20f0ba5522664c94d5041951c6ac6834305ce0472a36c22f076148463c99211041d517e686945ea8c334cc8db545f9a1646daa2cc77d05ca11a297ac7f5103e4bd442147b5ab222b5a09bc7b5026d0c860cf8320a8af01a405c5447a7be41828e3c47f08d20eac12492a08ff7471c3fd5433833254d2a13c1211edd4fbe41b881f04ba0ff49f7432f888e0cbc1e651b584060dcc8da536f82324dbaa12c24902ce0ec27c6cf8d2ae6435aa0dc0fd17a1502e11783aaa81303ec24a820e8fe320743f8428385060b3a9fdc121218a3dc29f7d51d088e0cd29f4c24925514f968cf80c71f154d366cf934c9b471aac6d153e38832100454753df882e100458c53d588ba0d0a9e3c7ed09614ef68cc84b09bc71aac6f153b995724a045b553b5882e106453c53998912122c561539788322a129c8c04702e14e2612e83fd21ad4e0e22e844f08c64b2a9b7c117004d4d860b18026a37f08648df81be8fd31fa442c534d85c211fc8f4834728720c6411480c700e657f411e8249284246d431c932b86e6009a983c47f236a475c1ba8644a5eb0cd41e0820a85db11a41768612a5c709b408c8344a5af0d7c1ae8af08f6b1ed442c454b8686497c1a342ed8a92152c17652cba3ae4fec23452998916121c564529186ae0d745a452878092) (q (ReplayFast.packedGroup 6 0x364c176885d0842489c1f98c410e660c26238830890bb31040a492ad024e2174399823d08fe310cae583ab0632039c9c8822b05ca009400b959d0d4e0b4c9dac567016d4ab6620873317e1490e3f684ae85db310439982ed17a5221e02392ac90bb05246208127085e21748e7951290bb310436b8149047a11fc4438d9305da03e44ce89a1029210bc11e8c4108fe310cae583ab0632039c0b1845705ca4a8442e82752b39221e0a48127085e08f423f94f4847753640ef41498476490c44382ed18821de40a486bd011e4fc20a4c23b05c20524443423b98821b5c11d534dac1600fca5f423b988211fc3c682ed1c7a221c82382ef06fa0e8c1d08fb9203e00e4329823b1006226482382ef0c454c1e3998bd2a487310436b82ed01f2221c21190b105c205260a48c40a347506c56750b1970658949214ded9bda42c4a998ea69bdb58a414c82a5213530166f6962b1641221e1768c410ef2049c44391a3260e30149a691b728be343c60882a7276a2c829a6c127110e468c9838c0505da31043bc95111bda40f4687835f0dae586c53c93ef0ace4d32a88cb21152658045da4c0585c23014a13c06900da0d02983d1a3110e0bb4620877901f226844ce942705da03e44ce89a11882221c3bc91a3024e54448e786d7269a50e4afe9306aa230bb4a888c40a347221c22a84a5094258bc8d18ded207a0d7cb0a51a385da049c5908a93176a468c5675511aa222c82b17c45505da310407c8c9517a554465da872b080a1d1481e905f0ea61a2434b9057052640baa13c3712a2238160d29552910f0bb471e88871c0a40f407c93b4873311741cc8318910f0bb471e903d110e48fe9da8b2108362a4a443c2ed1c7a40f444384a3024e03e45c18acf01f6509a443c88701f237b2443ce3d16422e0c5da8887247d38f671e8b2106aa2e0a0a4c47f029158b675590df051642d2b14ce7f051a3a3a176c2ed189e3102176d6291882115c25b86d708fe0bb43c3562b880a106c5475629aaae3102b13c49906e20fa4b0b92db8e7e05ec96d541b8e8a506c8cb51a3810a06042018fe5234639aab09d6130ff14a9e12d8b8316420d549534f7d8dda3df2b12c0ff17a1588e07d8c6cac432dec56195d51509587e38180be9d1b3b5414f8e8c980b11fcb058c04ac3b1d0c5e254478932511ab0dc939126a4c1a74ece9d1d560a4c76a4c05980a02d2b0cc7010981585e1b883e6ac2b2ac453c95d51631584e3f381dc89eb13d418b5611843201c48cf560fa05a39a480f8fb920860a2c0ea8a78ac1b40b47b783332091582e01f80b48677125c19d5609ac0e308c1548c30ac0f307c6be82ad1b1952b63538644a4ab495495e831ca86b2c64a568ab1280f1d148cb51c788ba0c5a702c85d08fe12ec5c189a1024e2c841aa8d0d207a342c443837108d238141f5869704fe01cc2218f6f01f62b3a702d03d110e0dc403b827f0d1a411415182ad203e39a412494352345221e12d827d1c0a1a34156904490bb11fc25d8b83133a26848e3823d05920b2c42e8bb506e20fa41f38d5d07561a24443806b0e26197402080270c8a0814a2c485d88fe12ec5c191c7047a0b2c164812710ba2a4c203903d205e0c9c1948f7120b61bdc35580692b9648b601f80b690bb11fc25d8b83238e08f416582c91342049c054809f01662f2c42e8acf245a03ec7b78f6d1ee20ca41dd8f7d1ece1bdc443940690bb2e0c093959317ae0bec5e880ff09de3dd4382885ca38f11fc25d89a1024e2c841aa923f1a1a40f4685902d176a0a541b883e71cd201ac8d1819b238d4e7693d941900d60034007939d037d5816234860f01a1580e34b807304fd580604284031cd557c603495b5016956de3448752ab6b003408d5573a5ce01ac05a556baad60a8414a901caad7399c1448e64a78f125ca96539d8c323e2a93dc21500d24e728d1c47f00d649ec05a433b8dda0cec8d18794a54f2f4419d91a32a0149ee12492a6a46f01ac0df4f8d880e2a4a620cc4117b23e34216842b083e2a8c59f8085246e1274ab55237aae631045ec8f8d085a107c5e38aa307e649ec57081810922511c927874504b648da93dd57305c231045ec8f8d085a10ac20f8bc715460fcc4ed89d708fe080498383432566124c3a2825b26a649ec3c888bf10760f449e383cd02f6300c1b3861908d2182c2eb55af807e0c5aab9cc4117b23e34216842b083e2cfc55180852ad72e6c3c783551c09544609391b7236a081404795c5004e1af407395fc9f1b3e34620918f17b1471e23f8469238e059c9504f8daa2255ac5708c4117b2477c7c6544785c20d048f480f50dca511c1074f8d978e2cfc5cd878f01f60d542028f8caad731045ec847f2a4b127c25d552380da0a02983cd9f0de21bcc9838d8aaa2331045ec918f2a222b84a918bc6a60f1dec98355238e8a465c07e8bfcaa2331045ec849f2321532679a8ea502523e4aa5fc01501d5511e8ca8792988312a46204d9f8da6367a19dc6ed0675502e0c083cea80f4a8418c53df810e17840ef433b81fe0cea620d4b706be4f7c1708c40a7df049c6f68b29017a021c73553dfa96e0d5c5cd53c7830a1d2c1e853b981fa31b2953c041075537b66f6841507fe2c626f6ca8f07fa29e2443c37302960eaa3c7d4bf178d1b1e3cf90608d8b2ae49058b488d4311bcada436f85c2) (ReplayFast.packedGroup 6 0x34c3508309094a310c24087790402475c41b87330e561cc45e98d8b2c8e10fc42b87d32bf610ec1cb94b1259557eeb24964d1f1a40f29cec7452c390c2618484bf2c9a57ec0a48e091dfe4e745e6565181aa2d629cec35d2739593e5678a9303022ed2afdc149024e03bc184c4bf2c9a3e346218481106e1cccafd929906115446a888850abf757ecb26cc430d42592e24e8c4e897f0524b2484bf01f22d6406a964b085e3c040a48b5901aa5934787876b1e121c24789564da60e310ab25c14916b20354b128efeac93052409380ef097e03e4afdcc4309024c1c41b44bf98861a8424e8799097d5256a4a95faa96309bca588344ac8f0d74aae4f5d885e3d72b13ca69010a2ac248bd627122d57eeafd8886ac8b0d1c1a180732545590e00a800b01d959063aa913aac7f008400980e8ac6f31f4074820508d1535612194d4ac671264106545f89021ccc3c653e58932083a621c14916e2310cb1b8bd89887517c0a4842d085658149f28c431cd158c62af86090b35517eb18945e9f1b3e34b19563da86a010c1d5563ba47e40f2b1cd627159d58de1ae94b6a7c752244284f8da7c63e32b1ac12701de38247805633a7c62ed2b18c6a12c5f11e494d562b890e12aaae1c48d2b8553c625a94f0ac532a4c1ae8a80ac4b4b5cb018b58ac431b9407a8344ac37179c2bb961589be165ab02cb7106b62cfaaa9c02726de0b9cb0241b18362554ab01c35b164157c603b8344a347468c5da55b18e8a03f48cb555b845608a41a1547184d651c2a7ac2772aa601c41a24f31a1fa42ac1818f30a97f0474ad05435875651b412a539d95022ae4aea8b52a54f09bc1a2527f8e961e5293dc77d24fd489e2bb85e709be165290ac1b10356009a858c6c500ee0d027aec3712ab53cf679e8f410ed63d7279ec7610eba3cf273ec77b242931f622e82e701d2011cad846c5868e0d0434982808d4331f424081490d424a9c3628eff1c1220dc36a83a10e66411c80f8303297d1b1635086c5024e05242108c7d0846120495380ef272e20dc7348733166e021454f4c7d82921a8495386c5083e52da621c127272e39f477f45ff8bfe410a5a4c00b023d1ed624081492996382478946c58d421ed485886c5090205249538c431dfe382441b86d507424c1c823901f060631f45a44c4382921a843da86c509020fcc09380ef106e1ccc983922706111ed636287990d4210ac21686c50902052495388730f6a310cad9927a98872e5c3da8c429c1303545b34c43824e13047348eff093e310c07d95f11edd1ed609394cb01dd1b160a486a1254e52dc3da81490d424a9c216842b0d8a3bfc70480d524f5382624f8127273a39a2362c1491c12035436247b582921a8495387b5296d4f96a898aa2a72f582c01f801501d149ee5408e13810a2bc23dac12701a61ed470986a10856127c93d8149254e39a49cb8a8f010a2c629cbc0d30f6a127c0a486a1254e049c9f286190eaa41343a38c02a4f749ec035960a8f6b052435092a71c1242c45ec87b516e142c635080f9085e42c2704c1490d424a9c216842b2c4250d49cb808529ea382456452a790ba10ac94846c58d8a2d22709c6a1029210b407c842f08464a445c18bb516421e7c24b92a71c2558063a2905e90fb21f42d455cb8afe184a63ecc7d150155763998b6caa6711bc25843358fea207c105833502f6096c1f354af8ff21f9c0ed5259875e51b492c8734937726dc4dd8026910f51b4a5783aa8f6b4e6423784b110a21fd4a9988870f6954ce5618a85249e2deaa44c4990fea464ca4446c5892e1b12a36c3ab0cd60eba63ec48d16d631f425a9500a5234a44a368b82aa4b230c3ca5513810a2cfaa7ac0fb092e221ca1a87d1010a04c29cbca8f14d21d14748c0fb232d2a6e24c8dd28fe34aac09846a1a9ea1a847489397029251b424088370fe22a6aa36c35706a22d629cbd4f502922e0c07c9291272e40f241bc6d50f191fc623b80d505ae51b441b87f0aa23464c64c54f58d423a4424094d98f321e22748c6a1029239f47489291173605245b882d728da207c19c8bfc9d233a445ec54d380e206e2a36c4770fd62064103946d06091fc623b83ad075e08bc0ab87f0906f0d9c24b8842865f123c8c98837065e210aa49c2d706091fc63f88206a8db055ca3653f180d202d295ec61904392a6e0a48b668d43524c39984810ef24fc40a48127172e52fc06a835129b22a6c5e9848929ea0dc4a8894d31a1e3c047b892bd10a64b14251881b008e1a82a88cbd308322a7a54dcb9706a203ec07f8bd109122b6ca7a959b1536322c5fd54f5a7c60c22a6cc73301f22f4aa5fc14916d94af67808f71257a002c9625493a7e2517ea2f8aa317b21e7c6f3545f81f22f6219cc49701fe0ce2a0dc619036a08729f8ce910e6611e43cc94cb17e13a4623c95251d21482e25988c29d232e6c24b90c527e2126ca0d835105ae2b84b13920b04b63a42a0dc14916e14fc65e390c5280e2b823f8c7f106091b1636287fd1186524a9f7c49f23b5436e15190daa7231d2c78852adac060faa748d55d066939f606a8b709b833a4473e82a31d2d310e06a8ab89883182c2cb48878fea482a42ec85d06a20d54578485d96020d6c5a442ed883223f20a4cc410dae049c0a482ed1882473c11e847f1b82221cae542ed98821b5c23f8149047a))))) (q (q (q (ReplayFast.packedGroup 6 0x3a16742829921415b1e8638ec7051643b26d4c47f0096013c6d456c588ba113c1d956c38a064cae31b8580a06f01c40399616954b0d745524a298512407a50bca1714512d0e8eb932b08d12bde1958327206d28a651496c32d8a2ba2514cb4315ee0d6c51450f186560c9c8784a17ad8e285a88cc3332231526e31b862b0e693cd611e949a956b3cd418190ae9557031c01f80ec93ef2aac55a835b13ed5b361498d1aad9700ac097870cad93123ca8e56c5869a0d445044a17ad8a285c1ac8a02ad8f0d741ab835f15c5279620089e48a3b021c28e4137826e10fa51dc40714755b161a7835314015b0e1aa834d14395b0600b800b02ed216e246885b2a59546e1fb951aa817502c1b4969b1071060e2ef8183295e3172b4bc7212d2d5afe1b4969a87ab11a41ea8340ad7b09cc16841dd880e0772b48c66b0e6d2006049880124c556d603495b5016d0e5e1cb8b19161a0fd4590563bac765a445d056bb9dfe39a40948f6ead7300fc9544b49801a2d22b5bc00d00160472957c043016949fe249874b24fe4abca8e56b584622c82223d3d1088d5ace13d8e0100ee07d2958c19b25615ac621380bead5f063c0af56ad834e01a40fe56ab8532437aa9fc4752a7d5aa6249927ea59312849645631a9ba557c9688cc129ae58c2b53c23120555a96a6e955f0f0d5a8e00b8174ad2312a4b4856a188da11bc5a7569f84424dcc1315643ac8648b2934c69524d15a66b4c924ead3b10c4aab56998ff220ecb4c569b85ae11cc3d456998e8a502e1b483f928155a5e0ab8390ad2b11cca9f52db894209ac24c8c9125b60fa21c1c81b0f520e0c1834aed89062bb2b49c48b2bc6374ab48d63b08322a2aad2c369090e310cad283cca97f007c00c94bead1f17cc8c4568d890611a2b45c26b08523112b44c24106351cc60698730ad0f090416554ad8d5252b2b42c01f0032046ab41c01d002e047ab40c815113959fe1fc83ce8703057423a8381071959f63f69650acf71b5c0d88786ac9f2a4cb27815d1fca59ec7dd55adacfa56b45d0567d881a0fec5da567ba5ce1cf2b3cc37907d159de13584a1288d59d61b4838eace709ac25091e8a3a312348e856718a5602dab37d5930ea959b67c1812d1cf559ae00e800f01d559a600e80ea93f31fd48c989f8accf0fe41c6566588da5942aa4c49b2a91598e1b4832eacc3068410086190aee4bf43a786130a9216aab2fc23f01520b4ab2ec22704520b2ab2dc03f01d5477624f91dcacb306140af565786ee0faab2ac49f2ca711ec260432f8e8a0cba9c8d39110a1594624694b0ac9b1b543c2564990a2464ca96553f8e8a54fa9e1c4c92785591e30c92fcac7f113cb2244478596111c168563b881a104c549563982ba081aa9fc49307f60da464c9197109a22fc07a82d5107654fc1a0563780920962b14c2d504b60d028f8d1f1040d589e24d84250979587639187250c51583e3458644a4231c8490855fb889a0faaad6c401173d506e251941aab0b1c4cacc8752908b127c6274381906a2112182c38106094f0e03393c31a355576250826b084a55743fe88c319321e4c39f86e52b095576212849927ca083407a817b29eb53d46255553868610a4a7ac45d192117e638d85f8a963103425753b3808e4eca958c37719211fce3f982068f5b0d0c22784ba888f010cac5437f888e0dfc182415f89261d2c9588d2682b7056c0af87ac88930bc422452adab2e06849568c44a60f199c983549584ee0d02a44c37708d151c617091d527cf0c6402493b58cc2095a9cbc19b2a694e463fa93e4a60f010c12b52c98fea464ca44845d13f14846117838e98fb198418d4c558d1a497a621c487095d27e624c9210922f01040b747b58c561cda398c2d506391cae95483168d4301444fc45f9801e0dea25fc65d0e6d0e5e1cb8b9f08122ed21cbc3f707fa2e82176c00f002e02d20d8c31d063206ae024943e8293012402383aa81f31a8407c8c4309020524b2581ab084258940d88eff1c1220dc39995ac836305243508c432c9603e40d584212c4a12fc250837109021de409380ef2c7e4e5c41b87330e561cc41d183a103620804acd92cb0bf209e4b0741b18356310c2408127029203bc41b87310e5603e421084bf272e58fc350964b2c4a0fcc25083710ef24c1c6858e69087e475c965962710a2362c13c848b0fea31541a241ab988612fc35080f909420dc424087790292049c1cb81ab106e1cac39882ed192209acae283e923ae1ed4acd81b127a24b24168824327691ed613584a106e2245c6c594f528e10bb662184bf0d42592c0a496252c7506ae09381490d42310c07c84bf072e592c250837109021de47049635188e48fc8eb927b08d2324413582e71dfe0fa4b1487b52b3606c40d5854f18fa0eb4121955305da268263ec7790e664f9c93e82132b191ed620c9638872f592c250837109021de407788370e661cac39883972c6e31f4005938d23d6312a1cbd23f1a1e525207cd64d072e310c240814901f220dc7048eff06132f341ae8b6681f3593407c8309072e310c0a487330efe0e845e996471dfe411c80f83032ab903e6b2680f91f1a0e5c6218481029258d478088372ca2591c81e4309872e1ed462140f9ac9a0e5c3508309094a0524ac980f917ae1d545da965127210e5eb2696491f1a049c0a4963f01de) (ReplayFast.packedGroup 6 0x1c1c70e4d178cee4dfc35286470c92192c68b8f219b8e1c1c6e84d178efa1dec22d84610996191434d8d1700ce1954409884b252a167c3aa83e71df21dbc77a853b03d2139c2b485fc9df3253c6d64ef5929e37c268bcd5b1aea1dbc9358d6698f737646e1850d186131e6326864b1b99318e34282871a6a46ac3414c6188fa5c225bec5690ae61c0437f80ef16fa3d7a62cc06d057602e25becb7d0ae615a407787011c7215cc2b480ef18b21bfc37d87010ade4ec46318c791ec203bc63d806918c2345c3248f551e5e3d3433b80670526042c3528323111e223408f812123ee499c0068617016e3bd47908f5a9deb34fc9c28ef503c23be2790c06926b619dc03386a50216223419192672662048494a800d003a03342cf9457016e218c93082c10be2086422a844b08b647e492c861304b218bc2c04c7b80d2318463d4ee985fe498a630d22b008a139c272941d18c202dc33482cb03da5c342cc4c7998c615bc9d885730ad203bc62c86fb0e0231e47744c7b9eaa142c7a64c79a7623d54285850f1e06011427384e50c5a31ec63c8f5b0c3631842c18613002a153a774c5730ad203bc2b78f210c9e3cb47928f291dd13cb67968f2985fe2d72790c5690ade3ca47968ee91e423c94915864d1e953ca632497251e523b94792c05f1e495c96776864900c23cbc792c293064e042a631c56f276215cc2b480ef18b21bec3808c6518c63c940778b5d05fe3d82631cc630a1e3d52631cf550a16318c7ad4f1d85fe3c72632c06d00860adc05c4c6398c601147a64c6380da02dc2f884e51e99318602280b70be2139262cc7011e752df62b9856901de1c0479d8b7d0ae615a407786ff0df61c042b78c5900ba318463182ab14963c2c77e864902160d445ae4c638ad215cc38086ff01de3d7a630c5131ebd31662b9856901de1bfc380856f2e4a3d5434893af09fa00540058615249631646338c6529063d5c28b97291e91316628c851b18c217942728c5b18b2520a630c6151e8e318c630972989ca139c96397278cd25c1ab92c5730ad203bc2b78a4b025a3c14a5c8edc96fb15cc2b480ef0e0215bc9078f550ad215cc38080ef1e7615bc2b485730e021bec37f80ef1ebe144cb92812d2e4e2d741ae83511dba15bc19f934316f95c9e785812d0a262d74b9382b506623b72b93c35d05fe0d4476f92f9067e0cc42128b7cae4b144c525410b8cf2042ab91c4970f161bb4a92c7fd2a49310e2008c42ae3f185c24f8218ae3b00c432884d890030bfc14e880083570e840d552f380620ab433b92f327014d46035804126a12256b8e971f1d891f2669a88950f92203ab90c3b7262d5c7e8a2851722c15c76b8e8ecf0a1a453ab8ec5090a223af2405c067065219544058360ae370a2486f5719876e221498b571780d202da9bec02b05224df2af9c02f2be55c5602d829101214a563429294905b00dc416936cae274084817828b1cd55c4603683e6ae1f1854a8f55f7adf257da8fad1f509b95c36300861eae1711f43c357098f361e22b83c5e5233959661b49658a7234e4421f551586e2108ca8a570588f65012b81c47d0f32532ab80c68b09f95bfe206885a8d9b1b34a3446db8db61cbc3c654b188da52c2108c49904215bd6b7a85190a264412a54c27d04f618aca544de38852378a1e9c05d07a522ee01788baa56310a4958543382ca50caa80c4972a01049601c8124904b118c04786bd08a20c72062c06701890ee641283b89853556c6144ca788e6329a426c4931099503e0bd940ea51b131c9464b7589262dd288cc3ad279a0eaa7c9d1191f123eb41948f92a23343c488c90d8adfb00740b856fb88960faa1b9c16306e531762458c5cadf3005400580e8ad9f1a6432256bbad765b3c71d812f1db95bb602584e6a9935324773d6ed1c9204bc77344eb8aba13aab7bc2eb0d755bd6884850d221d36a66d484e4ade72a9489eceb7227a3b1ab78cea71d42142c75156ddadba166ab77c62b0a055bb6095812d1c655bae22a844b0759053e0a78170a54b089c95253e988fe0c649f4831cadd30d4c42d560785323562490c9212c0d58267349045053240b2396c3750e5924ae36b945e9243582415382ab1b55232e495892106ae232a1b2c32906c9509618c804901d50e6623f8249284a0e641d54aa5954a451c2869158a54b08ac18c513d8a163afa552c5130a3244f24fbc9f7154a0d7c9524aa5954a27c2b73c6670dc50dce2bf8372adcb0d5c5a256cb9baa318c6168df12d9637bab71c6a724190d9633f8364adc310ac3cf4da980a236a21ccc47f07315b7e48e835d125154ee240953aad1f10bc0b5968eadaf089cb6b56dda4560ec2b6dc24300a5233eb6d88cf069e2332b6dc35d06ae24f2071c0e3004d50de319863f0dc50f1e33383c686e70dcca1b56d9a4565b62952c9f306b227da396c72d25495b662cb83a90b29218643088d8adaf08a416456d58cca138a275c66509d55b4e22a844b07654d86020936101755b4602083b2ad9f04b40958e26ad8f57f400250b780de010c05c50a18916466a1cec04328ad0e561ce83949d0f07dc1cf81fc94df29bc2008a709b833a1c85190a1051a0a946e050a39d0e0ab414b8dc0a1433a0414c909c9d0f3a1c850828905423702850d0e305163aba743d0b721460a547434e85ad8e3a1414682a51d29)) (q (ReplayFast.packedGroup 6 0x23deb9b850d050a1dec3a887530b3e17040d483b726ba359c0ec86ab11ed4d769ae9294ae6f1c246e85709ae12025c61897358e1230fab07c77d0ef61334b0757338efa183c23386051b9e36ec2669268ae631dbc3b58df6ae5f07640e98ccaae5b19b43bd877929215cae3478c38ae531d9461e57258ef21d74b868db30b1a526a4b2c9651b423cbcb8486a71b55259604b82d1012e308cb928da50a1a089c33086a71afa356c3be84650ef6116c3229729068636c419486ab12c95ca637e8db6ae4b1df43bd8227099a5c246d586612c1d5c2604b869d05a156de3b087671c0e37bca48c58d0e694fce6ea8dbf1bea1a4479753ad8a325242404c05b099a1df43bd82271e5e1914335880927e61d6c2de877b0c0a182c3a985d0901320243bd8cf71c16370c70381cd0eb600c404985bd0f764cee6f791f71a2520263bd88091c16370c3ad85170b7a37ba404c77b0a3614646e788091b7d4c0e28985191b753be66f785131859141604b82d10d4e141268bc74316f126ae1e585a7267526366e8850d187d1416113846108b60f9c04b82d10cc214143be877b1e5e191416886050c1613342eb846108b60f9c35589ab1a2e263461e8de90a1a373a4c6c98d077a0f2c6734d179836358c2868d5e931b1d0c4c649ab8c0a182c26685d708c2116c1f3898713561d2c6da8d7707763402282c77b2b6d025e14282b70582025c28385051a2e4c0ca6f8ef908c2116c1f386050c16173c3aa52df9b4e143c6d24ef98a0e010c2298461275a5c24336948724d6163c1d78259275a5c242c7926b1e9a118422d83e70a0e119422987550b3e4b7c77c86bd0a5d4b7e3b58d7519aa4b7c67e57099e9a118422d83e72e12142c6758d5f1b421dec3bc876b0ea61d546e6862b0b3e1cd496f859119855c267a6846108b60f9c3bd87791b4a358c67787550b3e4b7c663876b0ea6379431585910e694fce3b58e1ea7d717449e5533b86522de2981c505058234443b28d2e9e5b36dc3b28e229a2f025c2838d171e5a43862df94ce99cb3ca46724f2d8582025c2838d1726e214146728d17012e141c16093711e521412792c569256e1c2a68bc2c1012e141468b8c819902346268bc50700863c94a4392610b1e345a792cd151c3b142c68c4d178a0e010c232845308c219b4273926b075e542c12c4ce59e4a369a647cc8f0a16143c6df4c8f9baa14546dd4c818a1e3472297c8b5063914161628d20812f0b14282852f012e3762297c505058a0a14b848885056e35ac6c6926700ce1a1468d9317252a195469a8323076e323c2cf93031c05025e28282c5050a5c2444282c11b560adc6b58d8d0a5e33dc3bd8c81193e0c9c02f8d3504c2025c33883b72e52382a640c2c5056e0b042828d8d050a5c244428dab1ad614bc67b804308ca116cb9583432e4914be3be806328860eec32a867104c238747014505ae12499c44282c1056e0a143be845b08c2339428283e721c219e4674852f1a2e1dec302860b19ce32040348f2d1a024cec67785cf00ce1d6c32a868f19f54cee34a852b07693cb667986050c161cfc1de933b0ba2098c677832927d633ea297cce90cf23cb46738c8127e634041de931704c633bc194852f297233ea9f9d3ad19de019c68d92950caa0c8c2cf930319f53cb633c877d1a2f018ca2192f704ca19546d88db506463d6a282c285058a0adc160970919ca345c44791f70a0a19c433c8f2d1e99141614282b705825c2467288850ef614148708ce904ce0edc64793f30d2a5ca62e5875aa7e7499c14288850caa099c1db826506461d543be859f09ee5ca2647c2852e12221432a926705824fcc6da8c8f1b625cac6d2874b25294fce1429709110a025c69750e1856e3422796c46108b60adc1608f2d07d21334021877d0ef6182c1138f2f0c8a357c33582451aea33fc65c89e303c2052c2df93f29e5b14ac9b845059e5a141487057299eb63782870c2b72e513cb615b82c121c25c8479680670eca37a2b94cd1900ce3422b90cda500ce356a870c2b705825c84a20972921c15cae29594b8ae535104b94970d1b695ca6a2083bd0ede37e2b92c06b027e14ac09080b72b26533ab90c2b7050a5c24442972104c63422b90c285056e0b04b848ce50efa0c8cb908d770652386c34886f4ae430b04a20970d8eca1d8c6d34ce5910a33946ac54418a5e5102672cd7d267a33943b28d9b0ede36249d685c11b0a5c843aa570985820b143bc885f2e1236346be876b1b2e19ac3b28d9b0ede36249358d8123fa193426c8591007632f2b84c2c5056e0a14160888d1a2e348292cc77b0ea13d8631587509eb71a3c37a4f2f8efa1dec11384cb0cda191270ec3230de9345e3be860f08ce18141138d17099a1f3c33692691c391f3e7978d5b0f9e3682797c4cd0efa183c3bd84670c0a089c79792690c8a1a447ad8f5f8eca373a7add37f1eab1d9470d4f4b9c224dfc6e34f2f8cce19ac79786790ed635d2797d1e30ed6385268bc043044e345c7978f4d1e964e046d04f4d8cee19e46b14f4ba3c64e046e386f91ba13cbe3be877b044e132c33686450d1e3872796c7651aed387670e8f298ede1d8c6da4e1d9c3a369c6da926b0eba36ca70ec76b1c3a3c963b28df89c3b49ac3b28e1e9a2f345c6d28de126fe1dac3b78dbb1bca49ac6ea4d178cee345c6d891e31c22) (q (ReplayFast.packedGroup 6 0x1334b67409789ae025c4388c270eb613e415c8c310cee0ad461182850ef61de43b58c3b2d220ea49e08c0c90e313e415c809709ae30c415a8c231e5e1a5cb94475b89f20ae404b84d718620ad422984610a0e142c2878c27185a21c4a4344d789da13e415a82b9012e114c230875b09ae141c2888c7b290e37bc438c58d0b1e0ebc95c486988a6116c30e84bb256d1f063808e0c89af13e415c875b0efa1dec26b86710d0219f47058e030ea609ac37a44d789f20ae415a875b1b56017414284d70cd619b47038dc30ec21db40188e0b1bde4bac2cf85c11b5e21a467b44d789f20ae415a875b1b56017427682850ef618143058cad1b8600c426b8e070ec2382c975859f1b5e21c43e0809324a617040e68cf689af00c427c82b9056a36ac142877b0ef25a441d48ccf03a6024c3dd91f709ad32b627c82b9056a36ac3bd87791e5e1a5cadb8e0a8eb713e43ad8f2f0d2e32b43b5876f0eca37e4b968e1e995b13e43ad8f2f0d2e0ad4b928db48eb7144c33b84f9056a0a143ad8da12702212e01889248eb738fc27c82850eb60f4c4258df7195a073467e87651c3e17049754cad8a260174979484b80ba13e4142884b075232b49d687bb19af47dc7924cad87a6074c0e68ccb195a33d43b28cd690971dec3bc96908eb738fc6e6875b038a07640e981cd1b7e330c6758591243d1d6e71f8dcd1b02144c33b805d050a212c3ad8dae909721c442587c11122024c6b091e3005a316c6e38cc307520e6a3adc59f09f2144c99b8ceb1ebe1dec34b83e50eb54cde2cf877b11124dec6e74e3f89f20ad471f876b1b4138fe27c82b51c7e3c92975c77b26f538fe28986770ef6217c9338daf0eba1dac2cf937b1b693406026948c8c4318846b3923b1aea31cc3ae8d7698e71dec63b4621899a1df430784670c0a089c3b18d7724d219ac3104b418eba35d2310c7691ae913e627c8d088a0b142c67f44f99682223444280970a0a188460f9337050a48ec61d875d0ed230f461684f9076e0f7c9758c0e89f31dec27c91e1185650a461c4b41812e141431093370ef22d04613923b18761da46168c3f0c3a5b8495c4b41812e188499b8679168230ec3b48c2d0ef61d7461e8c730a1630ac63bc6950b7a1d42639c28527012d0691d85048c43141491d93370c4222144468c770a260a145a0867918f21a925a0d33718ee144c3108885111a19e42828285247631cc5a08d9698e7141499b862110261efc442888d18ee144c91d884b252a167c02d937d1af651943b48c731c7e3402a32c60f0c0a182ca3292b91be20e6c63a54659e5e13b499b85050586108471f87550eba1a6c37d908c9a030e6c70a4c778c42221444693370a0a0a1463b8d01247619e4985851927014c2e6e687691b7d3c96326930a9a031dec3bc8d011e4a34ec6f287691ba93c9679285070a3e35ec6ee4f258cda1194229860b290e22d42cc831d2e6d31de99b8505058648ec63b80511e5e4ae42998953085648ac79297090d1e5202998c75d211931de282923b0c4220348fb933718f231dc985c519264149c630e8d3298ef1de46dd8dcd0eba37446e7861d09f210943cf462180b64cdc28282850c42141c28d85190a2631dc91d9331048a49c46c08dbb0caa4c2a938c4cb0cf2016c13383b70ef6089c938865528ca5c248f094819bca1d746f454658efa183c23386051c32378493493f38eba386a938c77d0c1e119c3028d851b2e49a49385331a6624ae46c053318caa4ae46dd930bae12372a95cccc1158301442328453158131de6c4865527e51886282877b0ef23404695933718ee343402d8621111e47dc14286550cf2099c1db875d29664ae2310cc79050a188295cc77b1b9e47846e5523b8ef61de46804c7798ee3432917c7b924ce4c2c94a4e3f8cda1df43bc83a1047a3854639855d0dc534061d0969098ef0a1402d8655266e33a47978a31064619e4917888d11221efc9be92b90d221a3c63b8c971bd2317c97b813d018e38fc6774c779e5e0a1499b867919d2016c32a922f111a22443df937d25721a3c348926704ce0edc28282c3012e4a5437d8d012476432c3a38c76a47733a46fc96cb19364bdc09e80c728ca33ca680d2950b3e19e49c28d572652340466b8ca900e248ea95cd2670cda329463790cb290204f40638df51bc24cc49c2807119f548be142805b0caa3cbc3368051266e141416180970efa1dec3bc8d7b25721a3c70889530aae37d43718769245e5a4470c52b99af6016c32a8f2f2e721a4495c57399e5e1a6c69d8e10a5733cbc34d87010df635ec70b40919ad6016c6c68e030caa204c3df937d18ce0124425867f044e132c33690cb290237bc6ec92970ac24e1464f8cf725720242b9bc39f19814ae6038802b005a319c95c8cceae131df4232845b0d2252e41a086f4a66f14141618d209583432c4a9831c812335ac02d8d8d08ca116c1a18e030caa2b044098c9f0f7e01c49be8091266e319a9aec66d26ba5204633535d9e5e1a4470182ef00b636344b2c12f26d523de3bd87510ea6167c1db935c8a0b141404b82d08a0b1a9c11386612c1e5c244b285050efa1dec797864511ee433e3848dea930f433c64c48f788b61184b9b80310a1a23dc1f4973908c2116c1f486ab0e8a261ab9dc74326b95ce66cd8d770d0a1aac4c38407248a388c19486fd1c35) (ReplayFast.packedGroup 6 0x3cb246dce211ba2141466c4761809a51d229fce0d0eba388225eca270ae2289c29f898d0cc2034425e824b11b636fc6fb8933199651dc3b08da692671a0402e8cff10be499c3a184f691b712f43af898d097a289c29f873f0cc2092c994886b23ee03446e6971d0e0a2b02465c705211912f6513853f0c1619841258595131a13b406880970efa11943bd84530c0a116c1138b150d121d4c3a892530c8a56a437f870907be0d0c25e88cb11b635d46cb829111ed232e6c48d670522232a46dc8db126625a43b6835522052c563848e22958338546f8875f2119092e04b877b0ef2527c1254abb9c32527c6694aa99ba24c747104a27931a2aa404b86610dfe03443be84650ef6116c1138709144e24bc3228d9d0d1a0d0c5038d78944f1c24513868d1af20a446ce4aa98dfe34a2503c32915f1263638297350cc213b404b877d08ca1dec302845b08c2182c02185430f861bfc313839d017201ac632834b030e1a24604462788ca114ca98424b98821cd2068c5070496189c503922b131a0342513c09728b5034606890cf0c4d281e3138a2728f6281a513c62701a2433c1258627131b1c244c64a07812e183c5038cdf0e0a157a503c46508a63082313c6271a411b9e9818c2b0a16309a313c0d1049634642898c1284970344283809708ca114c02186e704964ed412886a104ae199c3138dd9191e281ca9880bc940f01b40358cef1ac601a464b860508b6118404c81f3140e3692313c09704961a8402193b50dce01a4035806d0a0e31dc0a080bd1a2a116c23283410a1614246c68c9f1ad637bc19381f31029092e0688507012e1194229824b017a050468c86270a16345466f894f063926ae04b8ac119bd189e06886e700d201b4035824b012e141c05e814108ca006c229862719ee1f0c382831c8c4f342468c845b08ca0d043be877b0c0a118430582270c4e327c64686610c8a1a2434383f10bae32a44d58ca48c4f346422d84650682116c302821d0efa1dec230860b044e348433086450d121a1c1f885d7196634a2125c45b0dce01a4302806b043a01b400d80d10efa11943bd8461044e02641258c971ac633bc3138dd90cc219141a08d850d120c9c1f88de907962ddc51380fd1575189e373806b01a233bc0368d6300d2325c04c80970c0a116c2308a071b4a07cc3134a07843a0fcc14b83bb07ce281c55480fd1629092e373845b00d601b404b877908c2092c287850b18be0fcc1f38c691636114c2308cf318b633aa634c45308c2359c6af8c5b83de316a58dc3bb052e2c6a62fc45308c2189c0f981ef1b42316e93583ae8c4f0344283860b191e4b7ca4384c30c4d092e373845b00d21814035806d01a21194230860b0682092c69086890d0e30261f885d708b6181410e8d09190a34a46598cdc902b33dc6b5845b08c2573c6d5424b88b61194373806900da0d0404c801b012e1df43bd82270c8a19841258d8d23b6285a373c04301a2141c04b846508a61b9c265863104aa095cafc831d102a323c3828def1bb214246e148158a0e02ec31c845308c2205438392ed1c1a38742658d148dcf141c04b80430172119430786e70e1f57e495c46e7812e010c28380bb038a02e4068877d08ca183c3bd84530c0a116c230860b044e009c0a28c092bf204fc63b837d26c205540f3819b2c7a51b4362831d0c8a5acc4a78c8f0dce37546f78d8918ea36fc64d8da71ace1a1c878803701860a3c11093c28dcf1b9c6b18c5f192e36ec663822100be131c63446e78a12316c6498d5f1b02330c6d0803301860884193828f2785034628386e70e1e025c021806f017642dc26684650c1e089c517813f01a2009c63b8373279531de04b846508a6094412b866706393026978936902a91b9e3738c7b1812370c63d82270cda135c6b5809719be3634148935c98131b9c28d80971812337c7978c770eca1d74b92923b158237da63bc605099a089c3be860f08ce19b4934809719be2b046fc4c098ef636fc5bc8c771b9d2de63b2875d1b4248ec6e64af58eba3862387c6e7184e141c38747498eba30ea387c09719be19b423284531a7614ba373c4cd0efa1194307877b08ce181422d8461044e131c71f864d0a321c3c26b92690c8a19c43488af500aa01e403a806f09f6303c1f8834b1812306c61e8c3907960ccc1108b7916ee09a4373874926e52bd671f8519044e1c3c26b85070a2a4bcc60d877b0efa133432286910c0a183c2339269187a30b404b845b08c213fc60783f1079630e460d846508b60d0c60f829315e94bce113877b0efa1334322869109ae025c232860f08c2182c02190b704aa0bbc90f92f126d205540139545257304fc068521f824e37d409f8c9b1b12359c14991e380be4daa40ad36903e60eba387ce3f0a2a1464283866b0cce18ac32684c7076a50ec02a807900f601bc6078c1b185a30d461d8c090cf25c2461c86af06661c3c6398c3c8e1f088438783cb0c5220541344f5f899a025c232860f08a6089c51780bb01a20c74013837304a138fe63d8d20995b08841be80bb038a131c232860f027e050464f8c6701a2017c0139361028a31a46674c7b844e1984b074af586522bd24b3d35312ce331227cc7011bd5025e04b84f9056a0ae411384d70cd63484695876b1a2121c6b98875b9b661da46d34097812e346226bc77d0ef6)))) (q (q (ReplayFast.packedGroup 6 0x22222eac69d00fa248401b864901a2513434e807d1242133401b864901a21df43bd82270d4a22443df85d51bea1a44322866b0e022aa22eac0d10062344c42785d511b221d469540018002343243ac097044e19aca4f89328bab025c6d08da71b66213ca4f8cbe84ab010c37280d1012e1194302845b18ca515c05c8d63192e0d2c0358333170e28ac10e80fd157d000601b86bd012e0934000804300de14ac85b813f0c4e3d7cb7782548003093433980370c9203441138001184e0aac352888d110a17546af869900f6135c90c866b0a4e4c2a2eac3291461135604b86050c161a649a9807b29160f7490c92050a4e1742000c24d006e19240688097105a13544f18c07035630ec00091f7111e4dfc1e3875d11b630f2000c0d1012e17543ae8001187a479443a8c1a93c70344155937f131b223c8fb971c89ab034434e892126fe223c8fb80370c921352499c4d7197109360ba8d18806f05d401b824d1bb924be3ae8de4849b1c1c6f5403781a2025c3be877b044e133463d824d1b8637fc5c7866718ce135c3228d8d006e35ac33886911c060ca43e78c31008601bc29590b7195a095a3e7c291025e016ca2e9714849b13343be877b044e093434886450cce1c0470b44dba41e5c22126c227049a136c26b8667241e14ac4c644db9a1a0f1e1498d08849b1f3c12683c71b2224cc8f684da878f034404b89e31c222e3c1e3892f18de30e42b3856d025e282a4f1c0d1012e4dfc44791f709b6278c0188037186a28bc63549e38c9a034426c44db81a2025cab7802909b51f3e0ba82271b8e199c5bc9732849b1334068877d0c1e119c3028227049a24cc7a5937f0cce135c93487cf1c3648ec57a493381a24dfc6ca424d849a36443838d9c849b2234442888f23ee133406880970efa183c2338605044e09347088b8f0cce31bc26b9269006e35cc70d92f719f613fc6fa884f0baa2aea126c88f23ee193426680d1012e11943bd8453044e093434a9551063a28bc9908c34849b22344428933099a025c232877b08a6181422d860b044e515434c935300f6135caa8824d241e481418e8c290a4e06bc2e84933812e1194229845b068624cc383831d1ade28bc1948a31186924ce06880971af20ca45188af90a5630fa497c77d0ef25b9a282c6930de912f63a18b32849700dc26c41758a0a1764125892f0a0a176498585050bb2182c2ca892f126612f427680d1012e278c592854702ea1da433b93c119a9278e513892e873f1da41cf4933897a14142ec84ed1266151c06887790c16092c2ca8be6931b30d41558d90926714142ec824b097a348428285d90c16165402180d1012e119422d867718f224cc6e689e3270a33f4513853f131a35d2513c933073e14124f1c0d110d647dc69f8cd502ea0e7e3b78db282eb025c3b0839f02ea199c31394d692671da4282453f80da50641ed813f0d8a3802282c5050a7e24bc499876b1b4d25a61db859f13c524ce497853f0a0a24cc282886892671dac6db492f897a348229fc4bd1a4214fc32686491e4114fe499888f111a22448fb87bf111234ac282853f01a2025c113866b293e25a45138dcf1b42330c4978541184e2b0602e802d03a6024a497d267110a1df43bd892f0c8a1a5c3478d5f1b964a5c3768d1a944f034426a4933911219dc28280d112661a944b4c097293e19dc282853f01a2289c6da8da1197e00ec26c885f24ce25a467a92eb19ce167c03284f692d319dc27680d1012e116c23097211ab613dc14c859f18461d544b483e6944f0aa4686493381a236cc35282a91b2d141629f84bd01a248ec2828e071c3e19dc63c88db1aea24cc44686a5131b0a4c6cb493391b635d403386770ef6499c27b859f0ea21a3c70c8e0f1b2d141629f8d2f131a12f4068809711b614146b58933199e1d841cf81f129ae18ac3338b1b11ee2cac6184933944e370a282c5051a12236e3bd8697186d141691d8c7901a2025c46d87070e0224cc56082931c1e23dc6e5862b0a0a1d846694ac181a2025c6c08505197a1d841cf81f129ae18ac58d8ac1183d24ce33b91f7111e1a941498d0c91b7096c91d8c790cee03443058b150b36236c94a859f0eaa0edc5bb9317052632f46c0850523ee223c499854103e617ea46dc8db10d52dde40688dba3ee236a513ccff10be22149338b770ce21a5c3478d6b1c06019c94a92970b3e289c3aa4b778ef61d443a9859f07ba4a546b54b15897a034404b8761073e07c4a6b862b0cce10e41ee8b1b162a30c46b588f716570a446c64b1b8a82189c05e4b15987e35e4560c29911ed24ce49986a4931b14fc25e84ed1bde37e433b898c944f0edc3768268931b37bc5608a27185a034404b8779131a2caa513cdbf01a2025c305804309864eac2ca8d67144e332c9b3839f03da5a8a560cdbf1bde034404b860b0ae2151c26193ab0b2a359c0ba8ccb144f4f041498d8882eb010c1cf81ed05da05d229fc53f097a348491d9274931b0aac6c4453f897a14fcb868dee911337dc125c66b04951a064168c668a7f14fc25e88691c1914fe4c684bd0d021d9429f864d01a21c1c3808dad1afa24846d8882d1c1e150462b8d5b02823192340c68101a2025c9c0888f111a47dc93388890eca339c4b48f251845263625e8b791b8525a6021854125e124ce61f82991af114fe39f853f2476) (q (ReplayFast.packedGroup 6 0x17a4320842912721ab4351906720e223662868e728eaf26a446c81f311be10a455489af0c8217a44e64641932618e426686410996274c3ab87471cf241ac286907491bf26a446f88d903e62a94554c5f313992a9649c86390c6226bc35680890d4639ca46cc75b138a26844d484cd081a414c4e685f30bd226bc46c89d2945739ac828850d20a5289e23696492ca1282e1b483fb2d5d27164e289da93c71d14202825d21c927164d486390c62006c009864108fa1e64b2594cd12de264c90694e92aaa02fc49c82570ea607cc12e874521ba429c14e8e9a9357169c80b49a982ae273426584d10b2d1e1e24186d70f0d2636ab5971292cf126cb294921882e5ba2450c2c504ad0c2e8f5830b1821024604885690ade26a244ec1971fd521d61b496ae8c4f189c886482f8c2a173a3d7c4912d311afe88890ad06063cca112c49d24dd024611287af0a1e024435f84cb0e12419a3d7c4cb012213348314091844a142428a84cd012241c235fc225099a41dc265850920d913c63298ee8844b1afc4b38875044a0b14866898d105e019c3d786bf12ce08944e282850996453c8ba84f10ffe221432a86ff22ed20be35f887512ce089415f90f48f5f447435fc709044913c617f868286c30bfc6314225938a26344b38875099608944f191471f5245ac32889ab0e0245b488a867d0ac20cac4504235894a564a112c01b10ea04fc4e2898d12ce0a142658021023e0c8c112850b220e452432484f122961afc15d82b7225242f417f9339113a1ebc4178235081a0d8235fd14b0d5e192433b8323050a439c0338265101a225c35f44f18e02453a112c021003621d409f811f131a089433e868522da0cfc8764225938a008400d8875027e047c08e82250e0245c2112c4cb228e45ac328911506461294009850710ea26344b3828522da2284278822518ca43b48f48265101a225c962936d1ead08968b58651218e24841128682914345ac3578285102a1bbc87688a1056e225c4909338902b19f440a49e3931a142c2659064938b1c1438389aba2e2263428584cb229d2636266906e92cf133483785070c7218c435684cb20f2142c8324921a18e0bfc8b5489585fa3d6243ac4cb099a21d445387091129229e55285110a36145c89f487590ea1c2449084cd0996229c499c5090a1e3ae2490c4cd099644f246cc4ef1389229e75a88898a2a3b0243ac4cd09962252425d06520de1434738482d894a467a048c4cd01221c2483b4091905a141c28687091cf618c431c904f0d5a1c1414282c7058a0afc37f908f20c240ac81d90930ca200f40339335012120b6265870920d920560338329114e1952112d1ff2671088e11182250f5120268c995009003129410c47c388f213023e0c48d095d1d6e46f80f913011a0630e8d310c3a186c69991ba8cff146442546638ca62002313d11b0b4e400a1ecc3d9274d18860369366811b04a404645d5910a499c55682668a5f194c44b86c089ff15dc2cb44f98c2e187a26bd0431ce204b47bb44d5adea5bc21cfc7332a290956a83966e849b198c3bf92c2849719441254197832e3fa42d29074832f168c2d08ff081a3165ca9c8598812f025c82282a32079025e14f829b20ad024617f829b24c501ee028800119c25292000c097000219b466f846508a60954000824d032e025c35083a1293e3cbc06885370a6a147c03d80010a6a14dc0cb80970d4209341d08f2f01a20e7c3b3876f0e02382c61889210d2e024203dccbf1b56308c6d28f290d2e356c6ab829900f50e7e3b78e0c832f025c0008cdf073e025c126949f032e332c00086a10742369c797867101a248ac29b85350a3e30b46f78dd52e5e00b4156805d01261efc44886a50c9237c43838dfa873f119422985590aae0c72126c197012e0004336860b049a1d842cc94870ace5262126c1970002135429a824d0eb636aa126c00109aa14d40cb839f032e09321cfc76b073e37da126c24d1c0d135604b800108a619b466f846504ab117c297424d8eda37ba0cbc9ab000105d66f8876f1b5905160a28d59052e35f20a2c2930552356a03dc7b92e3248ba01bc1f3017500060ba80d1012e00dc35e800100f605146ec8dc3186219446868a2f0d0217520a2cc7b1856150c3e186ff0c4e09546f0407b800205d403d8dd902ea433a03dcc7b000209347018dc3006200dc32884cd01a2025c232845b044e36344168c670092135427c94550d324d4c03d84d7068e30a490283b7243219ac09e92a3028a167c0d785271c0e082467b8def00b2065c9a08d1289f336ac6c68e0308ca116c6b583430cfe0ca440a924509fe07646f744d5800213e463d8d8d049a380c6e180d1012e119422d923b09aa381c6b5834300b60ca432a8af9101a149c99d44f998f6363403e8921052213546b5424d800231ec3e04001800209346e587011ba1093600084f9049a175461c8701187d175629593b11a5113e600085d502ea13e46f045d5800200dc32480d1012e175491d86211c3220246b9898d1af520269a983dd27e5042e14c810a8c431df434886f50646135431082ab2c0d188606886210217016c08545d58002175429384db0a4e1a74068809708b611846d882ad10ea48844b383e719f635cc58983bf101121d634a8f548bab1334000877d0ef6089c2ea86710c8a19ac1cf8da70ed6) (ReplayFast.packedGroup 6 0x369c6b387411bf11d2661e8001182e308c22d846118360fa43a0c28911251c3e00996d729590e26000870f1a7a354c1c48cb48e1f49b41c3838b197d1b9e0008c4d1a72314c1818d908a7f1a3415f9522878f0f1c26dcc6f1a410f1e6378d330002343429f84db00fa0b343738701078e119422d8343140d1b9e28985190dce1c043838d1908ca116c1a183c718e61d043878d768e831d041948d288e830004232845306322b8c68282ff1a491b9e28d8d1c8ceb016caf944db8cea34cc6378d0d0a7e136c373846508b60d0c1e3800108a6306c1668c3906521c1c18c8c6b15c51b9e29f8d0d0c0a182ca6f86e703ce07cc9f546e788ca116c26d83430dce01bc63480011a1231246828c8518f6038a373c06f289d19d63738d2f1a6619d4686853f078e346428787010a1631bc3bd87410ea61d5431587490b823be464788f7243e01ac0f38045016d1d26232845b0686181430582190b9e187438392b709521d240f98d291a12019c4058655189a203c0a088b5114656d46e388ad19251d0669986751a1a14fc1e389811a321c042298c810c3a1c1c95b84a9280a10943a08749983630e4635880a8e8334cc38380bd0282313457846e79a66343433a89810a7e3d341e3800108ca116c373874911b63514327892f0e021c1c1a18de11bba1abc194893f0e8a1d04b4f492f8002351417f87071bb9236e39f8d0d1a661814305850f11b623dc30e81f3125d23de0008d4905fe23da4c0c4530e0e24e2497c7070bfa31342eb806b18d123de77a8c8e91b7142c6998d0d0a7e1d241e3875d1902187438092b70952202c70c8c971b951d266b1850f0a16359c387cd5f192e2d0233acd0d0a7e19d468c8d090e8a343429f83c72e7519d61e380010cea306c60b8c3d1856193c47b8e0f2e5519d61e380011a5e342433a864f0c9a19246a0894f1a9d19d668c88f71c1e1a3c694453f9a1a31bc699853f0cea304a373c749185519d66998d0d241e31bc29f88db0dce34cc46d86750b3e34bc68c870f0b4e187466e81eb0bf919d66868d3318de14fc4c088db000234146978d190cea52ec97f8dae8dcf146c28986e71baa37a464b892e8e931b9c2878c2d192e1d224c0c001053e0aac60b453f91b60aec29f80bd03e61c3e69787631a3914fe009846105761884305898102aa01b4afc853f11b608a4232860f0c0a116c09f870f004e029464f9455250a175c63b8c8f0c3a17f264fc701068d260603682bb08ca116c1ed81e7286230cc7008981017914fe00982bb0c4201b411484650c1e116c230860b008a507429f870f27f1326e0008d38992f1dec3bc86692921281e6848a071a5131de63b8d291a42352c6244c8d9206241c1a6890498f7183c302860b064e363a63cc677297531ae0008c1705fe30d2626c00118d631346a74c6b85fe0bf46354c7780023412328c651007a0bfcade4c4d86023132637c7091a6531b61438ae298d3050491640e38256038a633c04100d6078405b4c5f8aee17942ca4c5b80260c7418c80c72425315e00984a105c20dc48db91b5040a20940a48027206e5252297c2ff0a5d038e14f82fd2ba5037600980dd01c531067f28e6b038e3eea536cc4114e210345364c41882610645834b0b82ba2c2a333c0130cce3552053c013014e0012001cddb000649e261fc00f25c930de5e68ba70eae2fca048d609012239cc148903281230aac1498e66802702440094c21aa0246543c54c09884650f25f3c41706be10fa5c3c5a720dd2de62388c4296ef128c0d0842328cd2cce08a959696571c1c84c4b1b88da102c2574b15894a5392416c61910591f0623887c095eb03d457a4af9893a47a257bcf9921ba0ccc8904af595ee5832340c08506b631b214dd30f0d020a6c14f828721c51a06340828921b52afe06a8f12957757eca02493988ca24e2556c49b2ae92aa62139342954b0a74143829f1d2d28ae84e90ab05223a02340d0d7051a43ea048c6810121276e08a941a939b11e49fa464188f219024e2d0b521a60a4c85449af86b63bc24d0c35b04623c5a4b7cebd12de3b124c9c47b23b920b608a882c93030454362496f8a163b523adc1890eb5256e24484b09273000418c475b9942573231cc00108ca114c18c44cf83a63eca266c3712869132e1ac9532865b1254b11402580025082010c4832a19006e11883592155004e012801b0026008431c89bb0eb60cb44d0847113b6133426784cb061a034cb3e82068c7315b400980250042006c4dd463188224082268c7990dae55da196c32d138a55dc4ed432d865a1b5c4ed432d954a0fcc515896f135e260423a84cd004a004c4ad82d70c6210c4212816f13260da4247832d09961344390859b139918c6318801304b2256c4b78981099a18e4012801b127209fc118834d21363f3412e816f084e264a552d55713b528ae4ed89c52a09289e36b8d92938b1e644ed49af939a276c4d4c79910e523f621580be8eaf12345134641883e5002266c4cd11fa19040ae89808c83055c4e689db09961344399859a899b1d5c4e289a11352055c3208aa503ea133455489ae899b2a9426684cb0a0e28ac20684011302264c1b881a90bee32544ed4aa58c7218c405780ad135e24e435686a3082e415a4e9d0630b4e41aa46fd0531cd6144c82b464193522aa40f986390c62133426589af139a))) (q (ReplayFast.packedGroup 6 0x57467288f2997333944bc4cb5928605744754b058466049c582891d196a0fcc65f4cb5923a332c65a4b05846608ac1168b0519b231246238cb91252126c234847d127532e61198cd919c92c16582835b145328a465c4cb58452089c77d8efd05123c02582c127076e330c1198cd9188e312465a863b0c66190c116891f09422c1449d847d125233961ae8efe99bb05747774cd9824e332e008801f01d1330e1ad8cc2996b08cc0938011003e0d440748efe8467035466c8cb5024e24741198421084a250c4a48cdd19963394a5f4ccb99b232d448e8233084a2524210894308da049c49e88cf091212ac42887f519963396acd875712ad332e4a4893d0912332c4824cdd824e128c2508905127a233c130c0fb272108ce66c812704c224f411984a3120a5a1407d8f70846708a466c902f044e40846878d11196a2474319822d076e0fa41f391d704661ffc9148885111e4c5c82993710a0e1aaca5e9056846700d411b823324c641641be865728064172130c22719b24084114902f196a247411683b70646128464883e904c22034914823719ca4162130d31704c60984829867924724dc482b85311cd5336665a83f301aa247466c8cdd09423396114822b2cba1bdc1a14ce1ac3e597266ec0d507e608a41168cdd120a566c25193a507d1337606a893d01f6049c10496851906321466e89490936475c23e895c99bb049c4678f6e99b303541f98127045208b466c8c45120a33741f4849b0942252449e9685119e048a66ec0d507e6336431d86430ea21cfc114822d188a24140d492bf1d2224f266cc0d511d60fcc0088023045a089c66c8413128611e41d5817128be257266cc8eb0832252266accd3204e0bf48234cd386060c0480f4ccf88960f9a65accb5024e0edc65f835b198632e2665cdd312a9331e0d0875107e132fe09382290456089c1db92651972330c1aa8cbf127a128c37f8342998708a48168227203e08a49328285002200641458e6928324b7405c80b5282650447f190430a0e07b4820903f00c6168c7dc8659251932fe093835f06aa252449e849d297d32e61148227204240bc143903c996b0a1409380110032089c114956b017232d414281270022006411382292ad602e414482a30a8640ca514c229044e28a48164cb5a03a0a5c2a190249967035448e4cb186d259fa656c0a9047e0b22654c26b247932963a28a3e9943023c35e95ec940f0d1c5038340992f03e45274c9392663ad249cc3472ab62c4a222c37118ae1dec0008939088a0eb2647c015001603aa643c49f2ae93206af1820c98f70adca914c77a0be41543b1905698eb122c1ab93bd281131ce25293128acb13bc2b246cd85d21b32638c4a5022a0852637d1990f1531ae05b8e6a98a711b4b7f4c4d869e22ba61ec65d23f930ee24684192a5a12d43e04c39a46e003c930466785c2481c1a091d50cce0c5a3f4c1df0fd212ba616c0fd27210c4ea57820c86230c441898468877f0efc1dd90dc877b40141de8ff8985702ac050802698530a4432a468f818e011c00941798d1e47e43598178984f10f481e4c2382ba102c92e820698370b8463891e88dc7111435987290dc52a7602b8a9c828b071c0a24c1780ea486a0c5cce92516062a046c05700560232609c61526e9303e09e92ba8027004c8d04c0d802654ea5a1c0131685301e00992149683004cb30432180260c82589c01326dd2c1600992ca95e3004c9c14ae7802630a2571c013190d281e0098d54888b004c22249818026554249fc0131b1524be0098dbc91ef004cacf48db80264822364c0130d912286009959c9127004caa2487180264a82434c013251d16ae00985aa82f3004c0bc464580261912013c013004d202e33c805b054200bc405826710d2101c04948698c9e50543dd480b80b6193c150802f101a204c91487bf0472104c0494749a43218d42a74741827e515a26dc04d28450f1e02188a087130e2473785091cd90e2628b851120c5025669983c710d202520bac04509c9051601780590125025604a84db078e05143bd86050c16494c6724145a41e025626d869d078e34cc000846508a611840a28389059e02543a0874902ea21c460b8c2d187614546138669279a1c1c45a83ab181a30d4603831f101521c600084650c1e114c30284610c16146c28c8d491bee36fc33493cd0e0e22d41d58ccb1be20c7c63a880b870a0c0c57247499b4e146c61147419836146c6b34175800211842298721075a1a74167814508b605d460b8c2d070e143c3a48c2b26e20f9c60783bb160905d6000846108a61c841d681450a36144c6a48dd5005e202ca3587410ffe4dc4442933d19e5025626d83c700020e243bc8d3308a611846728871012a4f341d592c0812b000404a876f1b1235246b38dbf0cf219443838174812b00046d38d3d1afa308c6ad8da10cf2016c04a86511b621be40ba438989b61a741e38d330002114c22d8461028a0b2c1c488db26a20eac6408d051a1234446589371070a0fa44498d2e91b7116c23083e700021a74165814508ca114c6408cdd1a1a34246888a2f0e0e0eec18b8c4d15cd0e2622d83c70002136c34e82cb028a11841c4935107ce2c4c66e8d09077634421c4c3c70002114c23083ab16120e243bd87790c161cdc39c86690b2d202e6d383871bed1d06230845b07d2) (q (ReplayFast.packedGroup 6 0x3b424e818d013a262449e409d831a027401180ed0936006424f81b9093a007c08d84850c76190c3a981230452083c07d836506a2260c4a143659f0e3e641e58f68841f234446688c70e8a502a0c6c09d041e03b424e8019003e127c08d849b031a048e4a388d306a2048a0c6c64301da126c31d8753013a083c24e8019003e127c08d8485095208a44ae88d1119a1d141fd83692d3622f441c8795079e54741e686e5031a0d9457b495d8c8603b424d863b0ea60274107849d0032007c24f811b0dce03ec4ae895f06a20d54b4e891c92bf1d147cc495d8c66190c4ae87370e8a0d44891420f81da127449e897112be126c24e89610c76190c11387530e8a40a4118969d123d027637380ed093a126c242820f127a257c4b0847306d2262404e891f04620fdc1c78831232653bc4b04989893612744b0895f06d21214476818107f2262441c95089313126c24e896107f20da42398833124705741c8420f81da126c1078923139e30844c449cf8046126c00c849f0372190c31d8753090a273c477874503023fc24e7c3692d36260eb4c88ea9247027410780ed0936248c4bb89cf15490276056809c9247190c076849b0c761d4c24289831286248c3a2834d2099083e07684850fee083c24e863f0c7608a437a8af4954b089c4a3892704620d3485a49cf81da126c24284b70b22260c3cc899493070da4b4d951b12391b9e39080ed08965364076849d093625744c1899512e212e623982d7109903b6008801f0972273c04a8aa50dce159c2b880ec954b12e422987070981273e25c877912b926363a2899490c310acb2e44b9802208ac00c822d003e12e423e8469000a5c0c07844b990c212e4552895d189211e44e78c47131a23fa4e7c4b9154a312423c8c470c7618cc1148643044e07cc21887371276273c2ce929d24c931264ae8861045608b423482271a060bfc6854c478022008c0f6816e931b089c4c68982954b4d0c4eb44b990c212e45524b059e4e38b41458f16931b05744c64aa5844e257482782ff205526367dc82ff1f6912e6430822b045a12e423482271a06342c17f895c897312e4552822704522632552c4b92dae24ea515caa51bd9233e08a834090c3023c8eb8861119d27161148227138923ce85c90fd05fa3cfa467c47911e6233a4bcca2b1d3e0a2c86b48f3845208ac113926511e6250c4bc9027203e1bdc1a6834312bd25e64a1822704524994008822b004625e414382fd069a40d477e895f0dee2b9a4bcc227045249948238703209d23ce113822924ca08ac4ae8231204e407c37b834d068625c2467c8cf127611e44798229002208ac3218227003e597405f8979097e1c0c074813b208e4164813903521160d047bd8387064e257a479c4790022008c25c929f130618cc3218737044e425a467c4790c6608a400880230c86089c49d82c9059a027494f8737095223fc4c18229044e4b4c0ae8fb91f6e3f1402d86f706ca3f1a430c08f23ae11e40088023003e049c0748861119e2c140b78c4711e632cc4918cdd11d123ce4678011003e049c0748229044e0b24166870511e5311e011801102de08a4113835b11d632d40428e51050e394a582c2290456089c04e893b06b60d5449e83430dfe499204ec229044e0272467c86108f208a411388cf160a311c14d893a988f049c008801f01d225e2582c1270022006405a84790c66190c11384b903da1cdc49d835b212e250a4bcc0bf0e0625e2467c011003e049c0748479119e23ccb2e89798c86089c7859059204e335425f8943070e422a479c4790022008c1138431253e3c2c7e28cd51969233e0088019286e1c142b380b708625972430d04710c212e482748618022007c09380e919c23bfc5148cb29097004400c801f01d20012420c22b045a11ec95295c108d11fc6370848325491f4608e96ba89eb11ec008822b044e007c27a92a4896b0d3ca8084b5115d0e261c4884a8b2302b4b6b43b18e9632c21c2cff51fe642fa19ac7a92bbd08ce11983f907ea23ca119c8ef07fe25e2098c1270452004400c822d044e007c1198b0519720e1439085910fe20f9c09883b101d207847808335016d1cf617f8efe866b1aac3b58f08826332e439e87f1045a08a41f482330b2201f44a181312b364e92098c131024e52fa098c909045a257c65f82d7092a0d4409883350fa11fc639e859100fa0e143908cb90466089c24d84a309425bac4bc8909197e257c4a1835d0fe2502239ec385197208cc0938011044e007c0748efb070e3c022c8cb0519725b5a1c2c233070a126c25184a1024e5a141148011003e03a420ecefd1dba233c77f4385998632e458282850466049c3198229002208ac321822d044e007c1db83e907ce03a46248efb1dfa311c780938d070a16442c68eef1e063bcc32c80b10ffe201c4428865262e1364782850726e10e1611981270022007c66180e9188e08ac321863318920edc5828cb9045a08a41f483e708d24e347808efd044e3bec1428f070e7a3bbc1c281d710c206a48c481ff07de3c1498b880d102248a44208d5119ca1072430c8ef0e6623fa39ec3a70b261cf478181e1007a1964713851710c24c82661c233024e004400f80e91e1d32fe48480fb12bd233e467832712c532e60938011003e08cc5828421084a10a40748011004605bc7778cb51972) (ReplayFast.packedGroup 6 0x2cc2434c4a105c20d04903877b0efa18e436988688ccf1284226837706f2224c33349c189420b841a082770ef2120c4e08893040652224e0c4830ef2128417088252482199a222c47f088926f67eb81c71d5924f6236893c8623000418844db8002136a499c511126526ee3249338932b016c9be498b87f259624c4c0012949260e000947892e3000461249618002508a4afc05b185125760698ca092b31794609495788f64fb21cfc481073d188615d862092ab078c68046618cba4b0a232c45708c90f1e33083c692a31b3c6ef494d8a564ec2062c28701890e0e2398382929358448df48599b3e2b8a1dcc85907710f5625083d492871de45a045638bb6158a49ec3f52b4924a612d940e8733059c1cc4927adaa36a2491c40729e5110620095ea86ff11041bf491f892e469248ec0351b0d0e56000839492330fcc8514907885e5352232c46515e1241624d8c4e8e3f0de438f47f1a592214231fc37703364afa27ac4830fe108ae07295ba8237046c31f847b254a1b5c27a822b044e11ec18b80e5137918fe31f811b044e2414952831b0906268c3b9897106ae238407283be920b046c36b86d9137923ae3bc968c8c7f046c113873d11a110ae2368364877f004400c8023003e26ea08dc09d1292046c48e890706a6233449e809d129224741d68471120a08a420b83658856574208dc8eb04520044115801906ca4184b2e96d7205e246408d8507016e1bf482d8329127a0eb41a184a1077d0d96475809d129208ac31f8947084204c41b288cd123e312c1d680f5120a122c8cd95d0923f18fc4a38421128602744a4836511d624f424484af10a21fd48c9875712ae566c48293e506561e4a31fc91f013a0edc21b8923127a0edc31f863b0452190c3a9874520720ca437a909092470edc04e863b0456190c11683bf0ea61d1410084a51a5e426423484810ee61e7a48fc09d129210a4217894706ca572248cc63b0c86164446681310ea658044a348eb813a25241f984011232251c47581310b22233248cc419013a252206cc03501b2498a485c0630caa424497b908291e308a44e288f121be0a3488f48f1850e0a7c87c4841908202723f8c6d725490c7e489878b138103b647880ed044e0c7c39e81270022007c074899d12b20d74ad9473d8906289a18fc1270022007c3f880ed063e25ac07f89c0863f0c7c0938019003e242c39e811f1db9242e18f81270c7e18ec00c8227003e1b5408f8f7b1ed63b7418186f5127a3df44aa431f8456089c24186d7063d2426116822726bd241eb6f835f06b6252247fc3a3086d23be06a963891db160c94448e988321034477484b88e2308a20ec5eb2bb903b6478952f11da049c008802302621074474884b02de03b421b8f011f76035465a48e9aa5e04c43cb8127089647e411480110032089c2b78705016e499416688e9125210ec6f3441d91e21e5ca9788ed11fe241c3c286d5024e08a41158019003e1bec1a1811f0839241e09388ed11e223fc42587972a5e18cc11480190c86007c39d8ca30ad20474a5f841d8e7a1072425d52f0ef200441158019003e12044258b4291ff54bc0988797024e1de431f82290032007c22591f90f12532c2a788ff094a0474481c6fb068923fe22c8019003e047c25393cf2b2a185c651927c91e323b4115822708fa0c5c04e48ed824e2396008801f0fe303a43f880ea91a73a4c1468ec091a31dcc4eb48c7883210044784861891a56043e047738ad226f239ec0d512a11cd62108ca8885721443fa919308551b9e66a8f0b0967334c39e8efa88930bf46b2442ba7ca58843c943bf91d6251caea8904877b25641a7896a875b08a411584a5119d0d96236846f128508ce06a8206841f12cc224418d9f9a3bc41818fd082375974355894c81db08cc4bb8985081623c204ec64301da126c31d87530236027424e849f090a08a400c8023031a10ac21681b9041e32341b2891f11d21d140c08fff064e0ca4ab143658452089c3a2836511da06047fb82871ffd0d96114834d04ba23ac0c08ffe841f083c3a2822921ba401412e8907030223b2107c90311d21d140c09004831b190c076849b0c761d4c08d809d093e112c114822d044e0eac0c68365041e5b5c1d686e7077e0ef480043bf87960efc86b46e7a2020efc80243ad8032008c0f081b886cb1d142029100831b03b4321849b0c761d4c08d849d045206341d6836513c624721d6c229044e247c3a2840521ca0a1c85d4365869a083eaab893a831b089c076844b013a08b41d583ad0e42046c24286330c86218434e95570e6a05ac3a28791117e1ec43b9840711fd046e04e80ed0936251c08d89270856555c4ca41238452089c85a971b2205046e24d849d12c20d34225822d044e048c08d83ad096e413a091c49b0c8618ec3a982850c6608a4113909b216642d425b829b21561ab414a87671cfe1514857411b8936190c31d8753093a25841a68285093e08a400c8023044e046c1468289024658b48819125223e10b43a192ed0372262c29885450ba5048e25b8a288237190c24d863b0ea60a143198229044e437c86e84b70536435c35682a10ece3a3c2a290d8813b1b9c076849d0936127c242809d120a2464484890b120e0b5c1b484730236240cb4e88e507f2210c4188922823708a4113834d04ba08c484d409d8dce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x421c0019029053e3f2401c84f1100e1efc0629039153a001c6a1851b1fe241d4676907e80f7000c8148161210e0a7c327932d1e2204ac06182fd01b100960128e79025a01ec846932d01c63c4203dc29f09e20bfc4a2402581c600947884033a41e41d2012c045018a40e414f932d211a13c417f880310560d8c09388b518b219a42ad40039f9219b40018033005a3c4473c85371169000e336805102c2421c69680031cf2062c15b806d00f6009483a869300c242442b0845f0a0e4ea46fe886d1e22228c5c788ad2119117e915856d18c9062e0018e790cda0584843903919d220343e38537129e22d48468f110256030c9b240038cda01440b090871f9234b4697812d0556062c0e981c703aa417c7f8907f000640e467488130f7e5c542838513144e41d42db94ce80070f6c15a948b00ee09ec1409075064619c4349851300061584848418b855634b40c5903908be14b483a89890a420ad429ccae320fd14b622f8507025a1c34a2987c888bf0aac0c59039025a48ac90790750e1a155c84641619f9205847c0904d08be41d44f48e79005a04b4a399039018a0a448148051246601e47f881c7028e35fc003905f0f760b0c3eb93952769117e82681611f023f24a3d85351e2200cc22f90390a7233249158e79205214b433d907e8a7351ec78880c30256155c29c445fa8f63c44061812b0a6a0314814845f0a7342349b287c5113e1bfc456909082c33f2429c807100d201d40398ff11cf241d481c8869205241340168147038e015400582912b8e41fc2ea905f0586518c9da868706fa42440b087d90ca914e67e48d2d119640a44c19039209a14e416282c31cf2417c2eac02d110651ec788812f1b06175229cc8cb2052014448e907f0a7241346968983207248cc83a8067285e0bbc518909112be51ec3a08f1112ca39e24afc28f0522257a518c68728c5257e73c8037806e417a48ed23320ea41344659029123a39e4696898320720a447e481d5005a016c28880930f7222144af85d4923b0144162853d0e81232e7e4886920724134a3d85290a6a3c4483a852d20fe19ec73c82bf008a1d0233dc29d03aa14440ac88ca8a5b0bf401c93451cf20a74097805d0cf60af482f852d110707640e9907f262a3f22434c0c52099156e193905e8a5f41fc93583278ed64252132c1e11f9103161328e79018a41d4193906b13d2421c327894d129e424484682ff0a5e3e04674880d112e4ce2297c2651cf2031483a894d21220c9c835894f211a1abc4f480450a4a01bc143822f04b61d0409f82cb016e079c7f8890b0a5e2032193c2651cf20c9c7c0813f064e3e0401e82651cf2031483a82870a52253484390910ab622043ff9229110a223c485937f1fe21454a20907e8ab70bbc17f82fd211a3c442ad8aaa864f00f41328e79064e3c4402f80c520ea0a1c4a6814121221954406922909e21a0c84682ef0ab603ba193c05f04ca39e40629075050e27b43ff88850caa099e4a6909084cb21a4843826520d600bc062907504ce0c9a434c26520d6196402d86790a3219448f287c9a11a19d637d909084cb016c0629075050e099484386790cea195467490911f02147ca5c4675805e20344429229161e371427885070ca73c44996908c864f14a47c04267864e0a1c13384f1211a194c38290868ca70a1c33c851914622214587426780b61ffc442865519d2424437f908684cb031483a85291f020a1c4f4947b2d763c4417e91e30ba903161438067018a099c1328e790a1a41aca3d8f1105fa04bc37f936b212109961338507018a1a1403382870ca641ac01e850920fe1f2496e905f04ca203491484f1119509961328d3528860c8c7c08ff100d24e6c9304653818a019c143867484cf031403382870ca639e4133906b0ceb253ca3d908d1e2208dc43487fe84cf03143298e790a861f2427682871106099c82f82c703ce02f2329c0c500ce2c9c788891d025e194c33a908d0dee4242593c0c5050e51ec8358b2710be5032593c06710d3221432a85d58dfe4242062d0870baa1a1443480c48bab421c3428287045e096c28385130a16143c73c906b20fe1f24062804510c6371403487ff1f02221469a40c5a10e08bc12d8f11018a141c289850b0a1e39e4835907f0f9200fc2ac8c8f10c50316788864f0d0a019c1438b271cf200bc58788850f9628c47c08323027a031c08f80711fe217540628092961f193c5874b278c9e1a141438a11161f22343524a11910a512c6748f8092d313c437b908c8f931a141438141027e3c447c082fd006a1f22133c26728563f22133c68500ce2844406886b04ce25a494a4883a0ea0a1c44182c725ba41fc57bc5d3032e2c9a441cff1050e417c4418a11101919d633a928b12bd2bd63b5905e95e31dbc83f4ae38ede417a559c00b24352a960648553249528a62138754944f139c27489e38aa2160c30949d7874250fa4e7c00f001606fa4e2c04328a121a614f942c8ccf036c44988db272d111610188931049039625095a105c20d0413b88690cce270462580e5104a11a423d84452836565c53d8b2318762cf2222c4a12b420b844e08c4b138a2acc25095a105c20d0413b8667240e11144e08c4b161e4f8cb3249c589425684170834104ee199c43480e5104a11a423d89c118962c8a072c2e118961284ad089c101ca) (ReplayFast.packedGroup 6 0x14457b943115c500de0099087006e40a414f904c806f0a14028802f207201b400990870006010c82682a9006e417c83f84c3286218840cb859d0ba62f8a02fc29f006e010c814405b8026421c001906b007e010c788844920510146017800680670ddcabd402f8026421c0178293209900be001906b0026421c326802f211a413401990751c1e19d2019d04d00a200cc7c04051800641ac00990870c9a017c8f28266806701bc4349029209a010c0099087000641ac32694b9212247949bf8063111e3fc48fb813f1a7e099405b402f90d240a402182270026421c33c800320d61934352888f111a47dc442824b1e2200bc83a8a2f0582413482f8ce9267a3e047f8813b0d1e49847e4884f20fd00be001906b0026421c33c864d0d4a223c8fb824b1e222234508904c805707a461c4025907232c2009c7092131000e0098e79004a421c00193452071000e826802b00060094843931520fe004c73c853d005e4d440cb85d31fe20314814947720be0a3c494402f804a421c0098e79058a0492012c0131cf214dc012402b802639e44f48525004a421a009c033210e01447f8801320ea01e49194013800600cc843802f205251dc82f8d2d009e01447f8897120720a540a5931520fe07641138d2f0a22016c7c080710d1e004c78880cd0056358493b87b90b3e221498b83b70386084c9638535290d016e01790290066421c6968003009e01447f8897120724c5483f851128ee417c14a81d9209a1f2c09694c7102501460018033210e4c5483f802f205251dc82f81d900fa05ec0fe805120ea174c0cb918720720ae453b82a7209901460018033210e4c54017902928ee41fc82f8523279a1db484a402f8066421c017907528e60142017c077000600cc843931520fe144402e802f00b63fc40e780930f761ee49149267270a19f484889692099016e4349039000600cc843931520fe491c82f805b212a14d49e64077853a413202dc657005e22ec1c382a1295500ce0018025006627d484a853300f500ce0128507000614cc2ac855720fe3c44846803320520a940ac81c5039e038c7f84033806601dc81c4033804a141c00186790532016c01987bb0f7248a4933814509be14cc28f85590aae41fc83a8f11211a4e1411b8ff112aa40a20a2c00313ea42543b4907f0b1e5264092403380660496434902881c7013c26f925080670094283904d132a3c442ac800313ea5264019909480b74134012850720be1a7403e800301c63c4409280250a0e016c83a805d1ae201dc8144125a0720b444059029293e0c9a071c0e320bd01de001866d01b201dc82f40e3800615644fa832680ef01dc57840d9856a1d8203bc5330049016e28f802580064f3484a876b00064f3484a80252052521c019c58f00f5009682f802500064f3484a864b009e016c019886920720aec8268e79005e01dc2c79543211a13c417f88032452226444786c30c4a1a9203bc05b057639e4017904d0066000c83f80771fe201640e78d710cc6194a03bc14b19f2078c03b83db037e18649bc858b241e1732019c05b00a20aec0198e7880b7016c73c886920720364019c51300650366012800301b2163c59240d980064f3484a807b8ed241fa02dc0030c4201464349038804b000c142802520be014481482a5051a39e4310903880a319b43b04025850a000c02782ad05460a5c73c902920722714336948702d6095a001c0032099001e907903880070094003902900a2000c7c08161210e016c29d926b212a01ec3a04037850a0aa401b407b85822bd2016d07f005a2b8a02dc161210e009483f80072052016c016c4c30059016e29c9086805b1da484a4025800e40a40018f8102c2421c7e48d2d1a5e39e4016802500b641d403d85070a3648ac83f85512906305a03dd0391cf2421c03d80d90d22424202dce7902c2421c28980252072016c1558fc9005a001c81480031f02036484886fb211a35ec092870c81b319e402d8051065247943e786491e2242342ae8315181d00960b0908705563f24016800720520094846864901b2424433980e320ea144c386805d0d4a049609788911e221efc865938720fd038e0018f810d3201ea06cc025211a058484380072052000c7c08fc906620ad482f80d920ea52e42908af081b30aac289867726ee2b0203dc51f076900960b09087000e40a4028895320fe1da43b7909520be0ad44eb400780063e040b090871f9200e414f800701c64234012888f245237144408f1105de012c2ae8c0e804b39e4843829f00f6009483a407b818a40e4843829f0d32036403d8699067e1acc37a40e39cf2031481c9087053e00e411784f1100e48a43df888f004a41d434c80d9297605143398ff121220cc498892f881b3141c1da40258a2631e2003c0c52072421c14f8045000e48a4447802520ea19dc06c94bb20be141c15d8740804b01cc9704007853e371444084f11e220bbc846855d25dd000e01280030a6e39e2001c0250a0e000c81480c520720584843829f1f9200e402b812d153a35c400387bb0f7e3c448469229112219942ae84eb1102049417790950dc601ee8488673297500960019029018a40e40b09087053e3f2401c802506460cac848807b211a13c4914888f01c639e4096800681c70584843928520be00cc06cc6772976143c297400782c2)) (q (ReplayFast.packedGroup 6 0x155cb6a426789421094ac342658342565c0fa810d0222038a125c5a50b42402211bcc97174508b608a83448453402480685a1201505060a096b8844f1954b40936c827704ecb05401180222702109c0110ccd078e0088444838700443474191802230aa0bcc01102f1062e0088c5682c3004462d40dd802203720acc0112c1d052e0088c0c828b004460341318022250a092c0110641048e0088b128237004442c410380222602078c011127d03b6008892e81d3004447b40e38022236a06cc0110d9102ee00888a0813b00444494061802222a202fc0110b55016e0088644804f0044013402380c64c6a00cd3270f11004600c8709044e00441149264803303c400c401f91620a4414e8f848033006404e82ef0236413a00cc0190022046c1ac89a28033004411482272c5a048c47890df216a0a1431d86330032008c356929d0a0e1514298910b223a444ca0680670d0a217c933938509ee4c34803859f224a079c99f401181b208a41138011013a11ec17792a5023634348278841096e1c0c165401180c20364071801f00b62344074904f0022017c474401181d213d40088023044e03b40b78fb9196a26dc36a8cd5017625f2074c0e901db12044db88370e66272202fc229044e0fcc46382cb0e06017a074c8e9136e25f408d822701761b5466a40bb88e212bc42987d5040e057447c406180b6267200fc01f00b71dcc3cb80f0803f267400f80e301b208a4113805b0596164403088e1017652da030c22701da13d447288cd096603c407487031e15016e1f9891308e208a425788510fea0c7c1b2896a803f038c4ce863b0c8601843a9800300b613d400f8745128d007e2388229044e040c00f901f205a411c25882f910a2210c1e1898e803f03c407484f5024a007a074c2270e0e335200fc011044e007c0748efa824b13d4008801f05fa0bfc0818f0b01d303a41d683bc82071b541df40f189ea0044113801f209e40ac08d82fd05fe3c4c84786d501e103963848ca281c70394081848d013a038a081c09d0262123446a8499092e24341d6896281cb036427a848d134613d417784850c7618cc11480110046190c420919108f612ec212929f0e6e046c3a98cbd1b2e326c6ac8d9b07160f244bb40e38926261206cc0d9119203b449d40d9926215ac49a40c582ba3f3a05dc35d0235024e852809321ee0a2c7684093854a0a3474c407b84620e4a03bc80910a1018631d82290c8608b42519593198d017e008802328be10840b8890880bb02242778e8280a3464c3fa80510419016e31d86430ea6263400140598ea2015e3a1800280a3550464c40318aee17942e8402f894a23aa016c2411b25004e66f804d0b39001e16880430595000e82680070026421c001906b005a146473c850b20ea01bc28a907f0a0e017a003c013210e000c835802d0a3239e42859075129a4244283805100de145483f84c70062417c003902900864134017880d101e204444b88a30fbe4264383908d0d5e4db478895f9028231a415b935b24c2071481c8fc91fe2088419483bb00c600ec0a386ef03221e940819196805f004c843800320d600b428c8e790a1641d40039029209a010c018894d00de145483f8507005e16fc7f8890b20721a6463282b7076a31eca2a80bb18120394a0b402f8026421c001906b005a146473c850b20ea141c9e540078062417c0168507000641ac00990870a1641d4028851520fe146473c802f03d207bc7f88fc924ae1ffc4429443000d00be0168507000641ac00990870a1641d428c8e7900de31a4788904d0026421c001906b005a146473c850b20ea253484885070c9a00ba018c013210e000c835802d0a3239e42859075129a4244037851520fe141c32681f318d2413478894e3205200bea2480c505fa200c81c882b0d3225041da8f80805b41340168e79000641ac018805d005d00de02492a8805f00dc83f805b0026421c001906b005e193435286770a4e41d201bc05b0026421c001906b26fe424401b9039005a39e437d908d0ede417c030805700b23e047f883db25f1018600990870ed242543b7905f006e40e40168e7900b6000c8358d691f920184814866b01b1018617f8d64806f00b473c8013210e000c835867f0026421c0168e791af601da016c02f0026421c8268037207203148148541005900de0178013210e00dc33b852b20e900de01b805b000641ac00990870c9a1a94001906b00bb004c4929086806f004c843800320d600ec01e8fc920520adca4f9095006e2bd202dc013210e4134155829f055239e4814905f006f130c84a8013210e00bc2a0807a805f00bc73c800320d6004c8438cd7006d014600990870cf2001a01bd04d111e21ac3dd800320d600bc73c80310026421c155937f153a42447c094b920ea0f4c02e867720fe13dc9d6859f038a17f430e9098805f000c8358013210e1934263802f207201b402890750cee00dc02d8093125a4da47e4803b01c621ac447937f212257e4349833121323c44140827f1f02187403080c309ee167c2fe81f303d21364a1e886702b62c22071c00320d6016c017903900da024c9b48fc90076004c3de9086812700bc81c805120ea413400990870cee000c83582b72052194403bcb2b2119016e0099087005e40e483f805b05762b8a02dd04d20fe016c01b8013210e) (q (ReplayFast.packedGroup 6 0xfc2364c6df0d9e016a27dc4fb004d061e3a7874d030d1b0e9da86a10a8d1a6e246849716e90ab6156896e89f721c49e4427589f609d434d41a7803a15fca6d419d834e0672359c6d723a91a661bb88ea8d2701bcb38468f8a9e18f431a8752835b1864252919f043206b40914687880a5b22342cc4f0dae1e643c38457063253a405f83a1036119fe0818638833b0674013467d80ea009a33dd4df25f518ce314879900ed09be13782cc80ef01dc2b4807708be18a4a97863301de19d63cb8f128cab102c0ae939280ef2f5c314845f01f22eb45f98bfb00ee195456f407797f603e45d6846d00ee2e642c88b6f06ba123406a840d2cca110415382a323a221444298857178a2a840ab86e52326206c41987d317fe0684366954d02721cfc33a872100be329c13c823107da10a459d4675906e37cc2268be92d16022459d407781f22eb423680768cd725841a24591a39e1cf433584830daa475402482e104021644252943f11d631fc38b80f112a2016a130c35704c10c1640d846d09120b5c182969a801306543ef80088ce354445bc466d88624d0a333c7451765199625095588cc712741d646578c760d543a28b168cab2a6c3fa83c28ca701140ff4651991e4a8a326c25d067505a60b481f88c8b1aa429695aa8c87559c309463b8e8a345a319c0d516c918a6601856917e918963bd92408c4308f48c645b7913216da2eac5d50ffd0146028961c82b701440ad400980a200222eac0510f4116de02888468b5f014431445ab80a21e8a2d4c0510f5512c602887a480ef12241ab80770961167635e808f0cb611ec4ab82e125662be436582bd0d1a497c02d877b07b1164625282010db211fc1708d9f287239f431c80e701e246d449c4133a7ca4aac099458b8ff64f922b5d06d0ac71874832411b88fe046c11e86cb1b2515761b496c88ab7129463982190332048a147c4a3051e031c989455782060ae22a2c6ed23a114ee246846f2a020d3c8c545398e8a24f2298c37108424b6a22fca610ad2294a221d6a52d4d0efe33484e2877b1b44b85425580be1e12028c255139609544ec82550a62267c02888fb070e09544dc83bd0a62267c02888fb10a221548c987e72a9a110c4bf815d0816159c4e189ad077e1d149ef950113a2264446e89db12d9110e12a89b90daa517a1dec255137209544e1891500a223ec298899f091a0e1c42887f51ba615b446e405184aa14c44cf8471091a01441f983bd19021f048e8817b10a21b943fa919327ca5534a9680f50e7e1d144e889cb137226442f485d313861e2c4b691d90ace483a1dec05107e609542988443133d014612a8531133e0ef449b841700a2110e22188510f81110e12a89150a62267c0e2848d23265534a96873f0e8a27444e5899108be591a028c2550a62267c1de8937082e11c42468c810f8247440bd88510dca464caa6952d0e7e1d144e889cb13b226e44c885e900a2174c90794550d32489c366805e877b095429c8991088625b429d88dd015a0ef448a8c2113850ef612a8531133e0684251959303fa0ef44e8453b84aa14c44cf8471091a0d5c07c8c75096225fc48a88510eae06848c989d12a9a186439f92fd1395110e12a8539132214c44cf8471094209ac29d88dd01f225fc221840d122a4744b4586e527a914ee12a844316662452221c26b04aa14c44cf847125b60d941b884428a730954298899f08021d14430453184aa14c229ac47d0f325332299c41f2c5d14c64ec97031371063e238818f190114be0ae8413237114b605492b1013e009a074c61901d20872291c46d1885132606381f7294e00fc013445f836a06a44734443881a25fa092d43307a2049410a43d18222043401343bb894a048c10a43938222110a194c25d07a109561dd856f0992148c3a18255132e266c4cc85db0b52269443b87d50652243c1dd87970ae6532ca978ca310e6235c235894b11ea23bc4bd432989920eec2b78393132d095612a8523099214b42ed845f0652244222fc2552e06117a296c56f134e5c0c4d8445f8a4615bc26489b112360e4e2ed832884ab148c3a1856f2e3e05ec1c9887b10f2212445f852d0bb2095464389b1120214bc22f88e28a5f53b49e3897284ab127c12a80028a5b293407a86170ade147c4d88563138d148e29185691369148e29185e50ad226ca291c523077615a44cc452787962292291c79d0a43185430f451f8f36187a1ddc5690a3e12341dd89b50c2a148425989be8a4317944d9451f8ade15a44d340318c2a00c228ec0950c2513d627e921b0c56002c27344eb89ce317a26fc07924310eee2ed83ba89b356540d192fd0aee131e2e784c38d2a0ed225bc4e509c6002ca1d44b38f2e187a22fc4c709921472224c7550005111627196d50cd21e121e9c00d09cd0f2655984e487872144b3243bd8bb20ef21dfc5df077b12341ddc4c90e8621f4a9643ad8f3a594a1c9c4c90e8616ba1c3c4190f810cd63fa87fd10a2230cae887672a990cc605781f686530aa443c88bf2a8d0c9e3908c608643090435482d2863f03e45314315891a0b5c237833485730b842268377063247540248026855b0ab48aa850d22cd0ab628c851322890aa63a185a8854f11b40ae82a3a486081a150c401080e0fec5444297a0a2415c2859052852b011cb348170851f185c0a28218851b) (ReplayFast.packedGroup 6 0x2ae200dc26512da006c545897718760454a0d8bac803725b421e923f04ca25f44bb8115283625fc1ac801b29ae03124bfcc3b167525de21e923f08de12341b6897692fb15b449a48f596b22e844b68b211526103c21e88f492f70d641a78b0092ef2ac447a8ac692db25b44b9c56d1799259624c896492db11c4132826b2c7625b4116896f8dca47424b6c2652c7615b44b5c26b12bd25963fa919327ca58cc07a817b2b1a575c310495f88e20d9456a42a986023bba132d63b04ca2a4c5c182a92b36257a132c47104ca566c4b4896512d50996132856d17190996132853b0ada2fb24b5cb730eae2e624b4cb4f0eae2dba154c49717ae1d0c2ef8bd10dda1e5445f887905522f3427785671795259624684af10a2464ca96853b2b362fea4b1cb8312bf2b3c6108bd092b71d8c8574957892e560a4aac06304be01424a8cb0d06d22c62132c26515712536825877f208d252e1ff836905ee12342378387054e2144179884285ef121c23784ab10a605741b482f691eb057411888f51f75251e1188ab0860b1f54182820687072a3c542831515150bde41987d5040e0e341c8830305ee0e0a47ad4d72041237e3af95708f7310344a346218942237a1f8c82707e10d262118621047a1ee41a482e302c5131e2639594891331bc244416790661ea416a816689ab123426a8b990e8653f4a9644d591762cec5f4835309a922ee3a194fd278d1fc624188c90946566c0d0842902b622ecacc93188b5f08d41c7c755273a000a1b6c7f1095d09966108b6a82b702b4214826480a3056c2d7805106da0e3a0ccc2e10331067e18e814308ba0b8caf483e6833331c459984a5022a06640cf88f5013a538247dc3f52ce9059e24188fa82c7058c0b38026831f10040c74489aba212bc2448ac2928f105c58647c78f8e2a0c07e8a64928b0924013494385ae0d3c8d343c18782084249cc74507f624941b4950e926b2a5c49c8935152e15cc077879d14fe2afc4f5494181de1e74789493f884a4d0a49aca97127224d249dc56500ed24de2448353126d24e6a978a98926f0ff42554935952e2a4453f857313d60d7407780d51e761e5c54c4931ad6e5c5a489c91309f924be06c91f8925b1a341a2492990a210044634315869e0fd41b48314924f53c4b32492588ea213248ec43705a5246e1b883b28ce31d1433849158006473483e876321091b76241878d28be06c2016c4830dba00b2489cc170d211a6617084a10d312446b7988a719251a46348920f0689243e0ae8ba4921b03545a8490b90e61c1ca2f4909869a524a480c4212c2d23ee18c92110f1923e615a952691cb0b9c47243af88ba113c1d7436f8ef20dbc0c5437f86fe5a6a47bc3df00ad23d608a90b118e123c63aa805691df11bc2368b4c91c71b7c471854e80f7104c239807a91d7027435948e98de64a9a473c26b059d2396250929291c70ba41a148e1821e044c01348df84d64f1462545578002155a46ec43d20c2236e536840f259d2366380834491af337ca6b859691ab100c19448d1892e5afa45dc3eb07da11741bb837904e609c408188ba919b153c35c846890fb002c43e459d8e0616720c7c491031d0a9e20582a68a5f11d4297418589260612359c4830d650ef63cc83bc827701a409d48cb85c2312a39ac4a10e6921ee093887a877311bc1dc43b1891632020c2c1850761201601c8804831711fc0c5430b824e0c2a464c4830dae1e32463c46f189922ee04e831c8a9b1534b7b48b1825e39aa337d1c92089091e123866f008a0b32456c2c10cdd22a616582d1114b010c05b455785c2155a43bc08f10ee2092451c2a5216922863a69678913f48ac64e831891330aac14890f891270aac14e90d290b321642e948918d52016a441c49b0c4922067ca8ea702523cda2abc2770aae029c234487d801e08fc140403785c211ec01b487b811e571443bc6bd2bf9155e1bc82790aad089613b822490db03fc557486b81c607fa32dc65b18f9055622e815510e121a606686b490cf18bc8f34861847e56ba42fc0752402488c16848598afa1d4a424c5771092211c05b4849808a01042cb484780d601bca8f471f8afa1c7a0d7d20f29be0fb2019c1af00651c7e3a6871e8dfb1bf4168484190e20582415cf7f209604b473b480f8002184a01bd1f3006e0c623e7c0fb0f9d03a600e800f2d0603a2405d3e70639200e0e68e4e8ff701cc03482d08fb30b8423d952923e507060e08e4f1cd6075c738455f8c06157a3ebc2e1284e02e402195ae8f9f03f45ca47cba4024ad42e947c9991e48b23e3c0fb01fe299a3e2ce35052638aa364c6250d911ef635496868f4b1e9484444fb824213ea3d1c7bd0f462b323dec0fd01fe2af2335c2e108fe50e418c93e90e16323c124866a8f77016c38089508f7311fc6e445cd89c619a449340798aee173403c92fa8f570d5c4ad47a58a1641da3d1c0fb16fd1e8622b8f8a898f068c30c84c725b100be170802e8ee71dcc3d0850b11b11e8683885191cdd1dce83190670a2639b23b6c2032b951d86022804f03ed1d0646f8045052d13ee27d80df004d1cde2178da28e2f122ca58470d93ca279a377c41914751b7e35b86d1819a153a150c6df05421b4236fc2a10dbd1b8e21b90608dbf10642068a868da32a342098b9c8d9f101c588428186f618dc14046cb86e2)))) (q (q (ReplayFast.packedGroup 6 0x229c49988888a771294858821489ab13544498e8c89ab447c4518eaa899f010cb6844a79d3a2264b55911e892b072440144898b3e23c2242c2e9068d02d603680b488431084a7a446f90b2173a1f3d2e904d10f463e389dc8783133c72f41c3838607f219ed501117a230446188230ffa0cf21d1c10701f6296a1c9c6370f690e1e23e91dc86f728a402b436b8e3a0dea1b1c0d51699001e168800724c10d365a49716860f1d0c33342e58eaa18ec00142758bd221aa132c4952a5509063e2829105563caa109c5e9177d07c6aaf94d10e1506960458e64833f11349f0419d9a3e30441528d0282ab41ec73a81d51f89050e7e08faf039e393a092c04f09cd028e764916b053243ba008cab9128e2b1a004c56d0022028c004401180221344004409d801605ba008c00902860b84191809d038a0bbc09386d7002258ec21b812520b240f436e828506c620a444b8622829b07148e24143979a02745c68143070e21444048ba882872e34246809d163621448c9950117d904960e28265175502762b6809c81b7115c22e842907cd02760048483126a1a1404e40a583fa0e8c0fb409d80120274051c92b17e1027600489350dae027439e822f002256b40cc80a317422ed4567874508ea124c1b480db1931028e5dd8ba700122324390846d0e8a59d445c954c8023004408988eb03c61a6204ec0090dae028c052869b17e21b7416a809d17062e845da8b2108ea1d141b4852e813b002436b80a317e21b74171845708ba029449a848302862b54a198125029a002c04e414d863a115cac9838e814b028c49a80090dae2fc436e80211192117422b82e30e42053456a81a12b360e4c95681250426038c1f980a5063607dc35085d90be61c2490d84d5170622ec5eb414d979a050e10480a30f722e34238848917d90386a80847506d2036e0b388bc814700240a180e101b6028c49a80ad0dae120c1c7819d029a2b54ac995950c3211541e894332af615fc0aa85d10bae07c42f6885e82ab56143c6414d8012050c070893501b6028c1c7819d015a120c10484a717e217a401088c903ee1c04384814d01c6067c39f92fd04ea181ca2c805e8287002436b8483063a115c0518935071e050cac98ad48287002436b8483063a0b8c172831b047e0904051893502861ff44618bf106b2016c353819f0f261cfc9ce86e5033a09d42bb80e302a9028e0048935014606943f88ad502861ff44618bf10b720c1a0d2c1a506d50c1e21483ed01ae0d320cfcc9911861ff40a1c3071719028e49a842900121fc405686d709060c7422b82e30286028c0cf436d80b61c3cb5e436b833602721acc72911910d36138809c801315b4004433d89320b5c37681070f520f0419e414b8d9a052a004c00916cd02ee3cc95548013002405d89a917e102ee05d8bcc844710bc89d40bb8446071405d8f8d08de12342578851232657845dd40bb8176088c1a68b8d022a506c246846f083212bc42891932a5a2fca1a6c34f1916566c5f94223817624d45f6853b171a2ccc2d740bb979a02ec56a82230ce22eea111c009073e2fc205dc93501762eecaea8ad4817724d411180bb171a0d348278359165d02ee49a822300120dc42408b8d09420d3491f895f04ee09e45978359207a342c991927b000602ec82585710e0e517c3af85fe869b10644b542238012123449a846f06fa0b5c1a78bf110e6517c35e86f90e060d344a69049208a214442986eb0dd2192c42182230e2216ac4558726869b0d3c2378419115d0c1e3c58bec801300242b68b6680375c0c5d34009896a006c004879908fa5c0c62794f9280a53a42428307171a1d141b4847305ae14bc59743078f3255dc35e884508e62b245bd8b1905ae08c41a683071032207c4ab8bc0860b17a42bb8567098d00262b68bcd001215b44938bba8013031400d80091666565c0ad959b01ea15b45978305171a0d345e88bd705ae1d0c48f430586da2e32004c56d00122f32082c691243100262b6840d0012031400d8b8d15aa599461b896b0706257c42b85e90aee2cbc12d881711ae08c41ac895b05610026004856d081a2f32004c01b001225ca080c44d199d035e1bb81652a6900260e2849705ae0edc239834f10b6231c42888530fea464c42182232a020dac56b834f08e64f941829633020a040406b80088a5f1ea441c8686896b15b45d34383aa221f021b6c34f18a62fca062c56d17e1006e00d80c52e0611f43cc88450f121c845d389350a5e20c43fa924f15a9006e062801b2e062eea062c01b018a076e5ac8b53124e2d3a062c01b018a2e845458b9f030b579c1c340c5818a2a4c0ae801b176a0db421b81db170620b40c241db8e8a124c1b483f908e60b5c4688843107220c449183cf0a5e2f5c0bd8bcd0e42186410c844b106d06165da874509260da41fc875517ae44040c283c3107103161b6801b0706252c205815d018a04542528bbb0eae59945e288550ace4af43f38bb902f617840ed40c588e603121c1ca8f06d2121c23996650e8a0e0c428893d022a1294b148842878711cc41995650f510db600d8f8d086e593c00d8f8d086e40f41b6856d253211cc5dd836910860f0a1b6c2f305ea0bc4780905907364082132c17302ba3eea062cb7b096a2f0200dc90511ea099400d896d091a2d3c2368a81081610f44b4836d13b6) (q (ReplayFast.packedGroup 6 0x42a0c6c08f0d7a0644101841f23d6002c03980692df209440b78cf12b8a28044ef8a0502ba35340c6441f840a080420f811d0402080c0c894d308a201cc0348c110aca0ce468582911a0d0ce61008a79156225d458c419d99e214c400580a68323191419c8431084e0644231849d0d860d0c2a5807326a6226c34680a7000a351c025863f033a2ca2361c49d08a25862322c4510ac918feadc81f30eb515963ce94f88673127422884ba8323114424e84bb032204f6089813d00090646218842d011e1af410182050322118c22880f51116009c03980750a620ce418c92c52b8a28046a6895d18a10ce62188427085a0fcc101820503221144100849d04a21b0c43b85ed0bea0ce4260895b0c6514c667893b5052757646178c1905263072262c46100020eaa1bbc47b29850db61b4815d2ccd0ce6b818ae084e704c44b4897c826304c413995ad080203e451f4273826225a413989ef081a03e4545427382620fcc13988b90f7211c4206836d169e0ce442887ab16e609ac25080db288e2b1a19cc40d091a1ee445c87f5232654b403b959b158e59dca04833886db1234238835d01aa54cc428885323261f545d5952d040e01dc0ab8212867310345b94273826203e420b8a1307e609cc4fe85311466308452c427386e22ddcacb959b188a3d7407a8273146629644a193191aba288a098ca47026203e446b4131826225acad6413192d22a4c1f981310672036e250826b03425a2ca7a80db06f2045caac864501e10ce6523833916b203546f18bcb094209ac07c8ba108ea2b3c24c89650fd6081c5e9815704262f5c3a185db000613140bd8c9101b60de49d19558867309ac31f84a10f7a232c656967901ea048c39f9197159d04c652380f917422e0c19c896312d22a4c1f9837717a203fc3768bcd17b2473ca8088c10f6604c43978bd28263473c5e887bb0e7618d4098836d17ae02cc2b28bca8f771eec576437797b20d645e943399706125c5238b592522035416b837710420ce45e849698832104c5d0896912d703e45234969883225ca4afd2992b5a12ba4adcb0d2a7a2c62401c5e9100521fe22691c681330264056827e8a7b14f402284e8909f1854a7545e38a2a213c43f85e292af41e42d190708b7312843a785b8846711dc119494d8b3e056a4a5c5f503f9251e4a3829f054a307a4a3cc31053a36324a2c6d32d11222635e86d3011e222249ecc8f2bf124ce5ec89238ad22f3a232c0f108ca0d1a490c57317b123ce06a8aea916340f44588f008733112ca0f437588fe10bcb2f8399120e1a9c1ba8102896b23cc17f83011e31056e0ad85730012300a0adc573001224843cf8923096a056c599838e82b7248c004893302b63002499d39d0eaa44941a78b9a82b7056c4bd8c52924700244998bae832f065c5c380029243248c2b98baf180611b42468c532a5a22fc41d893318022dc40cc8b9b124224e459f815b178d24ce3a1840d07062b820b3c36902cd248e2b98008923f000c9018763025a39ca488c559293923ee99293db0ba523d651c8927147d23ae5ac96b5174114e61ae8b4f0a722d4a463d291118d239e5588c2d166923965ac9603148d235e3dc8ba108222c82468cbcb149e2b446168be0918f291c511834f146522e651c840d148d22be5e5840d174522ae381880a914f41143b5904a86772e6c5fe878f0675193671e8b83176a2f443268b20914728cc4fe972314b122662158ba92b622e7a44acb73124e2dea413d28128122e4a2adc6170ab509de2508277104e381238dc71b0de61d423bac74309321dd23ded67304d610a43de80f090bf09acaa9485987f6598a1bfc35116a90dde40d837e81771e6405d885886d71de41b5885e844b18e411241b9837211ba0b4c05f27f904460b48110844b080425082e108f647cc23480e701be0ddc0918225004d224eb0d9697244d222617084a10c4a03c417084a10c4a47a413c855702060c6243ec6d711920b84b3981b090d7104c9ef485f88fe108c1d0816306e24ffc70289448f9f27fc42f8ac487471f3c1d146c985c211ec8f988250d91217e07f80fb15b12166b2994e908ae1f12422d4f50ff622a2418c3f510610e8e1d18a348abb11b4204835f09550fde1fb855c906311b4b154829893e530240fc44d2df5206690d94cf00ea0852401c1f903fa026407147ed8fda1f020c5c42303151fc636b86dc8f8f11b41a9954a84933a1c8c641638846058a009c2490025136630c84d88def11b447d4699849221f22cec6f70b3918de23e863686d7080c34c402f840200ba0a9c15306d51f16241967a834f080c0d344d98bd2136200cc77b00311ed61ad901e8e4f482c64c47118e222ad41808f1c8e23432444a91168387070c0ff470f882208c41ad8ca68dd711cc11886ea8bab06a48d9421f8852239a01dc03b043e175405846f98eae01da375c3f72ce91ba6225963e833717a48e940d78336035a263c17704064e3a198c36907ea057a0b2c757143904461dd816503f10436aca8111021a038c0d185e9066215dc26346cb91e2117a34dc4292b111a162138aba8ccf566c03b464b88ca1aea31dc0d5156d18de3cc93ec82c70dc470283a102c5188e03895f08743081447240138742004a303c8f100ed17fe25082770d9516e613c86ca80af015c3144489891218a22d5d6f31222) (ReplayFast.packedGroup 6 0x1b5c24180f9176a2b3c5d0847502ba0da425c8b83091e0634117831906360b5406987f2831b0da41fc847507021cc40c644b98b222f32107c0f9097218941fc83690c622d6423980d502ba083a318c0f92d42570a312cba106ba2d3a133c267178115165e5823717720bdc5af40cf819e11a225dc38f035a099c5d444b9976a0d745a9444da5ae2392203c0ef1dfe1eac5b34329804a2f1c1948bd907fe0c7c5d7846d0723570c5ec4329804a2f641948c3b18050ca61328ae1105a2e6c0128bd908e22ff45e383ff0a89009613280250f322b845e384930e8a0e445fe8791117e20ec2038003071e20b44148b9b260205ec3768cb10652416c5d796e1167d0e463a284070926298c18f8baf02ba11d41b4898b18061e4445e88bf10661f9c2268bf6804b09941c8802515c111365d78c0110d6224c5f543c396e2034c18e91fb17ed00965e389cd175e59545b8802509722e6a012d655139a2f1c2498b71175e0fe41b4815d093e07141c787450c3220b410c8a63055205ec1e18024872300241c889a901f229721c8c4d12e062eecb818b672e062e9c23b80092e061eac23e836907f2057410387ef106a0e44390878887b35c0c0048a5484cb11341ec82650976592c312970317761ebc3a28b732e462ea2312d64b041203e465288a289772f1c1328a6301f21892132c009178e189400488fd167e11e45e3818129f22e6c3a288d5107e1ff413243d9897600241ec46258f5e2eba25dd5d5089a2ed40e28a3f01f22e7c20586e2889b082422684bb2baa2ed451f929901f22e7c58d88510fea4a045e044bb80121e7c226c79907b357545e3426584ca2ff20adc4a902b50f5e3fa88510e2d04f6734813d1f71083e249818d041e081a154c15d01aa3ee49d98efe845b09ac21284a1017e5524227822c84cf54042208b7a84231a4428041e3a42e48620e3cfe9038e3efa0dbc62f1ec106961c99318822b15cc08a41838306104c2088a7883072c3420d8a8a822b00240c18b3f084a09ac08a873f093a55249a3844f02f6312c46780f5130e2b820c1d18f00122ebc08a873f093a060c227847b16e208c40d2863107ba11341a0834315c203d437284992a4a4f920d2c18308f60a14004918f175e0454a6894d7282e02441f283dd03ea2a8c2078c4083070a14004918f175e045424e94050976130455183dd07be0f5c0ae8c7115c2060c00081a50122576c92d9416834b534417088aa830712742608285175e11d439f92650e0651c45b88cd50e4e081a08ac573042200242138aa3231e2ebc21283f3093a0454570815d0932060c60181b7034a078ca2341a580122ebc0ae8b71034a557ca6b92d11f8a0aa47dc41a580122cfc1188fb50ae206920dbc1b704cd069659f8beb26ce06920f1c27909420b8423d81e30c4a19fc1ec422d8e020d0a08ac11527b211341ed844f045a1c04a7c444d894204549ec83db119d0c4e1c992ec84cf0844213918f2ad2044c1f842118f7a4a6c22794f701ea128422683eb02f62c5423e80bf23be099c410879d167e2b845b8849904221fdc3fe88331186104464c9547180606a4551815d11be0c4a410c0bf0f3a4a6c23e918f175d1ef638080be896b12d479843f189420fc209bcbd90f762a8c07c8baf081611b43de896f026d1ef607c87bb17b22a8c41087bd16e22ebc2058b3f087a02141188e6b282e40823decbaf17b22a8c205846d184e1ef45ec482197b21eec55180f9175e102c236835d06be2dc459f87bd92de59ca3ddc0f9175e049c5ec87bb15c204c43de835f167e09ac21547bd891611b425588510fea4a045fe47bb824e03e45ec8baf08da04c44b787bb06ba0d7c5b89673167d1eee07c8baf024e2f64098843f180221448c981a118a6553403b873f2c8d04de07c8baf081659ccac68b7101ea0d7409b808717d6159c5fb47b9aa022ff23d5c0d514a91d6e06a8a4a89d713ac39dcc5f009e5c1a367c2cd05a60f745c846c38d4e2242150c173126a0a8421b890f1f9d1a3e2468497170519563a28bb88c8b2dcc1ab8ba08c7f2f341ab8b8c8b8f04c45e18471095e21644284533948e28cc51f8a23062a28e2298ce3d148e28cc1a98a128a572f345c6938917750a6692684e5008a07ea145c29921d60a2c8604299854a0a6484f451f88321b3a231c47f12350ece1d983710875107e87490f30b4e3ff2125c24b22650f062d085a320310db67f78e75038e3f1219ccfed038e3f0a176d4832d85050e0a182ed038e07547f542ed9ce2072c72d4293884652120b4c16900b5084e0b5821284a330ec49a420d88e21952101c48d2b7d075e30a85eb0a3d074e2958500828b0514b2b80268357171c347861283231264b09820c831b05748f8836c83133eec735813d85da245a094ce751e1604a47bd40dd9882396c0e98fae814f029c1e081d903ae3932053ce5d201607547d8409b893a081410184630136222c01380730d860d0a04dc0a70322080c228820111c2044c04d80052a92011c06e94d3021624d2053c13d014d042e6578c11038e336a053c451093a12ec04786bd0322118c1018451093a063443b88250632039c09d81ab014e2b9c038807300ea042c29986ff052615a419c410b904a039c04786bd08c6114418c82030c1a0c8ca3886a104ae05bc0ce859b0c8e042c5858a74821732dc6668c0b0312))) (q (ReplayFast.packedGroup 6 0x41e962958b0dce076a056c0f92e0620dc464846b2346257c42887f51bae2b2455c835d0881017e02f88372c9a112c2278c9e80bf23a4b81812702624d5c00181070e12159c3808655068a1b34907805f015a0aecb5d85590ee5041e4749703024e04c436a94cb0896113c1a386f104aa1bfc1a0826d11d24d5c001856703c6195405682bb2d7624443b940ad852e1d048d6407f80e6049c028802d2e0603e409090c51ede468c1ab8894805b01cc028807f024e5a7401680ad0d660c24203402d80e6014403f969d005a02b60568962805b01cc09380ef00a21b5c2418c8f00fe4a8c0838d93005a0e3c15a82c105860d1438080f10aea1e1c38985ed0006135c48f866e820f5a740938107191e4a8c0988f71207a04b4a9b8e6a820f049c08386b3024254dcb5d4107ad3a049c098963480ff0144039838700fe2f340938131177611b4ae140ad977618fc220407f81f22e9a028c073024e014403f831f175d01fe5ec8927178d01465e3807f15c212440288025154610c403987450f22230c3fe80ad28122e6a056c49d2c5e54fc5d7407f80a200945518431178e32ac24f899329d2300c8ed8b710e8e2ebc4928d270eaa124c1fd82d7117e44045cd883b041d014659f8bc7004a2a8c03980ad00a210b4b178b9b0e8a0d5419d405180e6009455180ad167e2f1c0938745020e0bbc23d8051093a0b841e18c0100fe0434087831924620ddc2ce86d3191e1b1406381412552038c02581130eaa4b0ca5a4113a1a20aac745410f80e6049c0128aa3015a2ebc5e38745020e0144177847b05c20f0c1b48b3f080a300403f810d093a11d424989d5021e0e6c02482570c8e18ac433854b211a1b943ca88bd117e20cc3d4883b2cea1ac41e687230d82097c2db410f893a20948f987d906221674983869904810436170849d08f6326c086810f104a47cc3ec8f390bf20c42087c6a1073601240d882570c5e219c6cc846902a653142cd410d99360b8424e847b246234dc1bb90b32cd61d6203fc2e1093a11ec117831924620ddc2ce966b191e21dc3628141128e11a41408a2a80a32ebc0838475015a2f1c3a2849306d22cfc4ea8b9b0f1e0d54343852f107220f416a82dd05be20cc40b8051045e0ddc5fb405188ea0da42029675071a0ac415787250d3e01fc0284107978e2ebc3a28369167e2dc42398231021a2e6c06a8106821b02b45e3849d021a300c6558ae1175e5a545b8410d967e2ebc5b8823106b62f1c3a2859f0eaa42cc06a92d11e71041e3438909103a20f2056cb3f178e10145ec835f01f210d43cf910280e70534087879f029a043c5318bc7004a2a8c0898073167e2f641fe8471072101ce0398bd9178e10bc200821518061d1cb20407397b20434570847117362f1c2438199167e02b408380f500e62dc416b834f25ea24a2039c42f1e6a29cc03996e2820f2f1c5cd8199167e10bc0568bfd0f16041c3fe83b916e23cd41ba8737047a0c849008beb045610042738f9d1c8614347cd419988e224dc42887f50f162ff2086cbd917362f1c600816b021a300c3a58bfd0dda5aa445f8879033202b4217968f236207d45f585d902f616b20cccbc72d5223044118b9b090e2cfc3c783fd06a60cdc93f4113829a043c5318bc7004a2a8c0898c0303320434600419983322f6210ac235033319c4570416787320d02089c14d021e2f645318025129a2a8a087c14d14c62f1c0128aa302262dc40b38baf021e300c1fd836902be124c43a952d02f62b8445f88c127b231c441d882317fa03d45cd86ed12724b32087c14d004a2a8c08788bf178e1d146558c9915c1043e0a6802515462f1c5318167175e044c5b8810f08622cfc6558ae113aa20d441d86eb0e4a0da41fd823108e60e342488745109a0f341e782d905b62552087ccab15c212440b38baf07f60da40898b7108e61d143c8884d117e0b5416b883b17360f341e7849d04b605ec1a0810f100630020b3c11316e255b49f78b9b15c22ff423b833c822711ec08991db08ae542c5fb4113975e0fec1b4856d0e8a124c23d81671736066424e82e115c221d464c8c03117e20ec1e68c0104b617a42b88341113e043c08980e309fd059e23a83fb06d21d142498bfd0dda1e5445e88bf0f5220ec1fb83cd167e096c1928431015a53a437e90fe829b0f640048a3f004a27bc52384870262053465284710ce227f4aa688bf118a20ec3db84ad02ce288c46384cb094a08d45098755041e28e4217821528be297210ac0090e061dfc36a913901de1eac79e420f86d224941e682d505ea096cac7908c82cf00245238a3f194a11c409884872a9a22f436b820f02ce28e2107c009125629720a6c0210012291c2388131147e288c52e887314723294299867113fa1294492959300ee1d5442d833105e20bcc0bd90d51ec64a1c10a4025804a0ca40a68009148e11c451f83ff031b291c6528202829b0634194802504ca03e40a6823f041e08fc1538b5301aa212a153c23f106221543f3840b00120bdc0ae8b670ace21ac2a2423f838a03e40048b5905522e820a6c38101f20534107c441173d053607c840b02990636194802504ca083c1c0835f06ae0a9c0c68ac916f608fc58c42a781f22b1c3228b0d047f08fc39e418d890e1b5c24182a7045e063211fc23f035a0e3a153c4870dae0c6c06982a68703) (q (ReplayFast.packedGroup 6 0x3e45d080251876566c5d642f58e86117a179c6f30d4e569a178c6bf05e23c6c17f8f5285e30bf418090c285d30ba420d8417080a2a32174c51f14dd0b8e377870c85bf120416ec79729950ab60c682ad24561352045c08b03190b6e2b6800917ed01760b48ba100ee1d0c1778025020e2f4c16d80ef2df22f4416e856701b60634afb921b25a22c84475805c85bb041c549815d04661fbc3f3856710d6063216dc2ef00ee00940b482db05ba036e21480da85bb2f4417788eb179a159cb18818d1e4613bca818f1a85b7009425181692b3601dc16c82db0daa159c373818d103217f4660855f071221bc45242db8262041cb1a8e09087a02ec2ba42d9969e1d5c5ac421d8402184c066821c85af16ac0c642d5819a19f2089c2d501f2060c07c940508fa044a16ac12716320fec0b48b0c856b08c459f420d8bc20636106818d179615a45e442af88f2127c30b9611149a5c7c3ce85650c824e820c6c2b52e060abc15a818d17b50ad65ef8569055d083e2f2861523c2083a157cbeb2e062f7214bc4331cd508de5a49456841b083411b856917bd08f610a8076846f08dc1068297055e03bc11e8674855f54bc10642a7987601da14bc569041908de2b9820d852e293c153835d01aa08dc246820d152a03e425488af0eae2fa45f28bdd060a2342153c297149e08dc5af8beb091a59944288bdd0fea464c5f08dd32a022b442c88b88852f00245f54281852e46041409184852f0a5c3ae876922f90a5e8c1875f22e10a063b1917a84fb1e74a73427b89321fd48c996330f22551c0bd873f006201da0c6c79b29ce2ab40c6426786c628da132c63b13f5098e06a8b628287050c49a425f9882125406e425d82e6090449a8fbb04af095c20a840f1741095e590840b1619090654f823f82ba2eaa11ec75b16b908aea439118842b1d0c20c8202841f256403c93ae83b7153c35b84848333139cb9384e4831b2edc2244061a35a19a403085890a92139a0b4c0f9020d054e250885e829b00243cf414b91d21192089cb3f08222eba06fc27905c2126c23d83770d92037c2ab410dae0a0092083c025020e04340898a630296288c23e8a392c4e110c509414b820e04344b34113820e04343204107820e27f40988a470f8221443fa93e501ea11c41d8817b23a21b941c1873f0ce228fc0868a590f161584519907723b2483c2b38a54821b041c4fe810d148e04c42458471029a044c51c810d0262041c4fe8a47091611c4257885123261fd43cf86712a8e4744b198a3f00ee1b940bd85b914aa1b540a54113821a291c1be88f5021a04c408389fd148e122c2388113029b28ccaf28a58822712840868131020e27f4523848b08e212bc52e8a6310a20d944fc92c907ba09e422782e902d21b6c52a410d8f32298a083c10d020e291c238813104061d0c333410d820e291c23881310319041e24f8c4f14c50386344923c81770edc1918507050a1aac1358f091dfa19e41318885111a52ec9c08efb19823c0a039cb35175208c45b54051838a3dc47bb8f731ef207b42f18f64805b1cccb624025804a01cc028802d00ff03e449a970315262a3c545807f06ba0d5c5408a85239e1cf4390822f021901fe49a970315262a3c54583f5238900b60288073005a01fc07080bb00e6049c028802d00fe03e407086d70906041c29882e103622322087c47508e22e82083c02d00fe2cbc016807300a201fc07c812701c21b5c083831b0d6652a421a852a820f0e5c36b8483191e041c39e831904f60b8cb2d843512f1041e1cb86d700920c3c12b86dd0c5e18ac3a9843523824402070cb67024e2cbc1ad840680ff00b4028970300e601fc07c839701c2473c21a838f020e56148e08002820f473c07c81270bd215dc083873d27f5041e350949f0b2d03860398051005a049cb8180f9072e10d4226903c815b2ac49408b3480ff03e4b818435015a01fc1cb80e10346041c2c891cf1c7a2cdcac29599087e2f0c13e8851172e09748728ffb078a11c41974107891a0e5c093844d022657d425540e1ae06049c03b8107089a044cb81839710b502b603f970301f20e5c09386d5060a10d42468077273a1d548468107089a044c2b39631095642ec42880e1015a0c0c17c8f41108657dc4a880891d61041eb8183970b2238f421f88512326349c133407fae0603e41cb8bb5020e10d43a283050eaa01fc2c8864c820f5c0c5e9407f91d658c485d402d80a201cc016805f01f201fc25281072b264e72083d70300fe164408980e1024e04c4087848d06ba041a087d70300fe1644089810f04b612940938bb517a22e842498791109a230416a8bd30f660d041a18567060a03d4372893b1795044eb5084751741043e0938131021e2ed45d0836909265462087c1270262123429c8107ab0212b2070c12702622d64ae18b52815b2f2cae18bb880ff5c0c09381310daa01fc34780f9015a2ed45e88b8301c22e82056c0f9024e04c4056864506ae11b4ae18b7a815b11c43478127026212b442891930882099a03fd7032522049c09880f9071e0c14aca8bd3169210fc428919309762e5c34785c680bf01cc0938051005a5c0c07c86d500fe017c07a96b7015a043c5768106821f1c8409396b724e604c407c87812346041c39e8841045e09b4087810d08562b22087c899158d043637b91bd0a45) (ReplayFast.packedGroup 6 0xe7401f80450b361054b12964b034a0d9220ac87f0e7a06941f5440d881a419c1cd9070881b0ee41e69062880b154c2a7433da48e03720d6c0c7254606b408f433b8c561402188c0b3032d092e00584e882db08545fb802509520c445d3816d020e120c61b966510a21fd48c9959b15aa50243c98b8d0dca0cf210acb630496287c5b38b690f2e242c5a688ef081a0cec49a821516ca18542f2856f041a021c4248ece8677092c5b384a919462adc3e0827b84f62142125c57316cd08a6114824b225e169c89b424b8b46092a151c471054504e609c833a87fb02240438a7887f715bc0444385838a02f40438e26861b2b6c2b48ad285032e5ca808bf883db0e6490341e78e02187a0cbc0ad0ade02ba09cc3fb135645e2057c051085a07b405681e7084e07cc3ce85730ad2545c9e5861f145218041fe8597015e3344382815a815f4f2c2b4893d2e3e472c3148739015e1c1437f853f078e0d141c2831b0782189c388841f1f2631b2057c79d0501014605681ed080a01440578569082d02be2028051008a02bc05c806f015a079c0f980770832065a057c57301590146056857303da07cc0568405082a02bc028830d027110562cb86010aee187c9e5870902b50c36259952f0c0657dc4fb830d04ca3bfa09cc0af00a22b72057c0ad03ce4f3c05781390ade515a0adc15b20e241e41c8906687af3bbc7838f090bc63c0a028c3d7080a01440f381f3082a4f2c9a4819687af101402893cb015a079c0f9841507ae065c0ad8045083315a40db84e6882b014420a80ac80a3014405681f30c2a12cc4994417808a06621c1c3c1027f0bfc8374051880a0824028813f2395056e0ad83a3078a418a0add06f072e4192028c40507064f2c028840503ce07cc1f984170e7e1d540db842327b6056c03b83d706de0ffa20bc0ad03ce07cc0cb84158ae601da1c1c405015a079c0f985690ae624f4a8b87090e0e0e0c2e9800300de42dc082866f08170c6c50b438387e60e0a028c405041202b40f381f303da0fcc093840b2396545c30a84b30ad2167c384809510f601840ba805101fa2fba208cf771eea0e447b9440b824e01dc20283f303e6079c9e5819707071cfc1c144058ade02b21ffc38314110ff602280d109c9018630a80612a3d0fee2d185a120350fe6884910f072244521fbd1070746441219acb81148a0d5458f413983ce02b40578617043212945a493ce815f04fc9e740ad83e607b41f980250846109c09c80af015a566c8d780770c02043c1018bd32c2a2f3217cc203174102b61f980250846109c09c80af015a043c083833517422b1c1af848b05f212aa19ac025084e04e419a856717990f5e4ab8fec87031eec5cd4335827202bc1f980250846109c056810f03da0e0456d833515a90e0605781070846109c08781ed07e6122c2ae88510fea4a045fc8bed066b586c189c20300ed02b60838b0d16420acc55883d701590ace590822fab361be209cc0250702566c09c8ab1084e2c842118313020e043c0f98b35015a472c07e83351eed04e60128423084e0c4c08383812b36079c0f981ed07e601f41b7857523960fdc1af8be710a2215c3fa87d3102e0acc11783f900222b8409c86e129fd0fe61179281175208c45fe8b6b0e7a209a1fbcacf17a203f47bc8bd3233a197447d84fe87030094213831300ee108c0f983c107022c841b7874320f24d240014381821e0fcc101c74304050c4e1fb8009004a109c21181f303da0e043cf836f00123004844831323390e0601284230012049c213815b07010fde0048b3e87b3141c352418d8a0e13da041c08303190f5628b818c879b14640c643c58a2a0632044c08903190206040818c878717740c643c18bb606321dcc51303190ec6288818c8747143c0c6439b8a1a06321cbc50b03190e46284818c871b13cc0c643898a3606321b7c6a303190cf61b7887c866f0cf419b4145894605120cec28503390e1e0e288da8027090c00943819242292216fc2df06210dde22984c486eb197c29e436589421a121b1c0cd11c50d4e32f8124813b005c04e40618c2a00c42bb97070d2a165c90c800b00c10d3e1d187ce868318cc03b95770c510cf61e090130b4e45ba0cbc19711390cee8b4915d2022174c2d2807718c218a219bd00f22b216948b24331919a184a197c32f10da2a9a197c0fb01fa2bf2043c08703190ca606a8b44864b0d74b72431f83920746575835d163907261ad835f16a906ee0359237265e06ea06ec1ff038224d2053c0a7039203720a1c1f70285072eacc9218814f029c4de81cb039e39520e6c389031905b6a978008805b05b401641c9839207440e68e56862300240b4430f800248aca43855124690c260c687a520d90bfe277818c85fb12843d642f783062dc2112cb3f03071e6478940df86b62dc201bc1832e0611ec24d801b02ba03e40e28127006e2b84aa48b3f010a04f41aa8b9b01be511a01bc0372e062e6c5fe82250ace0632112c01b082605749ef88090fc5060e2688bf6806f080423d849b0036057407c81c5024e0b84b25822d1106060c11282f72a2600da17bc2e10da6222408b8a06806f0b8423d91f30c720c6401b934d2cd601241ea816f1ca9089636c8224803703e417b801b175d0bde07c8127021e2e8417b8ac702625a4c5d442f990a21fd49408ba885ef))))) (q (q (q (ReplayFast.packedGroup 6 0x124093861d024259b2024c6a9085209ac164804904b21bfcb394049824e012407b40698d4e10a42f5802f0222051c034873503ca4c641d786ff0cc9051e093856901de0484b5d41118e0a0d22060c0210bd60442010c021024e00640198131018210a40124137809651fa06ccf7507723de2060c3211cd622c40968f71116a41441cd83cd20a614a482b40639cda39cc1cb8e6e80430064019812702d2231c0988025085209acad588b105921aa4b1b4019803217c40318021163e54bc1ae8aee80732c1c1ae952f15c90086031835b06be54bc5ab40198032049cb128169021e00842f4807700720d7c4648bd88073049c0988203164100860c98bd28033049c00c85312c4a0b840b480210e7200e43e240218032049c0b485312c4a0b842f480c1024e14c4b128021026e0e3a060c79f0073120c3bf81b08033049c2f580770be200cc01780c1142e0444250801906e2108c70280d929364bb401c93190a0607940018147074a4b5425e82ff20a61d94838414786e2049c44384cd01ef5adcb5d40d986e2108c70281270ef212041d08163110e1f4200cc12700ee566439c94dd25da1e5c00c87830ad21c2c0778b7d0dce099c3ab8b5480331e5c3bc812705ba47e443d80ef01b25aec38a801906f2186c0658330818317c4060952f0e7103062f585f1006600bc060952f29360444211931908fe0dc409381210ad25aec43d861b191e59ac0a4827f004e0fb41f480c908b649f2060c5eb0be203dca4d80c103d607941bb818b022103de1b58110818317ac088818b24b2302201dc569191d00e60938a1702224c646044033807217c4019803b00c501962b4893c80c72ce41af8bd4807700e40198127007654bc50b403b80721de42f585f1006607cc0f4802f024e00ecafb95c52396044413b84a10172186c2b4800d001e076c30995670b021c741f5403b824e120c3eb84a1022100e601981270a62589417080390fe22f641af8b3e807300ccb1281270a62300424187d709420092019c127007600cc0988062806717a460081270262167c14281f303d207bc0e28fe51f76017c0a383b7006603043a785bd0e9a414c03280d9032a41643ee87e12452204c98b902f056e408401c84f0818302a404f81270d360fb446382b709061b5c438831880bf00bc02f406383e607bc7dd81e91fca051c01d812702d2071403b8063050a0fbc82982ff0182415c1629021100a4f4482e40c1872e4144935905d100a40849158cc1239e2ff2031c0030b4e4f2c01d812703e604c4829403b8152027c0f981e903de049c2f885eb00ee054c30e861b02ee15a443d80f7046e0a140d293d305f60b148188fbf1fd2414c782902300c6051c07580c10075069678980eb2cd6032483b8cc52d86203c43140f790f6049c1cb81a5025603dc7848fed1a4203acb3585a70192190c00140f782560a1409393d3058a03dc77b8fe11fbe03bc1778c6281ef0e3438280f720b240bc1b0902081ef04ac81580f71f8a0d847db40f7828e049c01d80b1018203dc3ff965b110a346c77e41a5872e0a147b38f651ee23de49e982c51eda3dac9fb91ab016105de04f81530c36049c2f580770be202a40f481770c3a069411bc12b1f05069630e85d90ad615647894177824e21ec0ba8d151ee63f9c0958f0301d659ac064861305da559c4e94153805e07a40f985eb2bde0444034c1530d361c6c648402f824e00bc0d2950705aa01a42fa85eb00565c7c15c406985aa0694017812700d229342b7866d046d045e08b83a30722454a08bd16f072e4532034c117034a0b5401781272b2a2d2403481770ade02e20d1c127066a0d5c1af8afe82ef069416a8177035a10740d1802f2a0e565403487cb2a2e1c2416583a9116d098e131835d06ae2d1a131cb5706a22e020d6c42f032d05de10081a50c2e068caca802f024e5a0cac9845b169207d416a85690282167c0e28177083a065c1638311035a139413183d685ab069430b802f0402049c16a8359060e10bc17295930346565422d81f716925a0c0fa817685cb0d6418381a50cda0b921acc2d5034a541c30b802f0bd6528424f82b8860f0b540d29507005e049c2b483070f3a285c21a82b908fe564c0d1959508ae3a1c5a4872a860f13e40d242d5834a4d0c16a82e5aa0e00bc15c42d58bd647ba15cc75505ca000c1ab8306856739c40978f06835b185c10085eb2b26068caca8b492d06112c22b845b035a10bc0fa817703ee132494141f58aee547c16a8612835b564c22d84572b2a068c2f586172d5a10740fe8027035a02cc06691c309b2131a08bc117034b00bc0d2810d024e14c407c8645026207d41ab82b300ee566c01242b3821a2f4c2cf838f17b210a43a1835900064e8c5e886ed20b507d65c1822f004906960178127118e127c6278b7106a22e6a08cc15b009e194a017c4a5005e564c08c93432c9628a402b4119805e1294ac98117aa0e04460938606805f08d401780db071d00be11a838f034a0684acb8119022e07d4017811101c6065c0fb41f583420694b258427022230020d2c5af01b6565c08c8117034a17cc017964b180100beb128c010dae0ae401741a58b5e036c0939597022e04648d78601034208d40b484a50bee206407180d7077606941f981f3084e01dc08782f905660d7c0448bd105fe39ba0d2c12703ea) (q (ReplayFast.packedGroup 6 0x2cfc17087f0803f566c00f40558ad20c7a01dc03b06be38f40938a172a5e0d5c581403b9c7a049c50b952f164638f40938a172a5e0d545c2401f803e15bc01d805500da3014093807927e222c4063801f0ace03aa03cc12702d20154b1282ef00da301400f800b00f222c42a185370a824abc82b905120aa35948104079980a04ec073804701ba24d412e8c410bce273a02ac03b024e14c4b1282e100da301400f8323024e14ec7b8812d025639ac7808a2f0a861504ab9803f2c16414c82b90551fca02d402a86770b4640bc0c693052d9901b606b856f003d00ee09380d702d210ca00fc01f087600ea033c52900cb1bfc1a2403b8076019400f8067126a021c735406780ca00ec00f81270ad20ff40b4829680cb007c174403b824e02f400fc0f7005e006406b8057007601b400f81270ad2019437f87050e120244097816700f2048462a81771d7e3adc74a8ecb1d92019c11381c9073247a20bbce6d07223b120b3d3530a520d140d1412f812205dc9a98529068a062c7124091825e04b404883d503d614a47714091825e3b9c7a3852903c901960368065025e02440e181b081230f541c48f4880cb01b409381a505660194090818b032501969a98569024e0194a5c8075023a032c0b383430e0e02441cc81d082cf3b541e28ebc80cb059c03241a5834a06c475b83971d7d06960d281eb03dd06961d18391034907be75a83c51d8107ae09783d507623d120f2c39b1e9d070e09783cd1e8d06c67ab812f1d8d069675c812f1e9106561e28e6c832739141e28e4a81ef049c01791cb0032035c02b803b00da03dc50b8065042206c207bc0d70ad2049c01791cb032e006402b803b00da54bc07b86fb0e0a064c0ca8e01053606920c9c705024e472c85b8c651206062c0a340f7824e00bc8e58019063642dc632816703161042036c12701ee472c03640f78ad20c7c0c98569024e0c6c07b934e832b48c4225920680db049c4a7941d00da019418d81938ad248aa032c127142e0d142b481c911e62df200fc0650076006400f819300f301e409681948327064c00f8019036314fc0ad41a596460d5c57d4195a99201e41d8812f1dc9064e00f80650076035c02b802f032604ac0c5834516fa059e48182e102cd064e00c841080f353240bb812b1c8e0e44722401f80ca035c02b8019005e049c9a98079142e062c2b4952f003e15dc9e5970111662cc200fc0d700ae006401d806500f2049c50b952f0ad200bc0c593530b2e1654a4f831b0e0e213c9e5801f166101e69a9810512260d1430a8c5f00f21c4c107406581ea035c02b802f0ad20194598835f1596501c5d841779c5e38c41c88e3280cb54bc18f403b805e049c01d8651024e00ec01796b70076049c00c8065038600ec017812700320194951812100ae4b141708071086a1b641244065807e515a01dc0d7024e019401d4147828e3e847d283971f51051e0a38f9f078a3e9a0a3c39107463e8a01dc17701ae015c00c802f024e00ec0c5812d020a049c2b480ef028e39c473783911cd9062e197835f0f4505de06b8019024e38ec2b48c8f02c305840bb83d507620e247cf92231f4505de7d083cd07363ea49118fa482c351ec45a862b243205847d483b91f4905861d883891f4d051e1708559113e323c22586c4822304447ab8f5107223d22088c1111e8e0e5c7a7411187460f147a2405781ae19b406b81610006044400c802f024e4d0c3ce842d032e04840a384d72a5e05dca73805682ef1ce43af882a82c3044406b802f2afa4d0c3ce856f032e051ca97875510ce539c9ed80911671044606b81112685054e0018c770ece1d9483c411181ae1274088827d01ae55d42444111893a10c40cb80d72aea2ce43ce856f011239ea06bc02501ae044402f89051736557402f8905021a5812088c05f021a00bc55c8ac306b62ac4218863715c1035e1a8805f021a2d9c060d70316e1017e00c802f024e017c4638e3d0182055c0888bd3004a049c8d4842901ae07fc05484fb179904460608157005e049c02f8e3d118e00641ab8b97004a46a421480d703fe02a427d863e81830094017801900be049c4638e3d01820d5c1c0805f1c7a10a40178127003246a446380c12732120c36b813124aa3dc409582a28183049c5678b8301f62f6401284830dae46a4214813124aa3dc202fc02500be049c09881690032035c08891a9085209ac36380c12c6a1b540a98161089e0b9c9dd878d0a5a09d422341618e0219920a9d4cb2c9a113c394872f01e21992088c05f0646589417087f10701017e5e9819300be0d7400c91a9256230045b680c185c2232c24186d702c1006600c85f5024e17b4060807702d2043c09882f9003217d42f981270bda030403b802f02222f4c1af8b37061a378c5058bc282232f4c1ab8b96818300642f985f5021a03045cb835116d9030600c85f5021a17cc5b6835b003217d40128de3120a2cfa00cc0c1003204340178111084e24140a4cb7106a20d6c5cd863715c2557459f4111804a030600c93430bd600641bd81270c6618a405f8a292aea55e42188003093a195a034d65308f6115c40540499c9638d42b48650803300640604021857a0082019c0c9080900861618c1a803300842f585f1003200cc214804905a20b4c662948700c710340314049804200cc00c8069005e) (ReplayFast.packedGroup 6 0x5ce035823a82cf060410681dc828b05d4456413f810e0cb2048d20f0121044e0458e651ce60a7c73440e989ce018a06fc57305b5031610681de812f0ab490784a6812348ac16b405da26a05cc896400180ba024411682db020e037c02e80970122109416d8169020e0314b818b9b000204b400f801b02761f6c04380e90826077a074c1670fc500062518577036a506c0748b4902de586c1a6811308c21dec3be800107d61b0c3674113a83606d430c84a30402184c10e8549028a009c3a686c30ff5025e02e84a303420b6c08380d7195602442128169189e552481e80bf103e1c240db92c3114d024616d816900ba041c0628091021a035c21380df207a02fcb18901f0e12025c089409185b601740838091006e04b2048c2db02d2041c09f8091150229e411887b481230b6c0b4813f00ba041c0ff9703012107fe16d816900ba041c00d813f1c1203bc11289a105ed04fe02e82db020e0314968825329ae5374b1883bd126a38245b8813b135e0892048c091203e015455140918462006c15a8b7080bb01740e282db0946566c03b8c3b0bbe2f4400f88190bfa04fa02ec1ff15262f345ec82db02d22e8423a80c5060a01dc098809100ba2d6446485910e422e0c45d85670781017608380d52b2201745c141ff85b605a4117820703fe566c550422f85b605a4acd8c36840f0b6c0988169021e0314182831283ff1d5c5454167a326125ca8087910e862fea0a2d56102890316062812701b6128c6278c00818b031408340db820e05a40b380db033f006c545416797a60094117816681b700945e98169020e035c08780db02621a3c255885123260a0206dcbd302ce036c0d08169020e043c06b848d0f7604c4255885110a6215c8c987d5103620cc40b8bf10b221b545d581ff033e55320ffcb3716da0354387419f8e7e1c843c6819f04b62db41198bab166e1d741c582b082cf041c07c8c01021e041c098816701ae2f4c24684ab10a21fd4186928117f1059e087824117a60c343f68233040e034c5b686b3218a059a0bbc177229e07fc76742558bde163c2c1858d2db908c653c8a8b04622a02124c107017a0ff4735423f87620e8c1c88e69208a332481f423d864a0dfa11dc0b7139e17944244193857e0d0a097c23b025e064c1d19140847745248b5839722b508de18181ee844f442c8898391223908568a490c922b63eac63190ee841f08341e842039c823e3c1cd8f90807b00f426e417782ee0ec41ea914483ff0e6c8b040f781ee44320f9c5c92a0507be10a8b5480b318ac317805883d718740ad41e5824a4b1c0e8c62b031a005490c41c9876610f20e1c7432a5a53ec3b841b1a51602320d2ce7b20da0e6c83b41a3832a3b2475d83c51da106560ca9149071245420cac3cd07aa45aa067c0cf0c25064e0979150831b18b4270854e831739c41d18e6e831339cc0ca8e70830741b484083d51cf505ce1cd8eb282db0f041b7877682cf42843e0413b82ba006a09ac65b0d5904be1e2839122c504b649a856915465c0c49a409b893a0b8423d92b315f2591404d96b723aa0c5c1ca88f881ff1c441d882f081ef3a941cd910681e70ec41c88ea081d70fe41fb8397078a4432073c44b2695037e09380c7803e15d205dc429016b04c481e409184062f4202ac025167e00dc06f403b81de3bfa00fc5710ade159c00f803b00aa24d40838407010b00dc0124055807615bc0868571003e159c203403b803e159c2b7808507e62f3421f85710ade159c00f803b00aa02445f68bcd02d2041c42888570fea1f4c9408ad5094a02d409a80f501e630da05ac0d31c121acc5fb4091965e2f3405a8090810b15bc2b38bcd0ade159c2b88085016b1eac0b640858ade00ec2b38bcd165e15bc2b881690ace041c0428ba7081258d2042c56f0ae200ec00f8567165e0214048cbcd02d2041c04887d3026a2fb407f8b8c8123215c5d387c7171902162b8856f0ace00ec02a810705c200943dd87f117e101e60b68bcc80ab15bc2b881690076007c2b3893504ae40f401d856f0ae205a421e403b803e15c42b78567080e0bbc3558285003e413c82287010e0e412482386730c920f6444788971375007e01d80550ace15c42b7810701ae24d403c8169010a12840489625003e095c17091e9240e5914b5b80b5087a22c2048c5710ade159c02a803b00f2021408381692ce603bc70480ba810b18fc0834079820e035c49a808500f200dc08380d7126a03bc704801b02ba11d410387eb232602443cc87b91735024649a8107003610942098f42810b041c48280d7126a00dc59f835b16cd01e6212826b05f9015602a85670ae215bc08380d7126a009401b80ef1c12060c5fb40558e021bec2b385710ade041c31f86f10de6041c06b893502d201541398baf17b211b44b7405582d209540b9823f1f9500ee2b78024807312841709426805f0154b12401f805e049c00f835f007605a454982571742021401c403b803e0d6c1af802f024e00ec5ab8a7d16b6242c0428b4b070e00e621e80388077007c1af952f124500e60ae8188803f00bc01d801f163e2c8c538952f15d2242c1c380390ade0574043820d047608ca00fc03b005e0d7400f8aef14d62bcc246890b070e00e42b7847102ba021c10687e8803f00eca978471005e29ec093801f047900ee01d9625166e))) (q (ReplayFast.packedGroup 6 0x25464780512b8a067401640a58c12131a04fc0df013e539c08380d7209d027ea8b96b101b502661ee948e80f7053406d40618852065a028d24d09ce0634963402d87fe27c2004c00900a255e4016806080a3027c00485eb0c2a014404a81a9013201842bb803100f6547c3a6874f049a130c961866129be483c90c87012d2218b42b485d5002a323c1a2854f0636184c50b8c152b8a31444ae8a0080c300242f5809503521ce40529461279a018204cc0990011027e2b9800881331e5c028400980a2027c00480990e72525c3cf4099801206a42f4879f292e0454213934703fa0e4c04c409f8352041c06b816901ea17a404f8131207a02d40fb85930189027e0b480f5084e126c02881a90f32033c0d7920f1142027a067c5e90352033c2e940f580a21ce43cc80da816b10a405640518352545c05a84270852014406f80db0bd207dc2c98182818b410c73483d5207d02d605a951701be036c24d87c30a6a1ce205ad517035217a4062920f0ba61d343a780df020e035c067892f08fa02d2062d517035204041f6874d0e9e031449780df019f17a43a6810701ae084c96084bf01d503160d485e9035e07f204fc4bf2d220b3c6e08b3e8137545c21181a9035e17ac2b48709053207aa030c1a90bd6108c0d785d32a2e0e9c1d4931f02c62aa4030856901be1c2449e840b01d501ee2f58615084606a40b5951f035e0a4a030c5eb0e9e1d3421183710352026c480845908b6031403d816b00c101ee483807b013e5bac61e82ca813f17ac1b9824500b607f42f58615013e079c01387070a9903160d484230189026e21181a901360316059894a81370dcc1b8890704e2009c10283e30e9a1854211809507c2033c17585770b861b0c11581ea80f71e5c497404994ae012407d8a3680932944083809b13f6012403d8a408093026c02489fa8137041c04d8a41190e295a04dc1070c2e12a407e8a3701ea01dc52b8133126a541c51e83f506d203140af809b145904ce25482a701eb295cacd8a3d01fa28dc0628a2d046a03d207eca5701f7242c52840f5830a24d2062c107062a54bc50f40978026041c3cb8a248027004c22f810729ce288203dc27b2cc900b62f286150352109cb8792fb03fa1a540e94013820e004c50e80971432167c01693ef055d00b601d89f2802728940628a190026286caa788c30ffa00b44f98c5d13c20e7c510402d820e541c03d4013818a286424087790b3e041c1db848708021d1c0c789f30402185c3aa954f117e20ec07a8c3b094a27842ad821902f60f3c1b38a2108d232542f88013005903d6254810708e230ec42d89e1142e1e5c11140c5812e059204dc17b1001025e512809713c2041cabc8c871436282c4f940978826177c04b8107144a321c3ba89f2812f041c3908c61144901ee61d89e080d303545b0403b81be007c06385690f3a00ec024806901ea03f403d8097017a026c37d8cd117dd026ea7b8345089e0aec9f6409781be031c2b4809701de012403480f52d75025e0638569009201a4331807b81fa03ec5c54069803e031c2b4803b126a0124043813300d2007c0638569007624d4024808701a601ec9f287f90fce592c04b81671219025e24c955d11e61a045b44069818e025c034849b2aea007c0638569007624d402480870266031c04b80690936007c2b4803b126a01241d68329027e0d445b44097803e031c2b4803b126a012404384910302082c3fc87e702cd01a600f80c70ad200ec49a8049010e04cc486952f177901260248069018e037c2b48940809301a4024407b88f6031c3ce820901be4fb48ea86fb013501a6063952f0ad2037c52b4049803e031c2b4803b126a012404580df00f6099c0ae840f00d21f94062407b81be031c2b4803b126a007c024808b0f3a190451e8181080608340c840699066287c0ae807b064e295a024c0c70ad2037c01d8935141a24fcaea8a3c8077031c2b4803b01be01249a1866d032e109c00f80690e0a4d8c6688a5700ae2434479874507f63aa2034c0df018e15a401d80490cda007c0348a0d003e031c2b4879d268619b40cb809680d34d0c3368197084e015c47983fb06de3a9a024c03b01a6031c9a1866d032e109c21680df0f3a15a4104801f2a5e0eb423d952100d2115c44f8121062e52a402488b3142a015c4408e41079a3e3a024c0c701be068201dc0c7268619b40cb842d01be1e742b4801f00760124a978069012e2852034c70500d1012601d80c7268619b40cb8427085a037c3ce856904122df407781f1033e06d450a81d71c5a38947148287053e38ac62a804883af075c80f8ee1160a0a9462a8f3683af0aac148829d1e2a3b7c62a8f1e836b4d0c213964b03ae04843aa82f51dd5067e063879d268619b406f856901de065c71c80c7268619b406f879d0ad203bc2168b7d03e23bfc01d8f0d1df60cac14e8a032c96285201dc0c72686109c06f856900ae067c01d81a18f3a0824a979521069d067e0639343084e015c336819701be1e742b48209003e067c1d6847b2a42115c44f81211f1e080c7208ee1079a323c9128f94833f031c9a1842700ae037c3ce856901de3cea063c0df020e031cb81819f021a035c5fe8b7101fa03542c5419f8342037c0b4819f020d068606f80c72e06041c00f8aa317fa021c54d820d08261fe43f3813b03bd) (q (ReplayFast.packedGroup 6 0x61649a807f00f20f220c1c09b0aa205ec28e85b1243613f400b932a83031a740ca805122ad05fe08b915e82a7054c4a9417d82fa3b0c1d18ed282fb0ec41c49164823353d47ad94f50a0a0fb2084c10902fa05fc1f34109844216a425888130f9a09a40c081088023004408c417b8136160c28e4173a08208fc821415183d216d40a8810c82db483c28082cc82d713940ae41699eea0e5c7bc416783b20ec40ea81cf071244c47ed8cf9201d00460b383b10021059e75183a31d4d059604e85770a39058e04d800d0016153c002851c8167062405983cd071241920afc60d0c16057a0aed07702ba0e5c1dc8ebc82bf161493e415d9daa0e6c8aa41578af617ea0a9c00d0d69052610080ad043201d460b84a5273e520a08cd1151d4a0ee488640f79d9a45bc1dc915e816702cc0c44047808e442488a83d51d4d034661f8142817306240598389079a03da059d07907aa419a058c18b07120ee483740ab8e220c6c0f740a9813a2122020c431015d00f601e84ed02b500f602f8041007a02cc054807909ce139419d80d081433dcc7bb83c51ef10106020803d01660284a6f8079015602cc2808153122a06b4acc40ab816601e404e85770b2e078433d40a1808200f4059807902b50106384935520ed00f6020803c80b7016c078864a8083055c03c806b00de0284004814902b500f60ab819700f2071405c80ab008207e401e80b11faa3f4c7eb9355078a3f62058c59f01621a740ae85cb023244a43b1912a8233178c82a40b1a0ae1c24083403d80f2065c05c804103f200f42e5935502a500f6021902300823efc0ab80ab0012046429f90630cb240c414480b1100e219401e4119832e02ac03c811882bb449c89791310bc63f5205cc0df003e02e20abc09d00f2037c0ab88472839055e0ae80df02ae065c829415d86ea037c0ab90710ede0dd403c80df02ae01148ac8537235a1dac8ae4157808a01bc29280b8829b3ea49aa8fa48293174c344809d08dd04fe3738096827b02742c440d1826215dc0f080d080032aa4000413b82e6000209cc255000104ce336800082635c3c0004115aa2e0002087c139000104360dd8000820f148400041018332000207ec4eb000103ee49f800081f315ac00040f78ac6000207ac3ad000103ce147800081cb12cc00040e381ca000206dc9590001035e639800081ab317c00040cf96fa0002063d71f000103165268000818354bc00040bba626000205ad4e7000102b69e78000814b4d0c000409f8436000204ec6150001026e30d8000810b1794000407f8be2000203dc5ef000101e62f5800080e7185c00040618f3a000202fc5690001015630f800080a318740004047808e441c1e68ea4808f0e241e28ea0806f18ac2744031805e0122016c60508ce183c305801f0a3900a69388000804b151c16b401b81ee006c0799104803703dc07983d51d45000600080df020d000601880010036035c093810d080e5c0c57080c70001006e0008051010a006c014805100022174b25805480370144000801b004a241401b84250291006e0008051010a03e4028801b0002049c20382a9018100a6028813b01f2006c09382a91c2604f2000c127000200c407c80510276017c21b843d0052011c030802d2d764ecc465801f010e431471d402d800203e401480510062049c09d805f087a00b4023406180020144093813b00be03e421e8029008e027400f9358808f049c00f80871c9e0b1cb8b80b71f863ee47b2806f02563efc77783970f9215647de4029803e049c000805101f2017c21e80470052002c142813b010e393c16082c7245a01147da8fc31f723bbc7de864f23ea27b2023c029050a011c020804f009a007c0438e271cda399406a865923ea1a0a02fc00100a204ec09381311f76017c0208e6b003e021a02fc00101f2049c098805102763eec04e801f024e021c635400181f20002008c389221d000601281270002017c05d400180be049c09880610022009400088e680230184008810f00be049c098848d296e12ac4648855004a1c843d8801f001205b403b406180222c840128bd911921c8400f8001159e1264004836f17ae0f040e14011824e036c00880ad00c22c844758bcd2c6239942b3808880c3049c008843500c20b6403c80770ace0022030c05f024e004421a810f0262123425588530faa02b406d823302ae066c42d80768023017c0308031024e04c408780db2c6a58c48108011091612ac42887f5250201ca030c05f024e036c4758bcd2c62407a003c26b000e2112028c051006229a2028caa3126a049cb81807f05be04c45498a8b2cca09844288a850ace259421e824880630004012402da4e605ba004c09f005a002401880df020e1c2406b8e69208a0e248214031805a027c2f4800100f600ec1864009805a027c00485e9006100260d48061035e00b404f80090e3e174c3a780510aee16642ca80df129e01842ba84e10e02016c2a6946901c6117422b971080a3027c016803180f61e64600402d812a06a430a85eb005a01840d78bbf2a3e20bc020809b014900b604f85eb012a00240d481fd03ee108c384802d2d8200c490c874f122900c62f581f70c2a20bc16b86090ec2131a016c5eb035207f421380df084602641f981f70baa1854a83800900625c3c39d8c5f0e7e1d3c90c8569002a) (ReplayFast.packedGroup 6 0x6401a8087003639c43e48f070256410a01ac001041d006e000801f00be24d404380511cf600a402f801f0002037c3e48693279601bcae2800d0035006606f81210002017c49a801f003200d40438c85190638ec01b8693279601bc9aa800d0142006e3a494828033010400c801b00be037c01d8265018227fa00dc0190036037c090800100be007c7ba806908be0bfc521805f00020942034cf7500ae38ec06c83b1249202147bb405782ea00be04280a880330104069801b0002017c49a801f01be021c00c80bd008a139c4a2826500d200bc24c93b88083006c06f81210082000402f8935003e037c02b8edd191e2444aff96ed0c5a00cc0bd816502c2117c1e18e4880af017c00f800101be1f2476e404181be0484000805f126a007c0438edd0f9238ea00dc0df00be012406f8121003e006400d81691ee500be02f80df005e012200dc00101be007c05e805f0f9204843828709058a0c6c00d8eed005f017c06f8265065200ec11e401b8636017c06f8ee11f2e407c132803b046d006600f800100be24d404380df024238ea004c09d0371000600f801901be002403d8705068201ec382805f01be0004915947b00360f0407c401b80f6017c00093dd001a037c92480e300160474a3d8cc907825322000c00900f65c0402f8173003600d400080ab00f61c1406f805f005e03dc49e80af01e2196c18d83990d5a03841e3401b806a0004055806d01e90006004807b2e0200040208057003503e618d8126815704cc1e0807b0e0a037c02f80f7058a03e407780aa81f301ec07b82bf058a0a141e080092e021bfc38287090d3a017c177831b0282089c10a80fd01f245848668c6321e903f67d6814d1f121abc17f881481ef002403d97010e1205da07ac00900f65c043848226814b57f407782e10cd61ba4405407b814a002403d950300be13d49e58743078245bc8a683cd1d99029602f800900f613d49e580df00ee117c0008057008d01ee03d815a80830104052407b80be002403d804509ce19a40db89148113045c0bf9143078a459203dc0df001201ec04480770002015c00840898782022417f80b122b1022603d83c1011203dc02f8025001204a407a40f780be2cb2044c08906de3b1a03dc00901be117c03d80f58e8605f407b407b825a002406f845f00be045439f8025245606dc09284e301fa1d4434b80f51d0a24641d185a3076201ea096c009004a017c094d22b036e1d54092821f08520a0c0fd41158012037c22f8383141d03d614580f481e31a3409a407981e224b402d400980be002201ec09d0b9e4edc2e84009803e002401e811509c6219c01e801f022a0efc92480791229049e3888096822b037c024801f012a00f40048079013a21ec01b813101b6042643383d3035500f601e801f021201e4059403d821201e400f803c82131c2408a40ff91e6283200cc0df00be014482780190091033e02f8265019d03f62bc87130b3103d64698e828187071c1dc833881470afc498834480ff43840ae407b9cc23b4c9c58eae8047037c03f808500f6028c011800305ea021c044874314ed008e011807f00f6037c05e80852692338c03140a380fe01ec06f80bd011b014473d402380a2004e02f807f010a008c096858f00f6037c05e808d0026126c24f8439037a097a009c08d00f648ac04d858f004601fc09685830b1a037c05e80f5098203bc228851d02a61b9c0098087070a4b4c133408d80f648ac011858f0b1a5b4c3e140238b1e160c2c6807f00f6037c05e808500ee026c05180fd126a48ac061843d08760724231845101de023428e84f502a6008c7378e651c4e0bfc1818069143d03f6014809b1a62278a061c07f126a04e446e40a38136160c2c6807b19761e143c4895308a2003435a851c811b022c0438a14804739d4011808d20e60ec483d409381fe025a046c051211d020e04d861302f623b431784e28103026c27284e3001a18bc31688ed0a9e1472011c02309a602040d180511db20f34028917e810300d4093868b076a488c094805f191d00d606f805f0091008e02f8023006a348c834803789ea02740518101001a002c90c87490c56138c2c480fc806b37fc6e3865f02b1008e691869d006e3aec61a802301be3b2401a8ed7279a396404685510106483c8468e990102167c04e830f0c26024c2e285271cc5023633483bf09ce003400584f50e9204f2041c55103e502061a094cf0b4a398a01ac0230ed23b22011c0810b7e008ca3e836d0309008e0408085290e3a2432785bf1cc616f484685b1013a30d434e8d230aaa38dc90780351d32024c011880d245208e41be875d1dae4c240e54081831216340c58ed6806f0604040803709ea348c0c14037806e348c2df818328fa0db2040c181071200dc04380810106023404e8df11a46017c0aa80a383ca4932046ccc521de19e4a6784f5182e4efc80a85591f5645cc7ac83330186042201bc3890d3a063401b8cc50146331487794cf2a0613d460b9015211a15647d5802303623d6201bc389031a37c4691809d061e432415280370aee184c2a881d109ce00340058748806f12dc90790ef12223d6404e859f1be2348c2a886130b92171484690150796008c40888130fbe1efc6b6808d1fba3eac02780370769063669181830309062e67193308313486c27e862b0495)))) (q (q (ReplayFast.packedGroup 6 0x184260845300be037c06280c7017e080400f8001001243840058063017a0d3407d82bb00560d8c2dd400b800a127c03084c108a60314063820100be007c04181530dbe1c2a004c07300a9001600c8005093a00ec030800100be24d400f80df2a42592ca7c80ef04ca033c4ff844f010e0d1c4988e38800b0014007800900160094384801f001e002400281770017001400780090032007c059801f241e019a002c00501be00a404d800b003600742c391eb0025007600d80df0002026c0148005001e002400c805f003e17ec14a876d02e25adc026801d00c61bfc3828026803b000400f85fb00a200a469894828037037c000800b000a003c004801900be007c308921d00260a5400d80630e920034b7e401b81be1bfc382834509b6009a009c0df00a2003c0048019003e02d4011801b00ee018c37f958d11e1002e02880050032007c00080170016004c0b8801b816a244a009c051001e002400f81a4800b003c00480190002017c49a801f0026014404d801d006a042c28e8005002a492c0d2920f00ea0d12002c0130136007400f80090002017c49a80350216147412f801901be4874002920f19c64ebc90c91d911d210ea002c0df0026026c00e801f0012000402f8935006a042c28e921d04be006c002800f0032018c37f8705068a25840134035803a037c009809b000a003c004801900be007c87080630dfe1c1431196c70a3a48741a2897127ae009eb5d81ed027d00760008013001e002400c801f007217ec2be92890032182400980290c1a000400f8009001e00e42fd94830b6615f40318705006a0084002805f126a097c21d843d0bfe0074013403585e600d201cc6090052007c01185790072018c38286a7006b1aa402d40218afe055a00ec013001e002400c801d05ce1824014801f0002008401a84370072018c37f87050d4e0af416186a900b60d0c38a96d2807318343049483122500d600f84a10cca078c37f80628043183430480510052007c01182ed0349006e06f801300a2001400780090032017c00f92a901de041403186ff0e0a008405240138032002400780130036000402f80df0c4600d408e927329a6032c250834307b6037201ac01300320024007801b0c46017c00f8345020a0cf4012401b803e1bfc37984df0049004e004805f02850016004805f000a050c000800501be5adc005800f0012006402f8935038230cc00f81050069001606f96b70016003400c805f003e000404d801b00264b9c2da84a103b61474002887701dd004e00d809b0052004c06f96b7001e002400c800100be24d400f825f0072128400089350216002c082862107e2175c21e8279294615f40778465049e014a01cc0df2d6e002c00780090032017c00f8001087610dc12196db020a03bc03187051b71006e00980df2d6e003c00480190002017c49a801f0bf630fc011825f11d2188421b82430e5a5b6c07781031b71004e06f96b7001a002400c800100be24d400f80130136006c2fd8c3f036e1d54011810b0942052c0ed87190a39006e04d800100be24d400f85b30b82097c085851d0a9e492c31e86350d721d4c25083dd0695004e06f96b7001e002400c800100be24d400f80130036029c97383e526e200d603280248037037cb5b800b001e002400c800100360f7c973401b803e00f43048c890afa009437f870500f20d1404c886680270024000805f01a1003e004805f003e003c35e934f051a023c006801b0d6a05ea007c0df0002007c02f922b0012006449a800f002600d427284e7004618b401c809d0202025408981a702de36e407780ff0dce0e14500403980ee13d41e180b120f100d6004800101be003c009801f00be24d4005804f0096006c028802309c611143159219006a02040618e7a806b0c2c52f401b81be5adc02780190002017c49a8143038230fc61988d9020d004e02f801f00021c24924835327ba004c05a80d0801f037c00f805f24560024007947b27ba0c6c37396b72d76025a007c019003e037c004800100be48ac49a826f05a60b340b6826b04da5b1c00d8051266651f421b870b2da60cfc007401b816241e40b38e72801f006406f80010012017c21b811b01de5aec02440098002017c00f80df0012011402b84e700b201da004c00f0012014400c800101be007c49882110611003e00080df003e02f400c86ff0145002600c800101be007c498821100be0024022805709ce02dc03b8669036e01ac08780030eba0cda004c0190002037c00f8931017a084402f8935028e03ac00480770786003c05b826d00d6240c00d803929ea590c1608111025603e200dc7550e860222007c01f0002017c49a80df001201dc1e18019017a24c410880eb028e00fc0218c3f022204ac07c86fb1206563415d875505c608a2004c0190002037c00f80bd12620844075814711d2006c05b8c69001e0444004812b04d6232c04b8903060204ba00dc01f01be0004017809d017a0844474805f04da01ac481834501ce11bc2e986f10e0204642108179030e1ce40a2401980be037c024801f0002017c49a80870032037c01a801b0082014473d801901be000402f801f006a006c02080510f923c4c00c80df003e00d400d804100a204ac8274041803e000402f8935010e037c73887c91e0e04ac0b9401b81be007c000805f126a) (q (ReplayFast.packedGroup 5 0x23fc18e96d905a600c200cc0050176115400f92190402017c0168037241e003c003807301ca002c00080df293602cc05e86931152133c21b4013800a566c007800700be007c009801900370014acd80730402017c00f816501b6547c307810880330efc271862f0c561d4c48a4013803e056a007c007001b0014039870900a9001e00280730402017c00f800101be00a4006851d001e001c10b815121c2020c944802300321bfc38280128033007c0314007800a01cc00f8201001a147402880290016000406f80150032006c37d8007069a2d244a9801d2906057200ec01b01be002c0068015000a01cc00f82010a3a006437d80071692254c000834d00a2305c0ae4007800a000400f807304021474010802901be4b8c40085bb037e01dc47b80068037002c0028073003e0804006851d00320054000800f00420144014870b003620040768123067e16ec0af82468037007c028800b001a005438594b90002001403982010a3a017c06f834d169205ac2c1815c8033000400f800f00420014039805f126a037c05e8018802b000400f800500e6080428e800f004200a402f893501be1bfc38280150026006601185fb2512566c400843b169205c412f40138002003c03986a70d52004c36186bb0a9a1e82007c57d001d004e03982010002004a00ac0730402000405e834d0d4e1aa4009c80100b616ec007c5790bf50036028800500be007c00080df001a033436886df0d6a18b431a86b90e161ab4046834d094a064a006c00f00160014039805f01be085c05d80d7013e115422b84a3001a1c1400996bb01de0324a124013800a01cc000805f003e037c05e92dd24c2319ca22886102760eac13182a0801b007c0028073042e4384028805f01be004c38581530d6a018c00692608027001400f8073042e438406b86090402017c00080df2b462a9492586f502c6005431580b701d1003e304805100160014039820100be007c00080df001e085c06b90e100260064ad18aa524961bd40b180150c5602dc273815c8033037c00f805f000a002c028800f0026000438586b5001a005405b808c8027037c0058001000a02ec25182e308ae027c039821700be007c382808d0f924b749309445096a025c43080bc801f18240398001019a1b4436f86b50c7a18b431a870b076a1ab4007811f1f160d3403884a30ea6175c17a8eda801f1b4435c86df094a0d8c3328193057a0b8c759400b800a127c03084c108a6113c039961100be037c06280c7017e000400f800b0dfe51bc923957f023e0d345a480cd27ba0734002849f018e01cc100801f000216ec2fd894901f6008a005c005093e) (ReplayFast.packedGroup 4 0x18d435c811f0d5a0d0c33282bd0dde0034924805c801b037c004800100be24d400f8007010e02143654009800a003c00480611399002606f801f00be0014003800f000224d4043807d001a00243838013004a48ac008801b1222173404940118026037c00f805f000a001c00680090e0e01f4000893500ee0f0c0084013803e017c0028007005a0034004807d040200dc05c400f800a01cc02a800500e6039400f800100be24d40038087011601f406f80610e12004c0078a14802710f421b800f00e6128cacd8219299e0f6c012922b0599003e169809105a1001e003805f003e003c0098017279613d40594017803e000402f893501be002c00980770786003c003800500e601543838011002e01140ad401780e65c5c05b8217002e0432008c00500e6017c00f800101be0094008922b003204dcb358c8f009603cc0df821680330acc07c4013800e0014039820100be007c00980210b8a06cc00c9219013e18d400e4021805a0014039820100be007c00080df015a20043d384c3069a2d240fa85d1029e050a00cc013003e0014100805f00e617140d992190c6a006400ec6d10a390066009801f000a06cc90c86350b8a080402f802d006e566c007800700e60394005800101be02ec22b8019005e13fc05a816501aa011c38380330726))) (q (ReplayFast.packedGroup 3 0x144001875526020214008870a8007037c00284a5015a2d240098009003e000402f8935000e021c039800305ea02142eb84e50c12003a009c009005a0014039801f01be43840a440118e0a0014004805100be007c003807d00e60a34007886900fe085a007c0090002007c2fd802d000e01f400282012906018a006c00500be02ec008886900120014028800d003e01cc10c90e1005a017c003807d0402003a008c00d003e002400280730432438405d8051005a017c003807d04021c2c36f800f81060572006c01f00120014039821921c2584405d800b00a2000402f8935000e021c03e80df0dfe005436880cd0c5a) (q (ReplayFast.packedGroup 2 0x1f4007815d001e000c002800d0946002c004800700fa080402f801f000248ac999947d01025b4c48e8022801f001400680030012000402f801f000e128c009805100fa069492493dd010a273a001c005001a1294009800900a2037c02f801f000e01f40568b4900064f740d24003800a003425284a30012) (ReplayFast.packedGroup 0 0x260024028801f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37730 : (runProg 6 (evenMask 217) (s37730,get4 s37730 0) p37730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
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
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h46 h60 h63 h64 h78 h80 h88 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u46 (R u45 (R u14 Z2333 14) 45) 46)
  have u42 := (R u46 (R u45 (R u14 Z2336 14) 45) 46)
  have u38 := (R u46 (R u45 (R u14 Z2338 14) 45) 46)
  have u62 := (R u46 (R u45 (R u14 Z2339 14) 45) 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s37730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R Z7332 u88 88),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4784,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1420 60),(R (R (R Z5845 u42 42) u48 48) u62 62),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2318 109),Z6658,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z150,Z3756,(R (R (R Z7473 u16 16) u64 64) u80 80),Z150⟩,⟨Z986,(R Z4961 u48 48),Z986,Z986⟩,⟨(R u93 Z1533 93),Z6108,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2589 49),Z6795,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z314,(R Z4115 u62 62),(R Z7641 u88 88),Z314⟩,⟨Z1111,(R Z5335 u48 48),Z1111,Z1111⟩,⟨(R Z1814 u103 103),Z6288,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 (R u104 Z2874 104) 120),(R (R Z6935 u16 16) u80 80),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z518,(R Z4452 u48 48),(R Z7841 u64 64),Z518⟩,⟨Z1315,(R Z5535 u42 42),Z1315,Z1315⟩,⟨Z2133,(R Z6456 u88 88),Z2133,Z2133⟩,⟨Z3197,(R (R Z7080 u16 16) u80 80),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,(R (R Z7400 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4806 u42 42),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1441,Z5986,Z1441,Z1441⟩,⟨(R u49 Z2490 49),(R Z6708 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z176,Z3820,Z7494,Z176⟩,⟨Z1003,(R Z5042 u48 48),Z1003,Z1003⟩,⟨(R u93 Z1590 93),Z6150,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u60 Z2643 60),(R Z6819 u88 88),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R Z350 u103 103),Z4260,(R Z7683 u88 88),(R Z350 u103 103)⟩,⟨(R Z1147 u88 88),(R Z5368 u48 48),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1846,(R (R Z6328 u16 16) u80 80),Z1846,Z1846⟩,⟨Z2946,Z6954,Z2946,Z2946⟩⟩,⟨⟨Z544,(R Z4536 u48 48),Z544,Z544⟩,⟨Z1348,(R Z5603 u48 48),Z1348,Z1348⟩,⟨Z2197,Z6496,Z2197,Z2197⟩,⟨Z3317,Z7130,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z63 65)⟩,⟨Z922,(R Z4850 u38 38),Z922,Z922⟩,⟨(R u29 Z1469 29),Z6030,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2518 113),(R Z6736 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z194,Z3884,Z7533,Z194⟩,⟨Z1029,(R Z5227 u103 103),Z1029,Z1029⟩,⟨(R (R Z1656 u80 80) u88 88),Z6194,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2756 u56 56) u62 62),Z6850,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u104 Z392 104),Z4316,Z7736,(R u104 Z392 104)⟩,⟨(R Z1195 u88 88),Z5418,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 Z1862 104),Z6364,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6990,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z563,(R (R Z4630 u48 48) u103 103),Z563,Z563⟩,⟨Z1374,(R (R Z5682 u48 48) u103 103),Z1374,Z1374⟩,⟨Z2225,Z6546,Z2225,Z2225⟩,⟨Z3359,(R (R Z7195 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨Z957,(R Z4889 u48 48),Z957,Z957⟩,⟨(R u93 Z1495 93),Z6074,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2552 113),Z6773,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z285,(R Z4042 u62 62),Z7581,Z285⟩,⟨(R u93 Z1070 93),(R (R Z5305 u48 48) u62 62),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1755,Z6242,Z1755,Z1755⟩,⟨Z2780,(R Z6889 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R Z483 u42 42),Z4374,(R Z7781 u64 64),(R Z483 u42 42)⟩,⟨(R Z1223 u56 56),(R (R Z5473 u38 38) u103 103),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1996,Z6414,Z1996,Z1996⟩,⟨(R u60 Z3056 60),(R Z7030 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z593,Z4736,Z593,Z593⟩,⟨Z1401,(R (R Z5763 u48 48) u103 103),Z1401,Z1401⟩,⟨(R u60 Z2262 60),Z6588,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3428,(R (R Z7294 u16 16) u80 80),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,Z7344,(R u1 Z18 1)⟩,⟨Z724,Z4788,Z724,Z724⟩,⟨Z1424,Z5960,Z1424,Z1424⟩,⟨(R u109 Z2322 109),Z6666,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z160,Z3769,(R (R (R Z7478 u16 16) u64 64) u80 80),Z160⟩,⟨Z991,Z4980,Z991,Z991⟩,⟨(R u29 Z1555 29),Z6118,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2603 113),Z6801,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z321,Z4202,(R Z7646 u88 88),Z321⟩,⟨Z1118,Z5342,Z1118,Z1118⟩,⟨Z1820,(R (R Z6300 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u120 (R u104 Z2883 104) 120),(R (R Z6940 u16 16) u80 80),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z525,(R Z4482 u103 103),Z525,Z525⟩,⟨Z1323,(R Z5546 u48 48),Z1323,Z1323⟩,⟨Z2170,(R Z6468 u88 88),Z2170,Z2170⟩,⟨(R Z3207 u110 110),Z7100,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨Z35,Z3546,(R (R Z7409 u16 16) u80 80),Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z4815,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1447,Z5994,Z1447,Z1447⟩,⟨(R u49 Z2505 49),Z6717,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z181,Z3830,(R Z7500 u64 64),Z181⟩,⟨Z1007,Z5196,Z1007,Z1007⟩,⟨Z1606,Z6164,Z1606,Z1606⟩,⟨(R u120 Z2667 120),(R Z6827 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z354,Z4270,Z7690,Z354⟩,⟨Z1155,(R Z5377 u48 48),Z1155,Z1155⟩,⟨(R u104 Z1850 104),(R (R Z6336 u16 16) u80 80),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2978,Z6962,Z2978,Z2978⟩⟩,⟨⟨Z548,(R Z4556 u38 38),Z548,Z548⟩,⟨Z1353,(R (R Z5627 u48 48) u103 103),Z1353,Z1353⟩,⟨(R (R Z2210 u41 41) u47 47),Z6510,(R (R Z2210 u41 41) u47 47),(R (R Z2210 u41 41) u47 47)⟩,⟨Z3323,Z7152,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z67 65)⟩,⟨Z926,(R Z4857 u62 62),Z926,Z926⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z6044 u16 16) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u49 Z2523 49),Z6741,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3986,Z7547,(R u65 Z227 65)⟩,⟨(R Z1036 u88 88),(R Z5253 u48 48),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6206,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 Z2762 120),Z6864,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4326,Z7749,(R u1 Z420 1)⟩,⟨(R Z1199 u88 88),(R Z5426 u48 48),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z1905 109),Z6376,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z3011 63),Z6995,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z568,(R (R Z4654 u42 42) u48 48),Z568,Z568⟩,⟨Z1378,(R Z5708 u38 38),Z1378,Z1378⟩,⟨Z2232,Z6554,Z2232,Z2232⟩,⟨Z3375,(R (R Z7200 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R (R Z7448 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z962,(R Z4932 u48 48),Z962,Z962⟩,⟨(R u93 Z1499 93),Z6082,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2556 113),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4058,Z7598,(R Z294 u78 78)⟩,⟨(R u93 Z1083 93),Z5316,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1762,Z6254,Z1762,Z1762⟩,⟨(R u63 Z2802 63),Z6896,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z500,(R Z4396 u42 42),Z7794,Z500⟩,⟨(R u29 Z1255 29),(R (R Z5479 u38 38) u62 62),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6426,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u60 Z3066 60),(R Z7056 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z600,Z4741,Z600,Z600⟩,⟨Z1408,(R Z5774 u48 48),Z1408,Z1408⟩,⟨Z2272,Z6596,Z2272,Z2272⟩,⟨Z3437,(R (R Z7298 u16 16) u80 80),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3503,Z7367,(R u65 Z22 65)⟩,⟨(R (R Z750 u13 13) u47 47),Z4793,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u60 Z1428 60),(R (R Z5970 u16 16) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2326 109),Z6676,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z164,Z3799,(R (R Z7484 u16 16) u80 80),Z164⟩,⟨Z995,(R Z5003 u38 38),Z995,Z995⟩,⟨(R u29 Z1565 29),Z6130,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2613 113),Z6807,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z331,(R Z4219 u38 38),(R Z7655 u88 88),Z331⟩,⟨Z1128,Z5352,Z1128,Z1128⟩,⟨Z1827,(R (R Z6308 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u49 Z2902 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z533,(R Z4495 u48 48),Z533,Z533⟩,⟨Z1330,(R Z5560 u103 103),Z1330,Z1330⟩,⟨Z2178,(R Z6476 u88 88),Z2178,Z2178⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7109 u88 88),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3563,(R (R Z7414 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z894,Z4820,Z894,Z894⟩,⟨Z1456,Z6008,Z1456,Z1456⟩,⟨(R u113 Z2509 113),Z6722,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z186,Z3861,(R Z7506 u88 88),Z186⟩,⟨Z1011,(R Z5203 u48 48),Z1011,Z1011⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z6176 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2688 49),Z6837,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4278 u38 38),Z7699,(R Z374 u16 16)⟩,⟨Z1165,(R (R Z5388 u38 38) u62 62),Z1165,Z1165⟩,⟨Z1854,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1854,Z1854⟩,⟨Z2990,(R Z6971 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z555,(R Z4583 u62 62),Z555,Z555⟩,⟨Z1357,(R Z5654 u38 38),Z1357,Z1357⟩,⟨Z2217,Z6520,Z2217,Z2217⟩,⟨Z3333,Z7177,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R (R Z7434 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z930,(R (R Z4869 u38 38) u42 42),Z930,Z930⟩,⟨(R u93 Z1487 93),(R Z6054 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2528 49),Z6750,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z244,Z3998,Z7555,Z244⟩,⟨(R Z1040 u88 88),(R Z5272 u48 48),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6218,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2771 120),Z6869,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4334 u38 38),Z7754,(R u65 Z447 65)⟩,⟨Z1204,(R Z5445 u38 38),Z1204,Z1204⟩,⟨(R u104 Z1951 104),Z6386,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7003,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z575,(R Z4675 u48 48),Z575,Z575⟩,⟨Z1384,(R (R Z5727 u48 48) u103 103),Z1384,Z1384⟩,⟨Z2238,(R Z6568 u64 64),Z2238,Z2238⟩,⟨Z3392,(R Z7233 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R (R Z7455 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z970,Z4941,Z970,Z970⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6090,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2575,(R (R Z6786 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z298 u78 78),Z4074,Z7614,(R Z298 u78 78)⟩,⟨Z1096,(R Z5322 u48 48),Z1096,Z1096⟩,⟨Z1772,Z6266,Z1772,Z1772⟩,⟨(R u120 Z2817 120),(R Z6905 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4414 u62 62),(R Z7822 u64 64),(R Z507 u78 78)⟩,⟨(R u93 Z1281 93),(R (R Z5501 u48 48) u62 62),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6434,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7071 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z607,Z4768,Z607,Z607⟩,⟨Z1412,(R (R (R Z5797 u38 38) u42 42) u48 48),Z1412,Z1412⟩,⟨Z2281,Z6636,Z2281,Z2281⟩,⟨Z3455,(R (R Z7305 u16 16) u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3527,Z7386,(R u65 Z26 65)⟩,⟨(R Z773 u80 80),Z4800,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u60 Z1432 60),Z5978,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2421 109),Z6692,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z172,Z3813,(R (R (R Z7488 u16 16) u64 64) u80 80),Z172⟩,⟨Z999,(R (R Z5027 u38 38) u62 62),Z999,Z999⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6142,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2617 113),Z6813,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z343,(R Z4246 u62 62),(R Z7669 u88 88),Z343⟩,⟨(R Z1143 u88 88),(R Z5358 u48 48),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1834,(R (R Z6316 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2933 113),Z6948,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z539,(R Z4519 u38 38),Z539,Z539⟩,⟨Z1342,(R Z5572 u48 48),Z1342,Z1342⟩,⟨(R Z2185 u110 110),(R Z6486 u88 88),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u120 Z3305 120),(R Z7116 u88 88),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,(R (R Z7421 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z907,(R Z4833 u48 48),Z907,Z907⟩,⟨(R Z1463 u124 124),Z6016,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u113 Z2513 113),(R Z6730 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z190,Z3880,Z7517,Z190⟩,⟨Z1019,(R Z5217 u48 48),Z1019,Z1019⟩,⟨Z1645,Z6184,Z1645,Z1645⟩,⟨(R u113 Z2726 113),Z6842,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4296 u48 48),Z7730,(R (R Z379 u16 16) u40 40)⟩,⟨Z1172,(R (R Z5401 u42 42) u62 62),Z1172,Z1172⟩,⟨Z1858,(R Z6356 u88 88),Z1858,Z1858⟩,⟨(R Z2995 u124 124),(R Z6980 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z559,(R (R Z4603 u38 38) u48 48),Z559,Z559⟩,⟨Z1362,(R Z5667 u48 48),Z1362,Z1362⟩,⟨Z2221,Z6534,Z2221,Z2221⟩,⟨Z3351,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R (R Z7439 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z934,(R (R Z4878 u48 48) u103 103),Z934,Z934⟩,⟨(R u93 Z1491 93),Z6062,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2532 49),Z6759,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4016 u38 38),(R Z7571 u88 88),(R Z270 u38 38)⟩,⟨(R u29 Z1050 29),(R (R Z5290 u62 62) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1735 u38 38),(R Z6232 u64 64),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 Z2776 120),(R Z6877 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u14 Z460 14),(R Z4350 u48 48),Z7776,(R u14 Z460 14)⟩,⟨Z1212,(R Z5459 u48 48),Z1212,Z1212⟩,⟨(R u104 Z1963 104),(R Z6404 u88 88),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7017,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z585,(R (R Z4703 u48 48) u62 62),Z585,Z585⟩,⟨Z1391,(R (R Z5745 u48 48) u62 62),Z1391,Z1391⟩,⟨Z2242,Z6580,Z2242,Z2242⟩,⟨Z3417,Z7242,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R (R Z7468 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z980,(R Z4947 u48 48),Z980,Z980⟩,⟨(R u93 Z1527 93),(R Z6098 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2579 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z306,(R Z4102 u48 48),(R Z7622 u64 64),Z306⟩,⟨Z1102,Z5330,Z1102,Z1102⟩,⟨Z1791,Z6278,Z1791,Z1791⟩,⟨(R u120 Z2868 120),(R Z6931 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z511 u78 78),Z4426,Z7830,(R Z511 u78 78)⟩,⟨(R u93 Z1293 93),Z5526,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),(R Z6448 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7076 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z614 u80 80),Z4774,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1416,(R (R (R Z5818 u42 42) u48 48) u103 103),Z1416,Z1416⟩,⟨(R Z2291 u124 124),Z6648,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3463,(R Z7320 u88 88),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R Z7336 u88 88),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4785,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1421,(R (R Z5855 u48 48) u62 62),Z1421,Z1421⟩,⟨(R u109 Z2319 109),Z6660,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z156,Z3763,(R (R Z7475 u16 16) u80 80),Z156⟩,⟨Z988,(R Z4971 u103 103),Z988,Z988⟩,⟨(R u93 Z1535 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2590 49),Z6797,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z315,Z4190,(R (R Z7642 u64 64) u88 88),Z315⟩,⟨Z1114,(R Z5338 u62 62),Z1114,Z1114⟩,⟨Z1815,(R (R Z6294 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u120 Z2877 120),(R (R Z6936 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z519,(R Z4462 u62 62),(R Z7842 u64 64),Z519⟩,⟨Z1316,(R Z5537 u48 48),Z1316,Z1316⟩,⟨Z2164,(R Z6458 u88 88),Z2164,Z2164⟩,⟨Z3202,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R (R Z7402 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4808 u48 48),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1442,Z5988,Z1442,Z1442⟩,⟨(R u49 Z2491 49),(R Z6712 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z177,Z3821,Z7495,Z177⟩,⟨Z1004,(R (R Z5049 u48 48) u62 62),Z1004,Z1004⟩,⟨(R u93 Z1591 93),Z6154,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u60 Z2648 60),(R Z6820 u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z351 u103 103),Z4262,(R Z7685 u88 88),(R Z351 u103 103)⟩,⟨Z1148,(R Z5371 u62 62),Z1148,Z1148⟩,⟨Z1847,(R (R Z6330 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u60 Z2950 60),Z6957,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z545,(R Z4546 u62 62),Z545,Z545⟩,⟨Z1349,(R Z5612 u48 48),Z1349,Z1349⟩,⟨Z2198,Z6498,Z2198,Z2198⟩,⟨Z3318,Z7131,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z64 65)⟩,⟨Z923,(R Z4851 u103 103),Z923,Z923⟩,⟨(R u29 Z1470 29),Z6034,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2519 113),Z6737,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3885,Z7534,(R u1 Z195 1)⟩,⟨Z1030,(R Z5230 u48 48),Z1030,Z1030⟩,⟨(R (R Z1657 u80 80) u88 88),Z6196,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2757 u38 38) u56 56),Z6854,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4318,Z7739,(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1196 u88 88),Z5420,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 Z1863 104),Z6366,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6991 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z564,(R (R Z4631 u48 48) u103 103),Z564,Z564⟩,⟨Z1375,(R (R Z5688 u42 42) u48 48),Z1375,Z1375⟩,⟨Z2229,Z6548,Z2229,Z2229⟩,⟨Z3366,(R (R Z7196 u16 16) u80 80),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R (R Z7444 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z958,(R (R Z4896 u48 48) u62 62),Z958,Z958⟩,⟨(R u93 Z1496 93),Z6076,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2553 113),Z6774,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z286,(R Z4043 u62 62),Z7582,Z286⟩,⟨(R u93 Z1076 93),Z5313,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1759,(R Z6246 u88 88),Z1759,Z1759⟩,⟨Z2785,Z6891,Z2785,Z2785⟩⟩,⟨⟨Z488,Z4378,Z7782,Z488⟩,⟨(R Z1224 u56 56),(R (R Z5474 u38 38) u42 42),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R (R (R Z1999 u37 37) u40 40) u47 47),Z6416,(R (R (R Z1999 u37 37) u40 40) u47 47),(R (R (R Z1999 u37 37) u40 40) u47 47)⟩,⟨(R u60 Z3060 60),(R Z7036 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z594,Z4737,Z594,Z594⟩,⟨Z1404,(R Z5768 u42 42),Z1404,Z1404⟩,⟨(R (R Z2264 u42 42) u48 48),Z6590,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3432,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z7346,(R u65 Z19 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z4789,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1425,Z5962,Z1425,Z1425⟩,⟨(R u109 Z2323 109),Z6668,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z161,Z3774,(R (R Z7480 u16 16) u80 80),Z161⟩,⟨Z992,(R Z4986 u48 48),Z992,Z992⟩,⟨(R u29 Z1556 29),(R Z6122 u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2604 113),Z6804,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z323,Z4206,(R (R Z7651 u64 64) u88 88),Z323⟩,⟨Z1119,(R Z5345 u42 42),Z1119,Z1119⟩,⟨Z1821,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1821,Z1821⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z6941 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z528,Z4490,Z528,Z528⟩,⟨Z1327,(R (R Z5551 u38 38) u103 103),Z1327,Z1327⟩,⟨Z2171,(R Z6470 u88 88),Z2171,Z2171⟩,⟨(R Z3208 u110 110),Z7101,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3547,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4816,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1450,Z5996,Z1450,Z1450⟩,⟨(R u113 Z2506 113),Z6718,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z182,Z3842,(R Z7501 u88 88),Z182⟩,⟨Z1008,Z5197,Z1008,Z1008⟩,⟨(R Z1627 u16 16),(R Z6166 u64 64),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u120 Z2673 120),(R (R Z6828 u64 64) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z356,Z4272,Z7695,Z356⟩,⟨Z1158,(R Z5380 u62 62),Z1158,Z1158⟩,⟨(R u104 Z1851 104),(R (R Z6340 u16 16) u80 80),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2979,Z6965,Z2979,Z2979⟩⟩,⟨⟨Z550,Z4568,Z550,Z550⟩,⟨Z1354,(R (R Z5633 u42 42) u48 48),Z1354,Z1354⟩,⟨(R (R Z2212 u41 41) u47 47),Z6512,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨Z3325,Z7153,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z68 65)⟩,⟨Z927,(R Z4859 u38 38),Z927,Z927⟩,⟨(R u93 Z1484 93),Z6046,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2524 49),Z6742,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3988,Z7550,(R u65 Z232 65)⟩,⟨(R Z1037 u88 88),(R Z5259 u38 38),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6208,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 Z2764 120),Z6865,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4327,Z7750,(R u65 Z434 65)⟩,⟨Z1200,Z5432,Z1200,Z1200⟩,⟨(R u109 Z1906 109),Z6378,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u63 Z3018 63),Z6996,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z569,(R (R Z4655 u42 42) u48 48),Z569,Z569⟩,⟨Z1380,(R Z5712 u48 48),Z1380,Z1380⟩,⟨Z2235,Z6556,Z2235,Z2235⟩,⟨Z3382,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R (R Z7451 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z967,Z4937,Z967,Z967⟩,⟨Z1500,Z6084,Z1500,Z1500⟩,⟨(R u113 Z2557 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4062,Z7599,(R Z295 u78 78)⟩,⟨(R u93 Z1088 93),(R Z5318 u38 38),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1763,Z6256,Z1763,Z1763⟩,⟨(R u63 Z2805 63),Z6899,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z501,(R Z4402 u48 48),Z7818,Z501⟩,⟨(R u29 Z1260 29),(R (R Z5483 u48 48) u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u104 Z2071 104),Z6428,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u60 Z3067 60),(R (R Z7068 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z601,(R Z4742 u38 38),Z601,Z601⟩,⟨Z1409,(R (R Z5781 u48 48) u62 62),Z1409,Z1409⟩,⟨Z2275,(R Z6600 u64 64),Z2275,Z2275⟩,⟨Z3451,(R (R Z7300 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7377,(R u65 Z23 65)⟩,⟨Z768,(R Z4794 u48 48),Z768,Z768⟩,⟨(R u60 Z1429 60),(R (R Z5972 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6678,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z165,Z3800,(R (R (R Z7485 u16 16) u64 64) u80 80),Z165⟩,⟨Z996,(R Z5007 u48 48),Z996,Z996⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6132,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2614 113),Z6809,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z332,(R Z4234 u48 48),(R (R Z7659 u64 64) u88 88),Z332⟩,⟨Z1139,Z5353,Z1139,Z1139⟩,⟨Z1828,(R (R Z6310 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u113 Z2921 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z534,(R Z4496 u48 48),Z534,Z534⟩,⟨Z1333,(R (R Z5561 u48 48) u103 103),Z1333,Z1333⟩,⟨Z2182,(R Z6478 u88 88),Z2182,Z2182⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R Z7111 u88 88),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,(R (R Z7417 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z904,(R Z4821 u48 48),Z904,Z904⟩,⟨Z1460,Z6010,Z1460,Z1460⟩,⟨(R u113 Z2510 113),Z6724,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z187,Z3866,(R Z7510 u88 88),Z187⟩,⟨Z1015,(R Z5206 u62 62),Z1015,Z1015⟩,⟨(R (R Z1631 u16 16) u64 64),Z6178,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2708 113),(R Z6838 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4288 u42 42),Z7703,(R (R Z375 u16 16) u40 40)⟩,⟨Z1167,(R Z5391 u103 103),Z1167,Z1167⟩,⟨(R u104 Z1855 104),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2991,(R Z6973 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z556,(R (R Z4595 u38 38) u42 42),Z556,Z556⟩,⟨Z1358,Z5657,Z1358,Z1358⟩,⟨Z2218,Z6524,Z2218,Z2218⟩,⟨Z3335,Z7181,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z87,Z3615,(R (R Z7435 u16 16) u80 80),Z87⟩,⟨Z931,(R Z4870 u38 38),Z931,Z931⟩,⟨(R u93 Z1488 93),(R Z6056 u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2529 49),Z6751,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z247,Z4002,(R Z7556 u64 64),Z247⟩,⟨(R Z1041 u88 88),(R (R Z5278 u38 38) u42 42),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1712,Z6220,Z1712,Z1712⟩,⟨(R u120 Z2773 120),Z6872,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4336 u38 38),Z7757,(R u65 Z452 65)⟩,⟨Z1206,(R Z5449 u48 48),Z1206,Z1206⟩,⟨(R u104 Z1954 104),Z6392,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7004,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z579,(R Z4676 u48 48),Z579,Z579⟩,⟨Z1385,(R (R Z5733 u42 42) u48 48),Z1385,Z1385⟩,⟨Z2239,Z6574,Z2239,Z2239⟩,⟨Z3395,Z7238,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R (R Z7456 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z971,Z4942,Z971,Z971⟩,⟨(R u29 Z1505 29),Z6092,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2576 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z299 u78 78),Z4078,Z7616,(R Z299 u78 78)⟩,⟨Z1098,(R Z5325 u62 62),Z1098,Z1098⟩,⟨Z1774,Z6268,Z1774,Z1774⟩,⟨(R u120 Z2820 120),Z6907,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4415 u62 62),Z7823,(R Z508 u78 78)⟩,⟨(R u93 Z1286 93),(R Z5516 u48 48),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6436,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7072 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z611,Z4769,Z611,Z611⟩,⟨Z1413,(R (R Z5802 u38 38) u48 48),Z1413,Z1413⟩,⟨Z2283,Z6638,Z2283,Z2283⟩,⟨Z3456,Z7311,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,Z7395,(R u65 Z27 65)⟩,⟨(R Z774 u80 80),Z4801,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u60 Z1433 60),Z5980,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u104 Z2466 104),Z6696,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z173,Z3816,(R Z7489 u88 88),Z173⟩,⟨Z1000,(R (R Z5031 u48 48) u103 103),Z1000,Z1000⟩,⟨(R u93 Z1580 93),Z6144,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2626,Z6816,Z2626,Z2626⟩⟩,⟨⟨Z347,(R Z4247 u62 62),(R Z7671 u88 88),Z347⟩,⟨(R Z1144 u88 88),(R Z5361 u62 62),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1838,(R (R Z6322 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u113 Z2934 113),Z6950,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z541,(R Z4527 u42 42),Z541,Z541⟩,⟨Z1343,(R (R Z5579 u48 48) u62 62),Z1343,Z1343⟩,⟨(R Z2187 u110 110),(R Z6488 u88 88),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3306,Z7118,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨Z908,Z4838,Z908,Z908⟩,⟨(R Z1464 u124 124),Z6020,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2514 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z191,Z3881,Z7520,Z191⟩,⟨Z1023,Z5223,Z1023,Z1023⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6186 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2731,Z6843,Z2731,Z2731⟩⟩,⟨⟨Z380,(R Z4306 u62 62),(R Z7732 u64 64),Z380⟩,⟨Z1173,(R Z5403 u48 48),Z1173,Z1173⟩,⟨Z1859,Z6358,Z1859,Z1859⟩,⟨(R Z2996 u124 124),(R (R Z6981 u64 64) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z560,(R (R Z4604 u38 38) u48 48),Z560,Z560⟩,⟨Z1368,(R (R Z5675 u38 38) u48 48),Z1368,Z1368⟩,⟨Z2222,Z6536,Z2222,Z2222⟩,⟨Z3352,(R (R Z7191 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R (R Z7440 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z936,(R (R Z4881 u62 62) u103 103),Z936,Z936⟩,⟨(R u93 Z1492 93),Z6064,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2549 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,(R Z4024 u42 42),(R Z7572 u88 88),Z276⟩,⟨(R u29 Z1051 29),(R (R Z5293 u42 42) u48 48),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1736 u42 42),(R (R Z6234 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2777,(R Z6883 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u14 Z465 14),(R Z4352 u48 48),Z7777,(R u14 Z465 14)⟩,⟨Z1213,(R Z5462 u62 62),Z1213,Z1213⟩,⟨(R u104 Z1966 104),Z6408,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z3051 u127 127),(R Z7021 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4704 u48 48) u62 62),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1394,(R (R Z5754 u38 38) u42 42),Z1394,Z1394⟩,⟨(R u60 Z2250 60),Z6582,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3422,Z7259,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,(R (R Z7469 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z983,(R Z4950 u62 62),Z983,Z983⟩,⟨(R u93 Z1528 93),(R Z6100 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2586 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z308,(R Z4103 u48 48),(R Z7637 u88 88),Z308⟩,⟨Z1106,(R Z5331 u38 38),Z1106,Z1106⟩,⟨Z1811,Z6280,Z1811,Z1811⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (R Z6932 u16 16) u80 80),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z512,Z4427,(R Z7831 u64 64),Z512⟩,⟨Z1304,(R Z5527 u48 48),Z1304,Z1304⟩,⟨(R u109 Z2116 109),(R Z6450 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7077 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z615,(R Z4775 u38 38),Z615,Z615⟩,⟨(R u60 Z1417 60),(R (R Z5823 u48 48) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2292 u124 124),(R Z6652 u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3464,Z7321,Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R Z7341 u88 88),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4786,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1422 60),Z5954,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2320 109),Z6662,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z158,Z3765,(R (R Z7476 u16 16) u80 80),Z158⟩,⟨Z989,(R Z4974 u48 48),Z989,Z989⟩,⟨Z1553,(R (R Z6112 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u49 Z2591 49),Z6799,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z317,Z4194,(R Z7643 u88 88),Z317⟩,⟨Z1116,Z5340,Z1116,Z1116⟩,⟨(R Z1817 u103 103),(R (R Z6296 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R (R Z6937 u16 16) u80 80),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z522,Z4470,(R Z7852 u64 64),Z522⟩,⟨Z1321,(R Z5540 u62 62),Z1321,Z1321⟩,⟨Z2165,(R Z6460 u88 88),Z2165,Z2165⟩,⟨(R Z3205 u110 110),Z7082,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,(R (R Z7405 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4811 u62 62),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1444,Z5990,Z1444,Z1444⟩,⟨(R u49 Z2495 49),Z6713,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z178,Z3823,Z7496,Z178⟩,⟨Z1005,Z5193,Z1005,Z1005⟩,⟨(R u93 Z1593 93),Z6156,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2651 u56 56),(R Z6822 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z352 u103 103),Z4265,(R (R Z7687 u64 64) u88 88),(R Z352 u103 103)⟩,⟨Z1149,(R Z5375 u42 42),Z1149,Z1149⟩,⟨Z1848,(R (R Z6332 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u60 Z2961 60),(R Z6958 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z546,(R Z4547 u62 62),Z546,Z546⟩,⟨Z1351,(R (R Z5618 u38 38) u42 42),Z1351,Z1351⟩,⟨Z2199,Z6500,Z2199,Z2199⟩,⟨Z3319,Z7138,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z65 65)⟩,⟨Z924,(R Z4852 u42 42),Z924,Z924⟩,⟨(R u29 Z1473 29),Z6038,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2521 113),Z6738,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z218 u13 13) u37 37),Z3886,Z7537,(R (R Z218 u13 13) u37 37)⟩,⟨Z1031,(R Z5233 u62 62),Z1031,Z1031⟩,⟨(R (R Z1658 u80 80) u88 88),Z6198,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),(R Z6855 u64 64),(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z406,Z4319,(R Z7740 u64 64),Z406⟩,⟨(R Z1197 u88 88),(R Z5422 u38 38),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1864,Z6368,Z1864,Z1864⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6992,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z565,(R (R Z4632 u48 48) u103 103),Z565,Z565⟩,⟨Z1376,(R Z5693 u48 48),Z1376,Z1376⟩,⟨Z2230,Z6550,Z2230,Z2230⟩,⟨Z3372,(R (R Z7197 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,(R (R Z7446 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z959,Z4923,Z959,Z959⟩,⟨(R u93 Z1497 93),Z6078,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2554 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z289,Z4054,Z7586,Z289⟩,⟨(R u93 Z1077 93),Z5314,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1760,(R Z6248 u88 88),Z1760,Z1760⟩,⟨Z2787,Z6892,Z2787,Z2787⟩⟩,⟨⟨Z489,Z4384,Z7785,Z489⟩,⟨(R Z1226 u56 56),(R Z5475 u38 38),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6422,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u60 Z3061 60),(R (R Z7038 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z595,Z4739,Z595,Z595⟩,⟨Z1406,(R (R Z5769 u42 42) u48 48),Z1406,Z1406⟩,⟨Z2269,Z6592,Z2269,Z2269⟩,⟨Z3433,(R (R Z7296 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,Z7351,(R u65 Z20 65)⟩,⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z4790 u38 38),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u60 Z1426 60),Z5964,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2324 109),(R Z6672 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z162,Z3793,(R (R Z7481 u16 16) u80 80),Z162⟩,⟨Z993,Z4991,Z993,Z993⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6124 u88 88),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2605 113),(R Z6805 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z328,Z4210,(R Z7653 u88 88),Z328⟩,⟨Z1121,(R Z5347 u48 48),Z1121,Z1121⟩,⟨Z1822,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1822,Z1822⟩,⟨Z2893,(R (R Z6942 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z529,Z4492,Z529,Z529⟩,⟨Z1328,(R (R Z5554 u38 38) u48 48),Z1328,Z1328⟩,⟨Z2176,(R Z6472 u88 88),Z2176,Z2176⟩,⟨(R Z3209 u110 110),(R Z7107 u88 88),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3550,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4817 u38 38),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1451,Z6004,Z1451,Z1451⟩,⟨(R u113 Z2507 113),(R Z6719 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z184,Z3854,(R Z7503 u88 88),Z184⟩,⟨Z1009,Z5198,Z1009,Z1009⟩,⟨(R Z1628 u64 64),Z6172,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2678 u124 124),Z6832,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z359,Z4273,(R Z7696 u64 64),Z359⟩,⟨Z1160,(R (R Z5382 u38 38) u103 103),Z1160,Z1160⟩,⟨Z1852,(R (R Z6342 u16 16) u80 80),Z1852,Z1852⟩,⟨Z2982,Z6966,Z2982,Z2982⟩⟩,⟨⟨Z551,(R Z4571 u48 48),Z551,Z551⟩,⟨Z1355,(R Z5638 u48 48),Z1355,Z1355⟩,⟨(R Z2214 u47 47),Z6516,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3327,Z7154,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z69 65)⟩,⟨Z928,Z4862,Z928,Z928⟩,⟨(R u93 Z1485 93),Z6048,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2525 49),Z6748,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3990,(R Z7551 u64 64),(R u65 Z233 65)⟩,⟨(R Z1038 u88 88),(R Z5260 u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6210,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2768,Z6867,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z440 65),Z4330,Z7752,(R u65 Z440 65)⟩,⟨Z1202,(R Z5434 u38 38),Z1202,Z1202⟩,⟨(R u109 Z1917 109),Z6382,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z3041,(R Z7000 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z573,(R (R Z4656 u42 42) u48 48),Z573,Z573⟩,⟨Z1382,(R (R Z5720 u38 38) u48 48),Z1382,Z1382⟩,⟨Z2236,Z6560,Z2236,Z2236⟩,⟨Z3384,(R Z7203 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨Z968,Z4939,Z968,Z968⟩,⟨(R u29 Z1501 29),Z6086,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2558 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z296,Z4066,Z7612,Z296⟩,⟨Z1091,(R Z5319 u103 103),Z1091,Z1091⟩,⟨Z1765,Z6258,Z1765,Z1765⟩,⟨(R u63 Z2807 63),(R Z6900 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z505,(R Z4403 u48 48),Z7819,Z505⟩,⟨(R u29 Z1261 29),(R (R Z5489 u42 42) u48 48),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6430,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u60 Z3068 60),(R (R Z7069 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z605,(R Z4743 u103 103),Z605,Z605⟩,⟨Z1410,(R (R (R Z5791 u38 38) u48 48) u103 103),Z1410,Z1410⟩,⟨Z2277,Z6630,Z2277,Z2277⟩,⟨Z3452,(R (R Z7301 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7378,(R u65 Z24 65)⟩,⟨(R Z771 u80 80),(R Z4797 u62 62),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1430,Z5974,Z1430,Z1430⟩,⟨(R u109 Z2409 109),Z6680,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z166,Z3810,(R (R Z7486 u16 16) u80 80),Z166⟩,⟨Z997,(R Z5016 u48 48),Z997,Z997⟩,⟨(R u29 Z1567 29),Z6134,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2615 113),Z6811,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z334,(R Z4235 u48 48),(R Z7667 u88 88),Z334⟩,⟨Z1140,(R Z5355 u103 103),Z1140,Z1140⟩,⟨Z1832,(R (R Z6312 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u113 Z2927 113),Z6946,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z536,(R Z4506 u62 62),Z536,Z536⟩,⟨Z1335,(R (R Z5564 u62 62) u103 103),Z1335,Z1335⟩,⟨(R Z2183 u110 110),(R Z6480 u88 88),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7112 u88 88),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R (R Z7418 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z905,(R Z4824 u62 62),Z905,Z905⟩,⟨(R Z1461 u124 124),Z6012,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u113 Z2511 113),Z6725,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z188,Z3868,(R (R Z7511 u64 64) u88 88),Z188⟩,⟨Z1017,Z5211,Z1017,Z1017⟩,⟨(R (R Z1632 u16 16) u64 64),Z6180,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2713 113),Z6839,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4294 u48 48),(R Z7704 u64 64),(R (R Z377 u16 16) u40 40)⟩,⟨Z1169,(R (R Z5392 u48 48) u103 103),Z1169,Z1169⟩,⟨(R u104 Z1856 104),Z6350,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2993 u124 124),(R Z6975 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z557,(R Z4599 u38 38),Z557,Z557⟩,⟨Z1359,(R Z5658 u48 48),Z1359,Z1359⟩,⟨Z2219,Z6528,Z2219,Z2219⟩,⟨Z3337,(R (R Z7188 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R (R Z7437 u16 16) u80 80),Z88⟩,⟨Z932,(R (R Z4871 u38 38) u48 48),Z932,Z932⟩,⟨(R u93 Z1489 93),Z6058,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2530 49),Z6753,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u14 Z261 14),Z4006,(R Z7566 u64 64),(R u14 Z261 14)⟩,⟨Z1042,(R (R Z5280 u38 38) u48 48),Z1042,Z1042⟩,⟨(R (R Z1733 u38 38) u42 42),Z6224,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u120 Z2774 120),(R Z6873 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z455,(R Z4338 u103 103),(R Z7758 u64 64),Z455⟩,⟨Z1207,(R Z5455 u38 38),Z1207,Z1207⟩,⟨Z1957,Z6394,Z1957,Z1957⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7008 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z580,(R (R Z4701 u48 48) u62 62),Z580,Z580⟩,⟨Z1388,(R (R Z5736 u42 42) u62 62),Z1388,Z1388⟩,⟨Z2240,Z6576,Z2240,Z2240⟩,⟨Z3397,Z7239,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R (R Z7459 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z972,(R Z4945 u42 42),Z972,Z972⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6094,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2577 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z300,Z4079,(R Z7617 u64 64),Z300⟩,⟨Z1099,Z5328,Z1099,Z1099⟩,⟨Z1788,Z6270,Z1788,Z1788⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6916 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z509,(R Z4416 u62 62),(R Z7826 u64 64),Z509⟩,⟨(R u93 Z1287 93),Z5521,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 (R Z2078 u103 103) 104),Z6440,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7073 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4770,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1414,(R (R Z5805 u38 38) u62 62),Z1414,Z1414⟩,⟨Z2286,Z6640,Z2286,Z2286⟩,⟨Z3460,Z7313,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3531,(R (R Z7398 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z776,Z4802,Z776,Z776⟩,⟨Z1434,(R Z5982 u88 88),Z1434,Z1434⟩,⟨(R u104 Z2478 104),(R Z6700 u64 64),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z174,Z3817,Z7490,Z174⟩,⟨Z1001,(R Z5036 u42 42),Z1001,Z1001⟩,⟨(R u93 Z1581 93),Z6146,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2628,(R Z6817 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R Z348 u103 103),Z4254,(R (R Z7672 u64 64) u88 88),(R Z348 u103 103)⟩,⟨(R Z1145 u88 88),(R Z5364 u38 38),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1840 u40 40),(R (R Z6324 u16 16) u80 80),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2939 113),Z6952,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z542,(R Z4534 u48 48),Z542,Z542⟩,⟨Z1344,Z5587,Z1344,Z1344⟩,⟨(R Z2188 u110 110),(R (R Z6492 u64 64) u88 88),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u120 Z3310 120),Z7119,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3577,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u1 Z45 1)⟩,⟨Z920,(R Z4840 u38 38),Z920,Z920⟩,⟨(R Z1465 u124 124),Z6024,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2515 113),Z6734,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z192,Z3882,Z7524,Z192⟩,⟨Z1024,Z5224,Z1024,Z1024⟩,⟨(R Z1654 u88 88),(R Z6188 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2734,(R Z6847 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u104 Z383 104),Z4314,Z7734,(R u104 Z383 104)⟩,⟨Z1174,(R Z5406 u62 62),Z1174,Z1174⟩,⟨Z1860,Z6360,Z1860,Z1860⟩,⟨(R Z2998 u124 124),Z6986,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z561,(R (R Z4614 u38 38) u62 62),Z561,Z561⟩,⟨Z1369,(R (R Z5678 u38 38) u62 62),Z1369,Z1369⟩,⟨Z2223,Z6542,Z2223,Z2223⟩,⟨Z3353,(R (R Z7192 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R (R Z7441 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z941,(R (R Z4884 u42 42) u48 48),Z941,Z941⟩,⟨(R u93 Z1493 93),Z6066,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2550 113),Z6768,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z277,(R Z4031 u48 48),(R Z7576 u88 88),Z277⟩,⟨(R u29 Z1056 29),(R (R Z5296 u42 42) u62 62),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6236 u16 16) u80 80),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2778,(R (R Z6886 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u14 Z471 14),(R Z4362 u62 62),Z7779,(R u14 Z471 14)⟩,⟨Z1215,(R Z5464 u38 38),Z1215,Z1215⟩,⟨Z1969,Z6410,Z1969,Z1969⟩,⟨(R u60 Z3054 60),Z7025,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z590 u16 16),Z4734,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1395,(R (R Z5756 u38 38) u48 48),Z1395,Z1395⟩,⟨Z2251,Z6584,Z2251,Z2251⟩,⟨Z3424,Z7273,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z141,Z3722,(R (R Z7471 u16 16) u80 80),Z141⟩,⟨Z984,Z4955,Z984,Z984⟩,⟨(R u93 Z1530 93),Z6102,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2587 49),Z6793,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z309,(R Z4104 u48 48),(R Z7638 u88 88),Z309⟩,⟨Z1107,(R Z5332 u103 103),Z1107,Z1107⟩,⟨(R Z1812 u103 103),Z6284,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2871 120),(R (R Z6933 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z513,(R Z4450 u48 48),(R Z7832 u64 64),Z513⟩,⟨Z1307,Z5532,Z1307,Z1307⟩,⟨(R u109 Z2121 109),(R Z6452 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7078 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4779 u48 48),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1418,(R (R (R Z5830 u48 48) u62 62) u103 103),Z1418,Z1418⟩,⟨(R Z2293 u124 124),Z6654,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3465,Z7325,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R (R Z7342 u64 64) u88 88),(R u1 Z11 1)⟩,⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4787,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u60 Z1423 60),Z5956,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2321 109),Z6664,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z159,Z3767,(R (R Z7477 u16 16) u80 80),Z159⟩,⟨Z990,Z4979,Z990,Z990⟩,⟨(R u29 Z1554 29),Z6114,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2602 113),Z6800,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z320,Z4198,(R Z7645 u88 88),Z320⟩,⟨Z1117,Z5341,Z1117,Z1117⟩,⟨Z1818,(R (R Z6298 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u120 (R u104 Z2880 104) 120),(R (R Z6939 u16 16) u80 80),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨Z524,Z4476,Z524,Z524⟩,⟨Z1322,(R Z5543 u103 103),Z1322,Z1322⟩,⟨Z2166,(R Z6466 u88 88),Z2166,Z2166⟩,⟨Z3206,(R Z7095 u88 88),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,(R (R Z7406 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4814,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1445,Z5992,Z1445,Z1445⟩,⟨(R u49 Z2497 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z179,Z3825,Z7499,Z179⟩,⟨Z1006,Z5194,Z1006,Z1006⟩,⟨(R Z1604 u127 127),Z6162,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u120 Z2661 120),(R Z6823 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z353,Z4266,Z7688,Z353⟩,⟨Z1154,Z5376,Z1154,Z1154⟩,⟨(R u104 Z1849 104),(R (R Z6334 u16 16) u80 80),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2971 u42 42) u62 62),(R Z6959 u88 88),(R (R Z2971 u42 42) u62 62),(R (R Z2971 u42 42) u62 62)⟩⟩,⟨⟨Z547,(R Z4555 u38 38),Z547,Z547⟩,⟨Z1352,(R (R Z5620 u38 38) u48 48),Z1352,Z1352⟩,⟨Z2209,Z6508,Z2209,Z2209⟩,⟨Z3320,Z7139,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z66 65)⟩,⟨Z925,(R Z4854 u48 48),Z925,Z925⟩,⟨(R u29 Z1477 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2522,Z6739,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z221 65),Z3974,Z7546,(R u65 Z221 65)⟩,⟨Z1035,(R Z5242 u48 48),Z1035,Z1035⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6200,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),Z6863,(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4322,Z7748,(R u1 Z408 1)⟩,⟨(R Z1198 u88 88),(R Z5424 u42 42),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1868,Z6374,Z1868,Z1868⟩,⟨(R u60 Z3009 60),Z6994,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z567,(R (R Z4643 u62 62) u103 103),Z567,Z567⟩,⟨Z1377,(R (R Z5700 u48 48) u62 62),Z1377,Z1377⟩,⟨Z2231,Z6552,Z2231,Z2231⟩,⟨Z3373,(R (R Z7198 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R (R Z7447 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z960,(R Z4929 u103 103),Z960,Z960⟩,⟨(R u93 Z1498 93),Z6080,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2555 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z4055,Z7590,Z292⟩,⟨(R u93 Z1082 93),Z5315,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1761,Z6252,Z1761,Z1761⟩,⟨(R u63 Z2801 63),Z6894,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z499,(R Z4388 u38 38),(R Z7786 u64 64),Z499⟩,⟨Z1254,(R (R Z5476 u38 38) u48 48),Z1254,Z1254⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6424,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u60 Z3062 60),(R (R Z7053 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z599,Z4740,Z599,Z599⟩,⟨Z1407,(R (R Z5772 u42 42) u62 62),Z1407,Z1407⟩,⟨Z2270,Z6594,Z2270,Z2270⟩,⟨Z3434,(R (R Z7297 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,Z7364,(R u65 Z21 65)⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z4791 u103 103),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1427,Z5968,Z1427,Z1427⟩,⟨(R u109 Z2325 109),Z6674,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z163,Z3794,(R (R (R Z7482 u16 16) u64 64) u80 80),Z163⟩,⟨Z994,(R Z4997 u48 48),Z994,Z994⟩,⟨(R u29 Z1564 29),Z6128,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2612 113),(R Z6806 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z329,Z4211,(R Z7654 u88 88),Z329⟩,⟨Z1127,(R Z5350 u62 62),Z1127,Z1127⟩,⟨Z1826,(R (R Z6306 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u49 Z2895 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z531,(R Z4494 u48 48),Z531,Z531⟩,⟨Z1329,(R (R Z5559 u42 42) u103 103),Z1329,Z1329⟩,⟨Z2177,(R Z6474 u88 88),Z2177,Z2177⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7108 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3551,(R (R Z7412 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z883,(R Z4818 u103 103),Z883,Z883⟩,⟨Z1453,Z6006,Z1453,Z1453⟩,⟨(R u113 Z2508 113),Z6721,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z185,Z3860,(R Z7505 u88 88),Z185⟩,⟨Z1010,(R Z5200 u103 103),Z1010,Z1010⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6174 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2682 49),Z6833,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z365,Z4276,Z7698,Z365⟩,⟨Z1161,(R (R Z5385 u38 38) u48 48),Z1161,Z1161⟩,⟨Z1853,(R (R Z6344 u16 16) u80 80),Z1853,Z1853⟩,⟨Z2989,(R Z6970 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z554,(R Z4572 u48 48),Z554,Z554⟩,⟨Z1356,(R (R Z5645 u48 48) u62 62),Z1356,Z1356⟩,⟨(R (R Z2215 u41 41) u47 47),Z6518,(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,⟨Z3328,(R (R Z7173 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u65 Z70 65)⟩,⟨Z929,(R Z4863 u48 48),Z929,Z929⟩,⟨(R u93 Z1486 93),Z6050,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2526 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3994,Z7552,(R u65 Z239 65)⟩,⟨Z1039,(R Z5263 u48 48),Z1039,Z1039⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6212,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2770,(R Z6868 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z441 65),(R Z4333 u38 38),(R Z7753 u64 64),(R u65 Z441 65)⟩,⟨Z1203,(R Z5438 u48 48),Z1203,Z1203⟩,⟨(R Z1920 u103 103),Z6384,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z3045,Z7002,Z3045,Z3045⟩⟩,⟨⟨Z574,(R (R Z4666 u42 42) u62 62),Z574,Z574⟩,⟨Z1383,(R (R Z5723 u38 38) u62 62),Z1383,Z1383⟩,⟨Z2237,Z6564,Z2237,Z2237⟩,⟨Z3385,(R Z7227 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,(R (R Z7454 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z969,Z4940,Z969,Z969⟩,⟨(R u29 Z1502 29),Z6088,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2574,(R (R Z6784 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z297 u78 78),Z4070,Z7613,(R Z297 u78 78)⟩,⟨Z1095,(R Z5320 u42 42),Z1095,Z1095⟩,⟨Z1770,Z6260,Z1770,Z1770⟩,⟨(R Z2810 u56 56),(R (R Z6902 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4404 u48 48),Z7821,(R Z506 u78 78)⟩,⟨(R u29 Z1267 29),(R Z5494 u48 48),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6432,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u60 Z3072 60),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z606,(R Z4746 u48 48),Z606,Z606⟩,⟨Z1411,(R (R (R Z5794 u38 38) u62 62) u103 103),Z1411,Z1411⟩,⟨Z2279,Z6632,Z2279,Z2279⟩,⟨Z3454,(R (R Z7302 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,Z7380,(R u65 Z25 65)⟩,⟨(R Z772 u80 80),Z4799,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u60 Z1431 60),Z5976,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2412 109),(R Z6688 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z167,Z3811,(R (R (R Z7487 u16 16) u64 64) u80 80),Z167⟩,⟨Z998,(R (R Z5024 u38 38) u48 48),Z998,Z998⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6136,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2616 113),Z6812,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z340,(R Z4236 u48 48),(R Z7668 u88 88),Z340⟩,⟨(R Z1142 u88 88),Z5357,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1833,(R (R Z6314 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2928 113),(R Z6947 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z538,Z4515,Z538,Z538⟩,⟨Z1337,(R (R Z5567 u42 42) u48 48),Z1337,Z1337⟩,⟨(R Z2184 u110 110),(R Z6484 u88 88),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u120 Z3304 120),(R Z7113 u88 88),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R (R Z7419 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z906,(R Z4829 u38 38),Z906,Z906⟩,⟨(R Z1462 u124 124),Z6014,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2512 113),Z6726,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z189,Z3875,Z7516,Z189⟩,⟨Z1018,(R Z5213 u38 38),Z1018,Z1018⟩,⟨Z1639,Z6182,Z1639,Z1639⟩,⟨(R u113 Z2719 113),Z6841,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4295 u48 48),Z7716,(R (R Z378 u16 16) u40 40)⟩,⟨Z1170,(R (R Z5398 u42 42) u48 48),Z1170,Z1170⟩,⟨(R u104 Z1857 104),(R Z6354 u88 88),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2994 u124 124),(R Z6976 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z558,(R (R Z4602 u38 38) u48 48),Z558,Z558⟩,⟨Z1360,Z5666,Z1360,Z1360⟩,⟨Z2220,(R Z6532 u64 64),Z2220,Z2220⟩,⟨Z3339,(R (R Z7189 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,(R (R Z7438 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z933,(R (R Z4874 u38 38) u62 62),Z933,Z933⟩,⟨(R u93 Z1490 93),Z6060,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2531 49),Z6757,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u14 Z264 14),Z4007,(R Z7567 u88 88),(R u14 Z264 14)⟩,⟨(R u29 Z1044 29),(R (R Z5287 u48 48) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6228,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u120 Z2775 120),Z6875,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z459,Z4346,(R Z7762 u64 64),Z459⟩,⟨Z1209,(R Z5457 u42 42),Z1209,Z1209⟩,⟨(R u104 Z1962 104),(R Z6402 u88 88),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z3049 u124 124),Z7016,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z581,(R (R Z4702 u48 48) u62 62),Z581,Z581⟩,⟨Z1390,(R Z5738 u48 48),Z1390,Z1390⟩,⟨Z2241,Z6578,Z2241,Z2241⟩,⟨Z3413,Z7241,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z128 65)⟩,⟨Z979,Z4946,Z979,Z979⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6096,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2578 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z303,Z4084,Z7618,Z303⟩,⟨Z1101,Z5329,Z1101,Z1101⟩,⟨Z1789,Z6272,Z1789,Z1789⟩,⟨(R u120 Z2867 120),(R (R Z6917 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z510 u78 78),Z4422,(R Z7829 u64 64),(R Z510 u78 78)⟩,⟨(R u93 Z1292 93),(R Z5524 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z6444,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7075 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4773,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1415,(R (R (R Z5809 u38 38) u48 48) u62 62),Z1415,Z1415⟩,⟨(R Z2289 u124 124),Z6644,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3462,Z7318,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3536,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4804 u38 38),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1440,(R Z5984 u88 88),Z1440,Z1440⟩,⟨(R (R Z2484 u80 80) u110 110),Z6704,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨Z175,Z3818,Z7492,Z175⟩,⟨Z1002,(R (R Z5037 u42 42) u48 48),Z1002,Z1002⟩,⟨(R u93 Z1582 93),Z6148,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u60 Z2637 60),(R Z6818 u88 88),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z349 u103 103),Z4258,(R (R Z7677 u64 64) u88 88),(R Z349 u103 103)⟩,⟨Z1146,(R Z5366 u42 42),Z1146,Z1146⟩,⟨(R u104 Z1845 104),(R (R Z6326 u16 16) u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2942,Z6953,Z2942,Z2942⟩⟩,⟨⟨Z543,(R Z4535 u48 48),Z543,Z543⟩,⟨Z1347,(R Z5593 u48 48),Z1347,Z1347⟩,⟨Z2189,Z6494,Z2189,Z2189⟩,⟨(R (R Z3313 u124 124) u127 127),Z7128,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3578,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z62 65)⟩,⟨Z921,(R Z4844 u48 48),Z921,Z921⟩,⟨(R u29 Z1468 29),(R Z6028 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2517 113),Z6735,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z193,Z3883,Z7532,Z193⟩,⟨Z1025,Z5225,Z1025,Z1025⟩,⟨(R Z1655 u80 80),Z6192,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),Z6849,(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨(R u104 Z386 104),Z4315,Z7735,(R u104 Z386 104)⟩,⟨Z1193,(R (R Z5410 u48 48) u62 62),Z1193,Z1193⟩,⟨(R u104 Z1861 104),Z6362,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2999,Z6987,Z2999,Z2999⟩⟩,⟨⟨Z562,(R (R Z4615 u38 38) u62 62),Z562,Z562⟩,⟨Z1370,(R Z5681 u103 103),Z1370,Z1370⟩,⟨Z2224,Z6544,Z2224,Z2224⟩,⟨Z3357,(R (R Z7193 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R (R Z7442 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z945,(R (R Z4887 u42 42) u62 62),Z945,Z945⟩,⟨(R u93 Z1494 93),Z6068,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2551 113),Z6772,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z283,(R Z4032 u48 48),(R (R Z7577 u64 64) u88 88),Z283⟩,⟨(R u29 Z1057 29),(R Z5298 u48 48),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1749,Z6238,Z1749,Z1749⟩,⟨Z2779,Z6887,Z2779,Z2779⟩⟩,⟨⟨(R u14 Z476 14),Z4370,Z7780,(R u14 Z476 14)⟩,⟨Z1218,(R Z5468 u48 48),Z1218,Z1218⟩,⟨(R Z1975 u110 110),Z6412,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u60 Z3055 60),(R Z7026 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z591 u16 16),Z4735,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1396,(R (R Z5759 u38 38) u62 62),Z1396,Z1396⟩,⟨(R u60 Z2252 60),Z6586,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3427,(R (R Z7293 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z147,Z3726,(R (R Z7472 u16 16) u80 80),Z147⟩,⟨Z985,(R Z4957 u38 38),Z985,Z985⟩,⟨(R u93 Z1531 93),Z6106,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2588 49),(R Z6794 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z310,(R Z4114 u62 62),(R Z7639 u88 88),Z310⟩,⟨Z1108,(R Z5333 u42 42),Z1108,Z1108⟩,⟨(R Z1813 u103 103),Z6286,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 (R u104 Z2872 104) 120),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z515,(R Z4451 u48 48),(R Z7836 u64 64),Z515⟩,⟨Z1309,(R Z5534 u103 103),Z1309,Z1309⟩,⟨(R u109 Z2122 109),(R Z6454 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3195,(R (R Z7079 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨(R Z617 u80 80),(R Z4782 u62 62),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1419,(R (R Z5838 u42 42) u48 48),Z1419,Z1419⟩,⟨(R Z2294 u124 124),Z6656,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3488,Z7330,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37730 ok37730)
