import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s37087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 303139) (lf 8265096187314162008080) (lf 303139) (lf 303139)) (node (lf 106115691405471) (lf 8265096218100487585864) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241820749) (lf 792711603769704462) (lf 6241820749) (lf 6241820749))) (node (node (lf 9731907719) (lf 89620398440472) (lf 9731907719) (lf 9731907719)) (node (lf 24741897609229) (lf 8265096191712208519192) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 14161576004) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 96768432144426) (lf 15638257831) (lf 15638257831))) (node (node (lf 711647915559436422) (lf 927848737165393964) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 92487031319406406334308386) (lf 6862999530218191224862) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405532717199) (lf 130856045281348) (lf 131405532717199) (lf 131405532717199)) (node (lf 134706483601589) (lf 882795691481989156) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 954846693886673028) (lf 711647907975233552) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 7600878312461798129716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 581655) (lf 107761535320076) (lf 581655) (lf 581655)) (node (lf 3490073) (lf 1099009162774216752) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 7084261376612771282968) (lf 15369347237) (lf 15369347237)) (node (lf 1597507) (lf 14966423564) (lf 1597507) (lf 1597507)) (node (lf 193520556802128) (lf 104463537258516) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 9597722763) (lf 1008895936929988632) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 918828887084204060) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15772262603) (lf 1044951123033391140) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 15973351472) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389073414974177288) (lf 1008913530995081268) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8929061901273685835922) (lf 7527109338470707314718) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436465169) (lf 7674476113383164837896) (lf 5436465169) (lf 5436465169)) (node (lf 2056435) (lf 1071986464827211814) (lf 2056435) (lf 2056435))) (node (node (lf 10671546503) (lf 7379409277394614468624) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550600218) (lf 8265042163909842763828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002143725928598) (lf 6567806579146423091212) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3326245) (lf 1062957271447273532) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 11879637129) (lf 7379508360984463310872) (lf 11879637129) (lf 11879637129)) (node (lf 125908377182341) (lf 130856850128908) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892515) (lf 8707655917696434176020) (lf 1892515) (lf 1892515))) (node (node (lf 81000834017446539126980612) (lf 112163272884252) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288686631) (lf 927841584031383580) (lf 3288686631) (lf 3288686631)) (node (lf 100344827939109294114947084) (lf 122607358148656) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676909) (lf 15973466174) (lf 15906676909) (lf 15906676909))) (node (node (lf 7674638247921714299016) (lf 954870335869190202) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7852171301) (lf 8265096195010743402526) (lf 7852171301) (lf 7852171301)) (node (lf 123709085573265) (lf 7231862342004387381256) (lf 123709085573265) (lf 123709085573265)) (node (lf 1843393) (lf 7231979454286396899370) (lf 1843393) (lf 1843393))) (node (node (lf 1269787) (lf 7379508356586416799760) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 8265042165009354391606) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101272217) (lf 882782497342455820) (lf 15101272217) (lf 15101272217)) (node (lf 3350935) (lf 1099009166532313192) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 878288798419763216) (lf 11208351879) (lf 11208351879)) (node (lf 7181131819) (lf 7822257240352062128152) (lf 7181131819) (lf 7181131819)) (node (lf 1646665) (lf 950373880517230612) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 96768029491236) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 837756396606275614) (lf 1171471) (lf 1171471)) (node (lf 4362477585) (lf 954873077803057180) (lf 4362477585) (lf 4362477585)) (node (lf 8707854109071898132676) (lf 116011630624828) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 202317119488048) (lf 7010528450110397169700) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 29139004497941) (lf 954876383787122766) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 8264979109117012951084) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 78074720927756) (lf 64327135043605) (lf 64327135043605)) (node (lf 3244301) (lf 936845484885508144) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663780156267462668) (lf 7822257235954015617040) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738356211743) (lf 8265069188806141919290) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810587) (lf 1071986463082381324) (lf 1810587) (lf 1810587)) (lf 3490121)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 819738698689249304) (lf 1351843) (lf 1351843)) (node (lf 105565935583414) (lf 950336496316022792) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101305037) (lf 1044913185855340558) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490004103) (lf 810737553325326360) (lf 13490004103) (lf 13490004103)) (node (lf 59926403964941) (lf 837756396002066460) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 15839420524) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 107763548586026) (lf 16577781927) (lf 16577781927))) (node (node (lf 927828394254614662) (lf 819754099167117364) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 100617462112403) (lf 7600869293167915466782) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092566125265038) (lf 130856045379664) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 134705544077493) (lf 130852890050596) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1237015) (lf 837748699420655632) (lf 1237015) (lf 1237015)) (node (lf 532535) (lf 7379535397975390371892) (lf 532535) (lf 532535)) (node (lf 1777863) (lf 15973056524) (lf 1777863) (lf 1777863)) (node (lf 3473693) (lf 130853829574706) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 6641602569237720039448) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 1004396184787566604) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 134150351650836) (lf 843877) (lf 843877))) (node (node (lf 10403045515) (lf 94562496643100) (lf 10403045515) (lf 10403045515)) (node (lf 95119232770189) (lf 819754091852234780) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772246155) (lf 130856045019172) (lf 15772246155) (lf 15772246155)) (node (lf 16846282987) (lf 114361155321906) (lf 16846282987) (lf 16846282987))) (node (node (lf 79724190736521) (lf 918841538581725238) (lf 79724190736521) (lf 79724190736521)) (node (lf 3557187605) (lf 7379562407478526738462) (lf 3557187605) (lf 3557187605)) (node (lf 6510223437) (lf 666607515668217864) (lf 6510223437) (lf 6510223437)) (node (lf 16846250171) (lf 7674638261661448142890) (lf 16846250171) (lf 16846250171))) (node (node (lf 1253401) (lf 8264852992934283558928) (lf 1253401) (lf 1253401)) (node (lf 138001528610995) (lf 8265096207105371308084) (lf 138001528610995) (lf 138001528610995)) (node (lf 729173) (lf 8560054939110678544396) (lf 729173) (lf 729173)) (node (lf 3162411) (lf 130855843004476) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 15637815461) (lf 8264952076524132401176) (lf 15637815461) (lf 15637815461)) (node (lf 8412670170696942895236) (lf 14966439950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 855765297222090772) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787531) (lf 123158389325852) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288653839) (lf 900822184887795740) (lf 3288653839) (lf 3288653839)) (node (lf 114912724082829) (lf 1004417077924724784) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040935654) (lf 127557308317776) (lf 16040935654) (lf 16040935654))) (node (node (lf 1204243) (lf 918839888039215168) (lf 1204243) (lf 1204243)) (node (lf 64325524299797) (lf 7527082324569524437036) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709085524113) (lf 1071950178929688584) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227907) (lf 1071961176327831594) (lf 3227907) (lf 3227907))) (node (node (lf 3959676955) (lf 8264952072126085890064) (lf 3959676955) (lf 3959676955)) (node (lf 35738221977645) (lf 8265096208204882935862) (lf 35738221977645) (lf 35738221977645)) (node (lf 1007709) (lf 130851279437836) (lf 1007709) (lf 1007709)) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 819744752043212816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129205167022219) (lf 7600923333064909127704) (lf 129205167022219) (lf 129205167022219)) (node (lf 57729259970569) (lf 1098994317488193556) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 107763145932836) (lf 16443613413) (lf 16443613413))) (node (node (lf 43432789811215) (lf 900809546275553310) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362477613) (lf 1008918473160097820) (lf 4362477613) (lf 4362477613)) (node (lf 8707854107422429315212) (lf 129756532932668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 1071950180808736804) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 684626310076760080) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309031) (lf 7822284272944942678060) (lf 4228309031) (lf 4228309031)) (node (lf 119311307415701) (lf 1071934786035105804) (lf 119311307415701) (lf 119311307415701)) (node (lf 3375377) (lf 1098975073886765104) (lf 3375377) (lf 3375377))) (node (node (lf 1288063580369010710) (lf 7600923328666862616592) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4362592287) (lf 7822320312737077985344) (lf 4362592287) (lf 4362592287)) (node (lf 1826971) (lf 9529950222) (lf 1826971) (lf 1826971)) (lf 3490125)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 918817891967795224) (lf 1351717) (lf 1351717)) (node (lf 105015844192414) (lf 950356287525617672) (lf 105015844192414) (lf 105015844192414)) (node (lf 1810637) (lf 1071971070053580814) (lf 1810637) (lf 1810637))) (node (node (lf 110511187370117) (lf 878301993096364056) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538393350157) (lf 927828389891653660) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560226109437932765320) (lf 1949919) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 860263) (lf 15973302314) (lf 860263) (lf 860263))) (node (node (lf 44531361898509) (lf 837768497676632116) (lf 44531361898509) (lf 44531361898509)) (node (lf 133602810945683) (lf 7084369466302363254814) (lf 133602810945683) (lf 133602810945683)) (node (lf 53331750412365) (lf 130857453813843) (lf 53331750412365) (lf 53331750412365)) (node (lf 135805928259766) (lf 8707908128071660404772) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 2080563207) (lf 927820693310242832) (lf 2080563207) (lf 2080563207)) (node (lf 532505) (lf 8264979113515059462196) (lf 532505) (lf 532505)) (node (lf 2023635) (lf 6567779557548658819084) (lf 2023635) (lf 2023635)) (node (lf 3440927) (lf 1071986465632518194) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 12282290311) (lf 7379472332187444281368) (lf 12282290311) (lf 12282290311)) (node (lf 97926681079912863791333380) (lf 116007872462860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 738671706776043540) (lf 1892581) (lf 1892581))) (node (node (lf 13624500363) (lf 107214597963804) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577765) (lf 918833285130780700) (lf 130304007577765) (lf 130304007577765)) (node (lf 42336231399437) (lf 1044951123167608870) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 13153894460) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059465) (lf 878307492936286266) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325524299827) (lf 8265006123018195828766) (lf 64325524299827) (lf 64325524299827)) (node (lf 53331750363153) (lf 9127297032) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007261) (lf 801734196187250730) (lf 2007261) (lf 2007261))) (node (node (lf 84122774184073) (lf 7084324422609508073488) (lf 84122774184073) (lf 84122774184073)) (node (lf 855786745484361882) (lf 7600896327959819272246) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288921) (lf 792710504258076684) (lf 6510288921) (lf 6510288921)) (node (lf 3195187) (lf 1099008059235991612) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (node (lf 127555161342116) (lf 7527091320773662916632) (lf 127555161342116) (lf 127555161342116)) (node (lf 6912811079) (lf 116008006680590) (lf 6912811079) (lf 6912811079)) (node (lf 7315726437) (lf 1062930883168141332) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552868493) (lf 810737553727979550) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228177935) (lf 1008908577555300380) (lf 4228177935) (lf 4228177935)) (node (lf 130306155323589) (lf 1062972119417978928) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877774) (lf 129757942218856) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12013707411) (lf 954870336271843392) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 7379517379178834346028) (lf 134702322573461) (lf 134702322573461)) (node (lf 1008921229322158224) (lf 936823494652952584) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3350935) (lf 1071984266072358954) (lf 3350935) (lf 3350935))) (node (node (lf 12550627475) (lf 7527091316375616405520) (lf 12550627475) (lf 12550627475)) (node (lf 95507501207548606221221916) (lf 7822284280641524072506) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1007691) (lf 8707718963693170966540) (lf 1007691) (lf 1007691)) (lf 3227973))) (node (node (node (lf 40133852274697) (lf 864780748316999696) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913990596238000266) (lf 7600959361861928157208) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754491495030974873608) (lf 14161362986) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443547813) (lf 15973253156) (lf 16443547813) (lf 16443547813))) (node (node (lf 5301854223) (lf 954849988058832926) (lf 5301854223) (lf 5301854223)) (node (lf 11879686289) (lf 6641602572536254922782) (lf 11879686289) (lf 11879686289)) (node (lf 12322785372643846045710) (lf 15973736508) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 9224480056519836713138) (lf 8560081973902582349860) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516071190675) (lf 6715299469142098378768) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802505322675) (lf 8265042159511796252716) (lf 135802505322675) (lf 135802505322675)) (node (lf 8117540287063797563540) (lf 666609714691473420) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3490065) (lf 8707800048277673082928) (lf 3490065) (lf 3490065))) (node (node (lf 87421577519247) (lf 7600959357463881646096) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 8265060184905422045248) (lf 4228341791) (lf 4228341791)) (node (lf 2056395) (lf 15973072910) (lf 2056395) (lf 2056395)) (lf 3490127)))) (node (node (node (node (lf 1335435) (lf 3228003) (lf 1335435) (lf 1335435)) (node (lf 10773348927598900822020) (lf 6346391613663047041048) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362575921) (lf 1062965519663857672) (lf 4362575921) (lf 4362575921)) (node (lf 1843297) (lf 93468420816916) (lf 1843297) (lf 1843297))) (node (node (lf 13490135177) (lf 878304192119652376) (lf 13490135177) (lf 13490135177)) (node (lf 59927477723173) (lf 819749693805658140) (lf 59927477723173) (lf 59927477723173)) (node (lf 1663051) (lf 116009483075620) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 107763951239216) (lf 15638241481) (lf 15638241481))) (node (node (lf 26939175837705) (lf 918841538447507508) (lf 26939175837705) (lf 26939175837705)) (node (lf 6863008549520194945170) (lf 7822239229252087496734) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5436465225) (lf 1099008065611399276) (lf 5436465225) (lf 5436465225)) (node (lf 1007731) (lf 792724797909237798) (lf 1007731) (lf 1007731))) (node (node (lf 10268893319) (lf 6641539514444890226704) (lf 10268893319) (lf 10268893319)) (node (lf 34638710399019) (lf 7822284277342989189172) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826967) (lf 8707601870102859120652) (lf 1826967) (lf 1826967)) (node (lf 3178789) (lf 130854634897468) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 8264916047727113371672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377215173) (lf 1062965519932293132) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 765693304540315668) (lf 1876131) (lf 1876131))) (node (node (lf 42333143965709) (lf 107215269134364) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062946280693907620) (lf 837769590141796380) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59928551661581) (lf 122606955495466) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 1949756) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114910844559501) (lf 927848738104918074) (lf 114910844559501) (lf 114910844559501)) (node (lf 4094074917) (lf 8265042151815214858270) (lf 4094074917) (lf 4094074917)) (node (lf 123709085573325) (lf 129751499767816) (lf 123709085573325) (lf 123709085573325)) (node (lf 25636585534) (lf 1044928579018129450) (lf 25636585534) (lf 25636585534))) (node (node (lf 118757524684948) (lf 8264916043329066860560) (lf 118757524684948) (lf 118757524684948)) (node (lf 1126002723126591642) (lf 7527136373262611120182) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272277) (lf 8707655913298387664908) (lf 15101272277) (lf 15101272277)) (node (lf 3178813) (lf 1071984268622495824) (lf 3178813) (lf 3178813)))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 127555161325704) (lf 7084387477402337886232) (lf 127555161325704) (lf 127555161325704)) (node (lf 15503843527) (lf 950350790772703252) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 1071971070456234004) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046280383705464964) (lf 819744752982736926) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 954868679756480540) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 1062965522482430002) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047094321) (lf 16376512628) (lf 7047094321) (lf 7047094321))) (node (node (lf 1220629) (lf 1008916280780783688) (lf 1220629) (lf 1220629)) (node (lf 134152566751380) (lf 8264961094718503436332) (lf 134152566751380) (lf 134152566751380)) (node (lf 1728707) (lf 8560226073697495678984) (lf 1728707) (lf 1728707)) (node (lf 3227913) (lf 7674647272159237783600) (lf 3227913) (lf 3227913))) (node (node (lf 10478020865789331144716) (lf 7084387473004291375120) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564735) (lf 8265042167208377647162) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 8707800028486463782924) (lf 1827037) (lf 1827037)) (lf 3375433))) (node (node (node (lf 9740205143286557491204) (lf 954852740864573456) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33538393350187) (lf 7822338305145354944536) (lf 33538393350187) (lf 33538393350187)) (node (lf 128106595147973) (lf 14161428530) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 11140562982) (lf 7047274535) (lf 7047274535))) (node (node (lf 113809185431687) (lf 810742494416699427) (lf 113809185431687) (lf 113809185431687)) (node (lf 1466419) (lf 7379472335485979164702) (lf 1466419) (lf 1466419)) (node (lf 114912858300559) (lf 1062965523287736382) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852433461) (lf 7674647265562168016932) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108257235077) (lf 7526956208386795044880) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220161190) (lf 6863008549512073887796) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 729159) (lf 93467883945996) (lf 729159) (lf 729159)) (node (lf 3375385) (lf 1071984266475012144) (lf 3375385) (lf 3375385))) (node (node (lf 999903581552459926) (lf 7822338300747308433424) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516151) (lf 7600977402648716738632) (lf 516151) (lf 516151)) (node (lf 1810525) (lf 1071947980309053454) (lf 1810525) (lf 1810525)) (lf 3424597))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 711652306021744664) (lf 319523) (lf 319523)) (node (lf 106115691372703) (lf 8265069198701746569292) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820701) (lf 1071953477867274254) (lf 6241820701) (lf 6241820701))) (node (node (lf 110510650499207) (lf 107212584484888) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403964965) (lf 774706000279355420) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 14161674320) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 97867943788586) (lf 16577847527) (lf 16577847527))) (node (node (lf 927820697673220230) (lf 1008900885470511148) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 92487031301390908245950482) (lf 7084360459103108497438) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092566125297862) (lf 1098994320709419076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443547861) (lf 936838887815741476) (lf 16443547861) (lf 16443547861))) (node (node (lf 954862087250813074) (lf 774698303697944592) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3691421721) (lf 7822239241346715402292) (lf 3691421721) (lf 3691421721)) (node (lf 1540279456575832086) (lf 114358605185036) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 3375389) (lf 855781789896507442) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 7526983234382605828120) (lf 12148056197) (lf 12148056197)) (node (lf 565315) (lf 950349690724188172) (lf 565315) (lf 565315)) (node (lf 193520556769360) (lf 114359142055956) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 10403029131) (lf 1008913529116033048) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292645) (lf 927836086473162780) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 1044957720103157796) (lf 13758980235) (lf 13758980235)) (node (lf 16846266603) (lf 134152230699056) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035389090457605750796) (lf 878304194132918326) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1482805) (lf 7600896314765679738910) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 1071933686255026184) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056427) (lf 792726996932493354) (lf 2056427) (lf 2056427))) (node (node (lf 12282224791) (lf 7526983229984559317008) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124557991190806554) (lf 7600977391653600460852) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777753) (lf 765688906493804556) (lf 1777753) (lf 1777753)) (node (lf 3162407) (lf 130855037599804) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3473785) (lf 11074117765) (lf 11074117765)) (node (lf 15637815463) (lf 7527082313574408159256) (lf 15637815463) (lf 15637815463)) (node (lf 8412670172896167502018) (lf 1098994316951322636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 1071953478269927444) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017453136196747268) (lf 113262784528412) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228259883) (lf 954863182198259740) (lf 4228259883) (lf 4228259883)) (node (lf 100344827939109294114897932) (lf 950363986791481392) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906480301) (lf 114362363281476) (lf 15906480301) (lf 15906480301))) (node (node (lf 936845489248256140) (lf 1008913531397734458) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 7852171285) (lf 6715425585324827770924) (lf 7852171285) (lf 7852171285)) (node (lf 123709085556937) (lf 1071947979906400264) (lf 123709085556937) (lf 123709085556937)) (node (lf 1835200) (lf 7674701312056231444522) (lf 1835200) (lf 1835200))) (node (node (lf 2080612379) (lf 7527082309176361648144) (lf 2080612379) (lf 2080612379)) (node (lf 33539064504365) (lf 7822338321638029361206) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564270233) (lf 936825693676208140) (lf 14564270233) (lf 14564270233)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 878296495001272336) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 8264979098121896673304) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 40136939708425) (lf 1044951121959649300) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 97867541135396) (lf 16443580645) (lf 16443580645))) (node (node (lf 1140973579) (lf 878304192522305566) (lf 1140973579) (lf 1140973579)) (node (lf 532529) (lf 1008916274136809500) (lf 532529) (lf 532529)) (node (lf 8117504253868195217548) (lf 116012436029500) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657384043480219696) (lf 7674611236765148987428) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 46731190542357) (lf 1008919579315667022) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309043) (lf 7379562415175108132908) (lf 4228309043) (lf 4228309043)) (node (lf 102762974726248130400632900) (lf 6051171644292049518604) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3260685) (lf 1044931877553012784) (lf 3260685) (lf 3260685))) (node (node (lf 10478164998020038557708) (lf 8264979093723850162192) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4362592311) (lf 8265096210403906191418) (lf 4362592311) (lf 4362592311)) (node (lf 1827027) (lf 9003074034455920082956) (lf 1827027) (lf 1827027)) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 837753097467166744) (lf 1368227) (lf 1368227)) (node (lf 864796144299327646) (lf 1004379691844468744) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843421) (lf 130851413655566) (lf 1843421) (lf 1843421))) (node (node (lf 84122371432581) (lf 819738698689306648) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538393350181) (lf 864777994168942620) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035209) (lf 15839518828) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 114360618450986) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 819754092724666420) (lf 1187857) (lf 1187857)) (node (lf 133602945179827) (lf 7822230222052832739358) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092016033906830) (lf 130856850686032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1103514964915290292) (lf 1098968476816998436) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 2080579607) (lf 864770297587531792) (lf 2080579607) (lf 2080579607)) (node (lf 450585) (lf 7527109350565335220276) (lf 450585) (lf 450585)) (node (lf 2023641) (lf 134149814779916) (lf 2023641) (lf 2023641)) (node (lf 3522845) (lf 8707718984583891894322) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 6715389545532692463640) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 950356287794053132) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 6272631656766815633428) (lf 876647) (lf 876647))) (node (node (lf 11476787339) (lf 107213926793244) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125925) (lf 837768490630152220) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634004080183119200394) (lf 130856850325540) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 129754318340146) (lf 16040943819) (lf 16040943819))) (node (node (lf 97316511015053) (lf 927848737836482614) (lf 97316511015053) (lf 97316511015053)) (node (lf 7852171315) (lf 7527136360068471586846) (lf 7852171315) (lf 7852171315)) (node (lf 53331750395921) (lf 93467615510536) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056437) (lf 8560081977201117233194) (lf 2056437) (lf 2056437))) (node (node (lf 1677910025) (lf 6641602564839673528336) (lf 1677910025) (lf 1677910025)) (node (lf 105015911211163) (lf 7084387493895012302902) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385241) (lf 8707628891700623392780) (lf 5973385241) (lf 5973385241)) (node (lf 3391789) (lf 1062977062656868412) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 15637717129) (lf 6863008534118911098904) (lf 15637717129) (lf 15637717129)) (node (lf 8412670172895966150788) (lf 950350790370050062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 882786895388966932) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835723) (lf 774706000279396382) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228259855) (lf 918836583665713180) (lf 4228259855) (lf 4228259855)) (node (lf 130305886871749) (lf 1044951123838697520) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877774) (lf 129756331606096) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3422724115) (lf 918841539252813888) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 8264952087519248678956) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008921229322191048) (lf 792708305234821128) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3252619) (lf 8560226092389193351210) (lf 3252619) (lf 3252619))) (node (node (lf 10671579283) (lf 6863008529720864587792) (lf 10671579283) (lf 10671579283)) (node (lf 35738221977629) (lf 7379562422871689527354) (lf 35738221977629) (lf 35738221977629)) (node (lf 761883) (lf 1098955282677465100) (lf 761883) (lf 761883)) (lf 3547567))) (node (node (node (lf 1122313) (lf 878301992559493136) (lf 1122313) (lf 1122313)) (node (lf 837764100167843978) (lf 7822284261949826400280) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729796874249) (lf 14161313828) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 114360215797796) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301739535) (lf 900827138461597726) (lf 5301739535) (lf 5301739535)) (node (lf 3288702993) (lf 954876376337989660) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898083468) (lf 129757338239036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662515) (lf 792723698397610020) (lf 16443662515) (lf 16443662515))) (node (node (lf 83417800140907063963435012) (lf 5829855753602429288464) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437260579116744491030) (lf 8265006130714777223212) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 134704738771093) (lf 81373255860236) (lf 134704738771093) (lf 134704738771093)) (node (lf 3408145) (lf 1071961176730484784) (lf 3408145) (lf 3408145))) (node (node (lf 1288063580369010702) (lf 7822284257551779889168) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4228341815) (lf 8265042170506912530496) (lf 4228341815) (lf 4228341815)) (node (lf 1728715) (lf 104463134605326) (lf 1728715) (lf 1728715)) (lf 3359055)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 10773132750418740527108) (lf 927825091356753944) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1581121) (lf 116007604027400) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 1071984264193310734) (lf 1843423) (lf 1843423))) (node (node (lf 10268844169) (lf 837753097467224088) (lf 10268844169) (lf 10268844169)) (node (lf 59927477755949) (lf 954849988058529820) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262138234951729288) (lf 16376291444) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 860261) (lf 134151828045866) (lf 860261) (lf 860261))) (node (node (lf 26939175854089) (lf 837768491234181172) (lf 26939175854089) (lf 26939175854089)) (node (lf 102816619585683) (lf 7379517371482252951582) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465229) (lf 130857454690408) (lf 5436465229) (lf 5436465229)) (node (lf 958569) (lf 1071984265669705764) (lf 958569) (lf 958569))) (node (node (lf 3691241495) (lf 954842291477118992) (lf 3691241495) (lf 3691241495)) (node (lf 1405158271735988248) (lf 7379562419573154644020) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 1728663) (lf 738667308729532428) (lf 1728663) (lf 1728663)) (node (lf 3473695) (lf 936853181466918972) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (node (lf 15503646887) (lf 7527046284777389129752) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115941660810297348) (lf 122604942229516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 7674584206371291693076) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 102265520603164) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 927840484519739420) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 1062965521677123622) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 13959299132) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559503) (lf 900822190994817082) (lf 114910844559503) (lf 114910844559503)) (node (lf 29140480991253) (lf 7527172388865490616350) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436416017) (lf 104462731952136) (lf 5436416017) (lf 5436416017)) (node (lf 1941725) (lf 8707664936990316838954) (lf 1941725) (lf 1941725))) (node (node (lf 119307280490633) (lf 7379472327789397770256) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126004372998078634) (lf 7822257256844736544822) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 729161) (lf 7231916387398939181068) (lf 729161) (lf 729161)) (node (lf 3424567) (lf 1071971073274806334) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (node (lf 1044931881714614408) (lf 7600878297068635340824) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13893181639) (lf 950363984509779982) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 130851816308756) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835717) (lf 810734798842003486) (lf 112711552835717) (lf 112711552835717)) (node (lf 1360121175547920422) (lf 900825483422728220) (lf 1360121175547920422) (lf 1360121175547920422)) (node (lf 114912724033677) (lf 130856045117488) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315726417) (lf 15973810280) (lf 7315726417) (lf 7315726417))) (node (node (lf 12013723795) (lf 1008913531800387648) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 7527091331768779194412) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008921229187940496) (lf 1044909887320457224) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3514795) (lf 1071986465095647274) (lf 3514795) (lf 3514795))) (node (node (lf 12550627467) (lf 7600878292670588829712) (lf 12550627467) (lf 12550627467)) (node (lf 11658630518499585720364) (lf 8265006138411358617658) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 614427) (lf 7674728317161321299980) (lf 614427) (lf 614427)) (lf 3260741))) (node (node (node (lf 9739988966106397196292) (lf 878307490117713936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053944578863022218) (lf 7822320290746845429784) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527527676485877768) (lf 14966669354) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 134151425392676) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365067) (lf 954870333990141982) (lf 87420906365067) (lf 87420906365067)) (node (lf 106114751766673) (lf 6715389548831227346974) (lf 106114751766673) (lf 106114751766673)) (node (lf 1504246261309063182) (lf 134154579509308) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 2007157) (lf 8707655926492527198244) (lf 2007157) (lf 2007157))) (node (node (lf 117108257235091) (lf 6862873421732043227152) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617327796375) (lf 8265060173910305767468) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834406036) (lf 7674512144379207122956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3522833) (lf 1071971072335282224) (lf 3522833) (lf 3522833))) (node (node (lf 105014032031887) (lf 7822320286348798918672) (lf 105014032031887) (lf 105014032031887)) (node (lf 516155) (lf 7822347334334842257472) (lf 516155) (lf 516155)) (node (lf 1663131) (lf 738668408241160206) (lf 1663131) (lf 1663131)) (lf 3539279)))) (node (node (node (node (lf 1597579) (lf 3309923) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 6641539518842936737816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702576) (lf 130856044789768) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401323098192) (lf 96766955749396) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 7379382255801213173892) (lf 864780748853870616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 837764092583575580) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 122606552842276) (lf 5302231115) (lf 5302231115)) (node (lf 128108541542600) (lf 114361021104176) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 44531361882121) (lf 927848737702264884) (lf 44531361882121) (lf 44531361882121)) (node (lf 8929061901273753084066) (lf 8264961087021922041886) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535523123217) (lf 76974940848136) (lf 44535523123217) (lf 44535523123217)) (node (lf 1007723) (lf 130853024268326) (lf 1007723) (lf 1007723))) (node (node (lf 12282175639) (lf 6715326490739862650896) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 8265006135112823734324) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023623) (lf 1071946880663191564) (lf 2023623) (lf 2023623)) (node (lf 3227941) (lf 1098982770468175932) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (node (lf 11879637157) (lf 6715425574329711493144) (lf 11879637157) (lf 11879637157)) (node (lf 117111478853765) (lf 1062972117002059788) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 6567833605142233874452) (lf 1925351) (lf 1925351))) (node (node (lf 42334217707533) (lf 109962102112284) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062946280693907596) (lf 864791188308672540) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827939109294114947140) (lf 1004417077522071594) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726093) (lf 16375513148) (lf 15906726093) (lf 15906726093))) (node (node (lf 114910844559497) (lf 954865381221548067) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094074901) (lf 7822338308443889827870) (lf 4094074901) (lf 4094074901)) (node (lf 114912858316945) (lf 15973023752) (lf 114912858316945) (lf 114912858316945)) (node (lf 25636585534) (lf 1062942977796046890) (lf 25636585534) (lf 25636585534))) (node (node (lf 972861642219094152) (lf 6715425569931664982032) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227823600260169882) (lf 7600923349557583544374) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368585) (lf 1071953477733056524) (lf 14564368585) (lf 14564368585)) (node (lf 3244349) (lf 1071986467645784144) (lf 3244349) (lf 3244349)))) (node (node (node (lf 11208302727) (lf 107214463729699) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 7379535382582227583000) (lf 1400875) (lf 1400875)) (node (lf 13893165191) (lf 950356288330924052) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 1071984264595963924) (lf 7852564549) (lf 7852564549))) (node (node (lf 918828891648401546) (lf 878301993499017246) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4362477613) (lf 1008911876090232860) (lf 4362477613) (lf 4362477613)) (node (lf 130306960629957) (lf 130856045133874) (lf 130306960629957) (lf 130306960629957)) (node (lf 202317388120144) (lf 6494019616045590200356) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 15944596496403) (lf 927853686511222860) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098977826827436180) (lf 7084387488397454164012) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1990867) (lf 8707908112678497615880) (lf 1990867) (lf 1990867)) (node (lf 3293449) (lf 1071954579660619824) (lf 3293449) (lf 3293449))) (node (node (lf 10478164980977407000588) (lf 7379535378184181071888) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592315) (lf 7822338323837052616762) (lf 4362592315) (lf 4362592315)) (node (lf 1810643) (lf 1071971069919363084) (lf 1810643) (lf 1810643)) (lf 3408201))) (node (node (node (lf 9740205143287027277830) (lf 954870333050617872) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055131661) (lf 8265060162915189489688) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514274869385) (lf 1728572) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 114360350015526) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124972175) (lf 878304193461829676) (lf 113810124972175) (lf 113810124972175)) (node (lf 32439284441139) (lf 7600833264370896437278) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405666967751) (lf 130856045232190) (lf 131405666967751) (lf 131405666967751)) (node (lf 13724904574675183108148) (lf 1071954578855313444) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136316053) (lf 7600743184681767469072) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220161174) (lf 7084369478396991160372) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 729111) (lf 96766418878476) (lf 729111) (lf 729111)) (node (lf 3408153) (lf 9003056039848619868208) (lf 3408153) (lf 3408153))) (node (node (lf 999903581552459918) (lf 8265060158517142978576) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309023) (lf 7822338331533634011208) (lf 4228309023) (lf 4228309023)) (node (lf 6510321749) (lf 765690006005432334) (lf 6510321749) (lf 6510321749)) (lf 3473749))))) (node (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 774702701744455704) (lf 352291) (lf 352291)) (node (lf 105015911309471) (lf 8265096220299510841420) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241755165) (lf 1071954577378918414) (lf 6241755165) (lf 6241755165))) (node (node (lf 10268778631) (lf 734173610880778264) (lf 10268778631) (lf 10268778631)) (node (lf 33538124898317) (lf 810734797835190300) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107668906181) (lf 14966980688) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 11408998442) (lf 16040911047) (lf 16040911047))) (node (node (lf 927828394321764490) (lf 1008913530458210348) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 92487031319405306755432466) (lf 7379508364282998194206) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191291231262545068174) (lf 1044951125986181200) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443547829) (lf 1044925280483246116) (lf 16443547829) (lf 16443547829))) (node (node (lf 954862087049461892) (lf 810727101253779472) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 450613) (lf 8264961099116549947444) (lf 450613) (lf 450613)) (node (lf 1777875) (lf 127552744914956) (lf 1777875) (lf 1777875)) (node (lf 3391773) (lf 936846584397135922) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3342701) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 7822131139562495524888) (lf 15369412773) (lf 15369412773)) (node (lf 614467) (lf 1004392886252634124) (lf 614467) (lf 614467)) (node (lf 15101272273) (lf 129752305074196) (lf 15101272273) (lf 15101272273))) (node (node (lf 11476770955) (lf 107212987154460) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 954857684640038940) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772278987) (lf 1062965521542905892) (lf 15772278987) (lf 15772278987)) (node (lf 15906726091) (lf 11945869362) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389090457605750792) (lf 864791194952532022) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4094074931) (lf 7822257243650597011486) (lf 4094074931) (lf 4094074931)) (node (lf 5436448841) (lf 78074452492296) (lf 5436448841) (lf 5436448841)) (node (lf 2056379) (lf 7010555475006696325162) (lf 2056379) (lf 2056379))) (node (node (lf 12282159239) (lf 7600770206279531741200) (lf 12282159239) (lf 12282159239)) (node (lf 105015911276715) (lf 8265060178308352278580) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 7231889365801174908940) (lf 6510288981) (lf 6510288981)) (node (lf 3211559) (lf 1044949469739221052) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 15637733513) (lf 7600869289869380583448) (lf 15637733513) (lf 15637733513)) (node (lf 7822338331541218279556) (lf 950340894765252622) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 7674647256766074994708) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017453136398098436) (lf 116559171977244) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3288686607) (lf 1008906378532012060) (lf 3288686607) (lf 3288686607)) (node (lf 114912724082885) (lf 950367285326413872) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 129755526299716) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 936845489248256136) (lf 900825489529700416) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 33538661720085) (lf 6862999537914772619308) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912724066449) (lf 765686707470549000) (lf 114912724066449) (lf 114912724066449)) (node (lf 3162371) (lf 8560145027595900534826) (lf 3162371) (lf 3162371))) (node (node (lf 3959660571) (lf 7600869285471334072336) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504349) (lf 8265060179407863906358) (lf 33539064504349) (lf 33539064504349)) (node (lf 1008925627771322520) (lf 1044912086343712780) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3408193))) (node (node (node (lf 11208417415) (lf 810737552788455440) (lf 11208417415) (lf 11208417415)) (node (lf 102815948431499) (lf 7379562404179991855128) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729796874309) (lf 1062965520469164052) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 11006345252) (lf 15638241477) (lf 15638241477))) (node (node (lf 1140973575) (lf 864780749256523806) (lf 1140973575) (lf 1140973575)) (node (lf 401425) (lf 927853678659469340) (lf 401425) (lf 401425)) (node (lf 8707800064226900869260) (lf 122609505796156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1990771) (lf 8560054952304818077732) (lf 1990771) (lf 1990771))) (node (node (lf 46732801155093) (lf 1008922875703066708) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691405351) (lf 7527136367765052981292) (lf 3691405351) (lf 3691405351)) (node (lf 102762089264516544363790356) (lf 6272532573176966791180) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3293453) (lf 1062946276330930224) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 7379562399781945344016) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 7527172407557188288576) (lf 4362592287) (lf 4362592287)) (node (lf 1827019) (lf 93468018163726) (lf 1827019) (lf 1827019)) (lf 3391821)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 864774695634042904) (lf 1400995) (lf 1400995)) (node (lf 105565935583390) (lf 14161084424) (lf 105565935583390) (lf 105565935583390)) (node (lf 14832804045) (lf 1071961174448783374) (lf 14832804045) (lf 14832804045))) (node (node (lf 9731907717) (lf 819744752580083736) (lf 9731907717) (lf 9731907717)) (node (lf 26941055082509) (lf 900806791724777500) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769540) (lf 1949779) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 127554758180906) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9346855575561) (lf 878301994975412276) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816485367955) (lf 8264952079822667284510) (lf 102816485367955) (lf 102816485367955)) (node (lf 1712209) (lf 1098994321514725456) (lf 1712209) (lf 1712209)) (node (lf 16577880247) (lf 8560226089090658467876) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691192343) (lf 900799095143366672) (lf 3691192343) (lf 3691192343)) (node (lf 532533) (lf 7600896326860307644468) (lf 532533) (lf 532533)) (node (lf 1777815) (lf 6272631652368769122316) (lf 1777815) (lf 1777815)) (node (lf 3359007) (lf 1071961176864702514) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3441009) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 6862963498122637312024) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1004399483322499084) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 6493992585651732906004) (lf 942183) (lf 942183))) (node (node (lf 13624270987) (lf 98966985670684) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 864790088797028380) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 950356289538883622) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 134152364916786) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697059469) (lf 1008913531129298998) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538661834789) (lf 7600923336363444011038) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448785) (lf 96766150443016) (lf 5436448785) (lf 5436448785)) (node (lf 2056429) (lf 8707655929791062081578) (lf 2056429) (lf 2056429))) (node (node (lf 1677893641) (lf 6715389541134645952528) (lf 1677893641) (lf 1677893641)) (node (lf 102816351084699) (lf 7379535399074901999670) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288969) (lf 1071950179198124044) (lf 6510288969) (lf 6510288969)) (node (lf 3457327) (lf 130857453813820) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637815433) (lf 7084369463003828371480) (lf 15637815433) (lf 15637815433)) (node (lf 1630279) (lf 950356287928270862) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 936830091722719252) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743109) (lf 774706001822973982) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228210727) (lf 927843783054671900) (lf 4228210727) (lf 4228210727)) (node (lf 112713566560397) (lf 1044957720908464176) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040935630) (lf 15973613648) (lf 16040935630) (lf 16040935630))) (node (node (lf 10134659219) (lf 927847087293972544) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 6863008545114027376684) (lf 99517816152213) (lf 99517816152213)) (node (lf 941365585509941392) (lf 1071953477464621064) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293443) (lf 8707800044979138199594) (lf 3293443) (lf 3293443))) (node (node (lf 10671579275) (lf 7084369458605781860368) (lf 10671579275) (lf 10671579275)) (node (lf 35738221912093) (lf 7527136375461634375738) (lf 35738221912093) (lf 35738221912093)) (node (lf 680011) (lf 7231979437793722482700) (lf 680011) (lf 680011)) (lf 3178821))) (node (node (node (lf 13745036271623) (lf 837759150552727568) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053944578930204834) (lf 8265006119719660945432) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135754527527676485877828) (lf 14966620196) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 127554355527716) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080497675) (lf 927848736225869854) (lf 2080497675) (lf 2080497675)) (node (lf 4362477585) (lf 1008919572671741980) (lf 4362477585) (lf 4362477585)) (node (lf 1695823) (lf 15972589628) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 7010555471708161441828) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840614172431630340) (lf 6346364587667236257808) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642841255) (lf 7527172396562072010796) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 6272559594774731063308) (lf 134704470204565) (lf 134704470204565)) (node (lf 3440913) (lf 8707746005082144538672) (lf 3440913) (lf 3440913))) (node (node (lf 1288063580368977934) (lf 8265006115321614434320) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 34638576148511) (lf 7600977398250670227520) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056403) (lf 114358739402766) (lf 2056403) (lf 2056403)) (lf 3440975)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 10773348927599370608674) (lf 954846689523630104) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362592317) (lf 950367282642059272) (lf 4362592317) (lf 4362592317)) (node (lf 1827023) (lf 1071986463216599054) (lf 1827023) (lf 1827023))) (node (node (lf 110511187435657) (lf 837759151089598488) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416781) (lf 1008893184392282140) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769480) (lf 950356289404665892) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 860233) (lf 11811651632) (lf 860233) (lf 860233))) (node (node (lf 44531361898505) (lf 864790095440904244) (lf 44531361898505) (lf 44531361898505)) (node (lf 133603213631667) (lf 7527091324072197799966) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523155985) (lf 130857723125868) (lf 44535523155985) (lf 44535523155985)) (node (lf 206715971502168) (lf 1071986464692994084) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 10268893331) (lf 1008885487810871312) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 7527136372163099492404) (lf 1531963) (lf 1531963)) (node (lf 1827015) (lf 7674584201973245181964) (lf 1827015) (lf 1827015)) (node (lf 3490079) (lf 1044939574134423612) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (node (lf 15503515783) (lf 7600833261072361553944) (lf 15503515783) (lf 15503515783)) (node (lf 117111747322053) (lf 950367282910494732) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 9002749779680795328532) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 107214866432028) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 954862082686615580) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 130856045035558) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 15570108476) (lf 1941613) (lf 1941613))) (node (node (lf 97316510998665) (lf 900827140340645946) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412517) (lf 7600959365160463040542) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223377) (lf 107761266884616) (lf 6510223377) (lf 6510223377)) (node (lf 137455329968348) (lf 882798990016872490) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 84122707067016) (lf 7600833256674315042832) (lf 84122707067016) (lf 84122707067016)) (node (lf 1126004372998078618) (lf 8264979114614571089974) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973286937) (lf 7674638245168773726220) (lf 5973286937) (lf 5973286937)) (node (lf 3178809) (lf 1071984267414536254) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4765048839) (lf 3473791) (lf 4765048839) (lf 4765048839)) (node (lf 127554490237064) (lf 7822239225953552613400) (lf 127554490237064) (lf 127554490237064)) (node (lf 15503794375) (lf 14161182740) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 1098959680723976212) (lf 7047258149) (lf 7047258149))) (node (node (lf 774698310208405636) (lf 878300893987373086) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1360121175547920398) (lf 918839882200645660) (lf 1360121175547920398) (lf 1360121175547920398)) (node (lf 130306960662733) (lf 1098994319367241776) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315726385) (lf 15973843052) (lf 7315726385) (lf 7315726385))) (node (node (lf 12013756563) (lf 918844288233209928) (lf 12013756563) (lf 12013756563)) (node (lf 99517749035156) (lf 7600878308063751618604) (lf 99517749035156) (lf 99517749035156)) (node (lf 696403) (lf 1062924286098374664) (lf 696403) (lf 696403)) (node (lf 3178761) (lf 9003074050948594499626) (lf 3178761) (lf 3178761))) (node (node (lf 837756402512576650) (lf 7822239221555506102288) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11658617006051033448476) (lf 7600959380553625829434) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1007643) (lf 8707745985290935238668) (lf 1007643) (lf 1007643)) (lf 3293509))) (node (node (node (lf 79791760533807327459983364) (lf 918841536031588368) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 8265042148516679974936) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 14161412144) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9003074085041038983332) (lf 93469628776486) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 113809185431691) (lf 1008895937332641822) (lf 113809185431691) (lf 113809185431691)) (node (lf 12953460881) (lf 6862963501421172195358) (lf 12953460881) (lf 12953460881)) (node (lf 1504246261309030414) (lf 950373883335802942) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 7852679253) (lf 9002803831672416895012) (lf 7852679253) (lf 7852679253))) (node (node (lf 117110136283283) (lf 7084234350616960499728) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968418983) (lf 8265069181109560524844) (lf 135801968418983) (lf 135801968418983)) (node (lf 9002984002601856041108) (lf 90169349013516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178773) (lf 9002947953457562779696) (lf 3178773) (lf 3178773))) (node (node (lf 105014031999119) (lf 8265042144118633463824) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228341791) (lf 8265069192104676802624) (lf 4228341791) (lf 4228341791)) (node (lf 2056347) (lf 1071946880797409294) (lf 2056347) (lf 2056347)) (lf 3375445)))) (node (node (node (node (lf 1335443) (lf 3342691) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 6715326495137909162008) (lf 12148121765) (lf 12148121765)) (node (lf 12953575601) (lf 950340894631034892) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401323098192) (lf 97866467393556) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1006739467) (lf 878307490654584856) (lf 1006739467) (lf 1006739467)) (node (lf 59927477723149) (lf 864785690750451740) (lf 59927477723149) (lf 59927477723149)) (node (lf 99740291179273090748661770) (lf 950363985986175012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 127555160834096) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398541) (lf 1008905279020367907) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929043885775664726162) (lf 7084387480700872769566) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223439) (lf 630578718649188360) (lf 6510223439) (lf 6510223439)) (node (lf 1007675) (lf 1071961176059396134) (lf 1007675) (lf 1007675))) (node (node (lf 10671546515) (lf 6862900443329807499280) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115755) (lf 7527172400960118521908) (lf 34638576115755) (lf 34638576115755)) (node (lf 1630359) (lf 1071947980174835724) (lf 1630359) (lf 1630359)) (node (lf 3260709) (lf 936856480001851452) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 11208532105) (lf 6862999526919656341528) (lf 11208532105) (lf 11208532105)) (node (lf 125908377247941) (lf 130851279626252) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 792714902304587796) (lf 1990887) (lf 1990887))) (node (node (lf 42334217805837) (lf 109964249595932) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 900819985864507420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344237589254090412032012) (lf 950357389721616432) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726061) (lf 114361960628286) (lf 15906726061) (lf 15906726061))) (node (node (lf 792713258540826760) (lf 954865386523361338) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 7852236853) (lf 8265060166213724373022) (lf 7852236853) (lf 7852236853)) (node (lf 123709085573321) (lf 134149546344456) (lf 123709085573321) (lf 123709085573321)) (node (lf 3129406) (lf 130853292703786) (lf 3129406) (lf 3129406))) (node (node (lf 118757524684936) (lf 6862999522521609830416) (lf 118757524684936) (lf 118757524684936)) (node (lf 35738222026805) (lf 7822284278442500816950) (lf 35738222026805) (lf 35738222026805)) (node (lf 14564368537) (lf 9002803818478277361676) (lf 14564368537) (lf 14564368537)) (node (lf 3277117) (lf 1099009164921700432) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355786375) (lf 89619861569552) (lf 13355786375) (lf 13355786375)) (node (lf 3959791659) (lf 7527109335172172431384) (lf 3959791659) (lf 3959791659)) (node (lf 15503777927) (lf 116008409333780) (lf 15503777927) (lf 15503777927)) (node (lf 7852564517) (lf 1071986463619252244) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828891447050372) (lf 837756396002107422) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288702993) (lf 918844280247222300) (lf 3288702993) (lf 3288702993)) (node (lf 130305886822541) (lf 104459175182396) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317388120112) (lf 6567806592340562624548) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 46730922074131) (lf 954875284275494988) (lf 46730922074131) (lf 46730922074131)) (node (lf 1098977826827436180) (lf 7379535393577343860780) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728659) (lf 1071984263790657544) (lf 1728659) (lf 1728659)) (node (lf 3326217) (lf 855780690384879664) (lf 3326217) (lf 3326217))) (node (node (lf 10478164998020038606868) (lf 7527109330774125920272) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35738356244511) (lf 8265060181606887161914) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 8707908114877520871436) (lf 1810635) (lf 1810635)) (lf 3424585))) (node (node (node (lf 9740205143287027277828) (lf 1008895936393117712) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 59926672416811) (lf 7822347312344609701912) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614601) (lf 1826876) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 129753513033766) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124955787) (lf 864785697394393132) (lf 113810124955787) (lf 113810124955787)) (node (lf 63225878470707) (lf 8264916051025648255006) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405666967695) (lf 950373883738456132) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662549) (lf 9002812838871671652388) (lf 16443662549) (lf 16443662549))) (node (node (lf 117110136283269) (lf 7822104113566684741648) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107986125593821334) (lf 7379517383576880857140) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 680007) (lf 9395732492) (lf 680007) (lf 680007)) (node (lf 3424537) (lf 1071986465498300464) (lf 3424537) (lf 3424537))) (node (node (lf 999903581552427150) (lf 7822347307946563190800) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 516127) (lf 8265060189303468556360) (lf 516127) (lf 516127)) (node (lf 6510321741) (lf 7010528438015769264142) (lf 6510321741) (lf 6510321741)) (lf 3539285))))) (node (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 810731499300290584) (lf 417827) (lf 417827)) (node (lf 864796144299327646) (lf 8265096221399022469198) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101305045) (lf 882783596854083598) (lf 15101305045) (lf 15101305045))) (node (node (lf 110511187370119) (lf 878288798956634136) (lf 110511187370119) (lf 110511187370119)) (node (lf 59927477723179) (lf 819741997224149020) (lf 59927477723179) (lf 59927477723179)) (node (lf 119310502109321) (lf 15570985064) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911015) (lf 104465013653546) (lf 16040911015) (lf 16040911015))) (node (node (lf 927828394321764486) (lf 819754091852234787) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 102816619602099) (lf 7527082316872943042590) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125297806) (lf 1062965524495695952) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443416757) (lf 1062939679261163556) (lf 16443416757) (lf 16443416757))) (node (node (lf 954862087250813060) (lf 819734300642738192) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362526745) (lf 7084387492795500675124) (lf 4362526745) (lf 4362526745)) (node (lf 1827033) (lf 129751768203276) (lf 1827033) (lf 1827033)) (node (lf 3440925) (lf 1062947375842558002) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 8264852997332330070040) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 950350790235832332) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 15973122068) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624254603) (lf 94568939094044) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577771) (lf 1008900880973791260) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893197963) (lf 1062972118612672548) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 104465550524466) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389090457605734408) (lf 878307492667850806) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3557187621) (lf 8264979101420431556638) (lf 3557187621) (lf 3557187621)) (node (lf 44535388905489) (lf 1071934785766670344) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846315707) (lf 7231916403891613597738) (lf 16846315707) (lf 16846315707))) (node (node (lf 6715326495144419672198) (lf 7822131135164449013776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015911276699) (lf 8265069185507607035956) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973385289) (lf 7674611223571009454092) (lf 5973385289) (lf 5973385289)) (node (lf 3227943) (lf 1062963868517138492) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 11879620745) (lf 7822230218754297856024) (lf 11879620745) (lf 11879620745)) (node (lf 8412634141899923931268) (lf 14161133582) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 9002812830075578630164) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743115) (lf 116561319460892) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228259879) (lf 864793387331960860) (lf 4228259879) (lf 4228259879)) (node (lf 130306155323595) (lf 950373882396278832) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407344877774) (lf 15973515332) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 936845489248239752) (lf 900827140743299136) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64325524299813) (lf 7084360466799689891884) (lf 64325524299813) (lf 64325524299813)) (node (lf 123709085556881) (lf 7010528434717234380808) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195139) (lf 8707718980185845383210) (lf 3195139) (lf 3195139))) (node (node (lf 2080595979) (lf 7822230214356251344912) (lf 2080595979) (lf 2080595979)) (node (lf 33539064438813) (lf 7822347328837284118582) (lf 33539064438813) (lf 33539064438813)) (node (lf 761931) (lf 1062926485121630220) (lf 761931) (lf 761931)) (lf 3506497))) (node (node (node (lf 13356032135) (lf 878300893047848976) (lf 13356032135) (lf 13356032135)) (node (lf 129205167038635) (lf 7527136356769936703512) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535120437257) (lf 130856044888084) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 104464611000356) (lf 15638241445) (lf 15638241445))) (node (node (lf 2080514063) (lf 878307491057238046) (lf 2080514063) (lf 2080514063)) (node (lf 35737416605713) (lf 954875276826345500) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898132620) (lf 127557509644348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852679219) (lf 8707628904894762926116) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190509573) (lf 1008922877850550356) (lf 46731190509573) (lf 46731190509573)) (node (lf 3691405335) (lf 7600923344060025405484) (lf 3691405335) (lf 3691405335)) (node (lf 102762974726248130400632852) (lf 639588116927201292) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3326221) (lf 130853695356976) (lf 3326221) (lf 3326221))) (node (node (lf 1288046537603203086) (lf 7527136352371890192400) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 532543) (lf 7600959383852160712768) (lf 532543) (lf 532543)) (node (lf 2056415) (lf 96766553096206) (lf 2056415) (lf 2056415)) (lf 3457357)))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 900803493189877784) (lf 1466531) (lf 1466531)) (node (lf 105565935550622) (lf 950350789967396872) (lf 105565935550622) (lf 105565935550622)) (node (lf 1810645) (lf 8560226076996030562318) (lf 1810645) (lf 1810645))) (node (node (lf 10268778629) (lf 819738699561877528) (lf 10268778629) (lf 10268778629)) (node (lf 59926672416805) (lf 918821190502694940) (lf 59926672416805) (lf 59926672416805)) (node (lf 7969930299079227113608) (lf 1949907) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 129753781469226) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854093) (lf 837768490630152227) (lf 26939175854093) (lf 26939175854093)) (node (lf 133603213615283) (lf 6863008537417445982238) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523156041) (lf 1062977069569114216) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577781943) (lf 8707800041680603316260) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080563219) (lf 918813493921284112) (lf 2080563219) (lf 2080563219)) (node (lf 434201) (lf 7822257255745224917044) (lf 434201) (lf 434201)) (node (lf 1728711) (lf 6493992581253686394892) (lf 1728711) (lf 1728711)) (node (lf 3408159) (lf 1071984266609229874) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 7084324427007554584600) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734412161093) (lf 950357387305697292) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 6567779561946705330196) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476885643) (lf 107214463729692) (lf 11476885643) (lf 11476885643)) (node (lf 97318390243469) (lf 900818886352863260) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 116009617293350) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846250155) (lf 12751192124) (lf 16846250155) (lf 16846250155))) (node (node (lf 97316511015049) (lf 864793393975787578) (lf 97316511015049) (lf 97316511015049)) (node (lf 33538661834773) (lf 7822284265248361283614) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510223433) (lf 97865662087176) (lf 6510223433) (lf 6510223433)) (node (lf 2007277) (lf 9002803834970951778346) (lf 2007277) (lf 2007277))) (node (node (lf 10330573011789929414664) (lf 6862963493724590800912) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001260109995) (lf 7527109351664846848054) (lf 138001260109995) (lf 138001260109995)) (node (lf 794713) (lf 9002776796880513089548) (lf 794713) (lf 794713)) (node (lf 3162419) (lf 130857722282044) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 96768164659336) (lf 7379517368183718068248) (lf 96768164659336) (lf 96768164659336)) (node (lf 5302198343) (lf 950357387439915022) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 1044916484390223892) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787525) (lf 810734797835231262) (lf 112709673787525) (lf 112709673787525)) (node (lf 2886000655) (lf 954865381221548060) (lf 2886000655) (lf 2886000655)) (node (lf 130305886871693) (lf 1062965522348212272) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040902862) (lf 134154378182736) (lf 16040902862) (lf 16040902862))) (node (node (lf 10403094675) (lf 927848738507571264) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573477) (lf 7084369473998944649260) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008921229322190992) (lf 882780298319200264) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326211) (lf 8707908131370195288106) (lf 3326211) (lf 3326211))) (node (node (lf 12550660251) (lf 7379517363785671557136) (lf 12550660251) (lf 12550660251)) (node (lf 33538661785629) (lf 7600923351756606799930) (lf 33538661785629) (lf 33538661785629)) (node (lf 1007699) (lf 8560145011103226118156) (lf 1007699) (lf 1007699)) (lf 3195205))) (node (node (node (lf 13745036271621) (lf 878304191582781456) (lf 13745036271621) (lf 13745036271621)) (node (lf 1053936882281627786) (lf 7527172385566955733016) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135164195684672269221896) (lf 14161330214) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 129753378816036) (lf 16443547845) (lf 16443547845))) (node (node (lf 2080497671) (lf 954849988058570782) (lf 2080497671) (lf 2080497671)) (node (lf 12953460909) (lf 1008922871206674460) (lf 12953460909) (lf 12953460909)) (node (lf 1504246261309063238) (lf 15973638204) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 16846315699) (lf 7674638258362913259556) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840616371656237060) (lf 6641512492847125954576) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015642841239) (lf 7600959372857044434988) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406084) (lf 6493920523659648335884) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3457297) (lf 8560226095687728234544) (lf 3457297) (lf 3457297))) (node (node (lf 10551816850382935736334) (lf 7527172381168909221904) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228341815) (lf 7822338327135587500096) (lf 4228341815) (lf 4228341815)) (node (lf 1728667) (lf 129751902421006) (lf 1728667) (lf 1728667)) (lf 3457359)))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 10773348923200854310916) (lf 1008889885857382424) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592305) (lf 950373879711924232) (lf 4362592305) (lf 4362592305)) (node (lf 1826975) (lf 90169885884436) (lf 1826975) (lf 1826975))) (node (node (lf 13490069641) (lf 837753098071392280) (lf 13490069641) (lf 13490069641)) (node (lf 33538124849165) (lf 810742494416699420) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443753096) (lf 1004399484933111844) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257865) (lf 104465416306736) (lf 15638257865) (lf 15638257865))) (node (node (lf 44533509398543) (lf 878307492533633076) (lf 44533509398543) (lf 44533509398543)) (node (lf 133602945163411) (lf 7600878300367170224158) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412361) (lf 130857723224172) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056315) (lf 765703200144965670) (lf 2056315) (lf 2056315))) (node (node (lf 10671562903) (lf 6346391609265000529936) (lf 10671562903) (lf 10671562903)) (node (lf 34638710399027) (lf 7600923348458071916596) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023647) (lf 8560027917512914272268) (lf 2023647) (lf 2023647)) (node (lf 3522847) (lf 1062953972912341052) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3277173) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298439) (lf 7822194189957278826520) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713432342661) (lf 1044951121422778380) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 6494019607249497178132) (lf 1876163) (lf 1876163))) (node (node (lf 24740957921293) (lf 105564055535644) (lf 24740957921293) (lf 24740957921293)) (node (lf 792728653582860428) (lf 1008905279020367900) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928820162573) (lf 1004399485335765034) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 15838576700) (lf 7315497005) (lf 7315497005))) (node (node (lf 114908697043081) (lf 918841538850160698) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412501) (lf 7822320294045380313118) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858317001) (lf 114358336749576) (lf 114912858317001) (lf 114912858317001)) (node (lf 3129466) (lf 936842186350624810) (lf 3129466) (lf 3129466))) (node (node (lf 972861642219094152) (lf 7822194185559232315408) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126004372998013082) (lf 7379562420672666271798) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 729113) (lf 8560081960708442816524) (lf 729113) (lf 729113)) (node (lf 3391803) (lf 8707908145663846449220) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 127555161342088) (lf 8264961083723387158552) (lf 127555161342088) (lf 127555161342088)) (node (lf 13490512007) (lf 950349691261059092) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 8560226080294565445652) (lf 7315693637) (lf 7315693637))) (node (node (lf 918813498284261508) (lf 819741997224189982) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1360121175547887630) (lf 927847081589604380) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 121510062301325) (lf 116010422599730) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315529777) (lf 134156257230956) (lf 7315529777) (lf 7315529777))) (node (node (lf 7748434236364146507923) (lf 927851487487967304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152566751396) (lf 7822239236948668891180) (lf 134152566751396) (lf 134152566751396)) (node (lf 1745107) (lf 8707745983091911983112) (lf 1745107) (lf 1745107)) (node (lf 3211529) (lf 801737494722134064) (lf 3211529) (lf 3211529))) (node (node (lf 33537050976269) (lf 8264961079325340647440) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658630518499183001628) (lf 7822320309438543102010) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 12765696388744587329562) (lf 8560226075896518934540) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3342661))) (node (node (node (lf 9740205138888510980100) (lf 927848735286345744) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 7600977376260437671960) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614661) (lf 14966718512) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 96768163708966) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365063) (lf 1008913529518686238) (lf 87420906365063) (lf 87420906365063)) (node (lf 105564995944592) (lf 7084324430306089467934) (lf 105564995944592) (lf 105564995944592)) (node (lf 1504245711217672206) (lf 1044951124778221630) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 7852564565) (lf 801730897652367396) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516071190661) (lf 7379382255796850196496) (lf 99516071190661) (lf 99516071190661)) (node (lf 855784546461073558) (lf 8265096202707324796972) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9003002017000365523092) (lf 91268860657676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277077) (lf 8707908134668730171440) (lf 3277077) (lf 3277077))) (node (node (lf 999886538786652302) (lf 7600977371862391160848) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309023) (lf 8265096213702441074752) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956932425629850) (lf 747675607495917582) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391829)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 6862900447727854010392) (lf 11611185285) (lf 11611185285)) (node (lf 12953567408) (lf 14161117196) (lf 12953567408) (lf 12953567408)) (node (lf 193520556802136) (lf 9932603412) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 2885787659) (lf 927848735823216664) (lf 2885787659) (lf 2885787659)) (node (lf 90671650296583557193433100) (lf 900814488306286620) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893214411) (lf 950373881590972452) (lf 13893214411) (lf 13893214411)) (node (lf 7315742763) (lf 129754184122416) (lf 7315742763) (lf 7315742763))) (node (node (lf 44533509398537) (lf 1008905283517022260) (lf 44533509398537) (lf 44533509398537)) (node (lf 8929061900174174208146) (lf 7379535385880762466334) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750412305) (lf 7010393326728413020168) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255266875) (lf 1071984265803923494) (lf 8255266875) (lf 8255266875))) (node (node (lf 12282159251) (lf 7084261372214724771856) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 7600959377255090946100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023575) (lf 6494019602851450667020) (lf 2023575) (lf 2023575)) (node (lf 3309861) (lf 1044942872669356092) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 15637733541) (lf 7084360455804573614104) (lf 15637733541) (lf 15637733541)) (node (lf 117111747289221) (lf 130856044822540) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 7674638249566820237332) (lf 1892547) (lf 1892547))) (node (node (lf 80999653353768227677749252) (lf 112161125400604) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 918834384642424860) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827885064449117683724) (lf 116010288382000) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676941) (lf 129755123646526) (lf 15906676941) (lf 15906676941))) (node (node (lf 936828446616682632) (lf 954865381221621818) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3557072917) (lf 7822347315643144585246) (lf 3557072917) (lf 3557072917)) (node (lf 114912858284177) (lf 738665109706276872) (lf 114912858284177) (lf 114912858284177)) (node (lf 25636585534) (lf 1098971775351881770) (lf 25636585534) (lf 25636585534))) (node (node (lf 118757524668552) (lf 7084360451406527102992) (lf 118757524668552) (lf 118757524668552)) (node (lf 35738222026797) (lf 8265006136212335362102) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272265) (lf 801717703512834060) (lf 15101272265) (lf 15101272265)) (node (lf 3309885) (lf 1071986469256396904) (lf 3309885) (lf 3309885)))) (node (node (node (lf 10134610055) (lf 107212047613968) (lf 10134610055) (lf 10134610055)) (node (lf 3959775243) (lf 7600896311467144855576) (lf 3959775243) (lf 3959775243)) (node (lf 8486430125394151096454) (lf 950367283447365652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 93469494558756) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891648401540) (lf 837759151492251678) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 401453) (lf 927851479636181020) (lf 401453) (lf 401453)) (node (lf 130306960629901) (lf 116011227922492) (lf 130306960629901) (lf 130306960629901)) (node (lf 202317387923504) (lf 765702100633337892) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 46731190509587) (lf 1008918479804039244) (lf 46731190509587) (lf 46731190509587)) (node (lf 134152566636692) (lf 7822257251347178405932) (lf 134152566636692) (lf 134152566636692)) (node (lf 1744981) (lf 1071986462813945864) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 882802288551755824) (lf 3195149) (lf 3195149))) (node (node (lf 10478164998020038606860) (lf 7600896307069098344464) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592315) (lf 7822347331036307374138) (lf 4362592315) (lf 4362592315)) (node (lf 2056413) (lf 1071984264059093004) (lf 2056413) (lf 2056413)) (lf 3457353))) (node (node (node (lf 84122371432583) (lf 1008913528579162128) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538124898341) (lf 8265069170114444247064) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311039013061) (lf 14161526846) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 15973269542) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955783) (lf 878307491996762156) (lf 113810124955783) (lf 113810124955783)) (node (lf 92484965266054652776169490) (lf 6715425577628246376478) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 113813078204559) (lf 1062965523690389572) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662517) (lf 855774093315112996) (lf 16443662517) (lf 16443662517))) (node (node (lf 810731505810817156) (lf 8264825971336519286800) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989974220062870) (lf 7527091336166825705524) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 679959) (lf 104463000387596) (lf 679959) (lf 679959)) (node (lf 3473689) (lf 9003074054247129382960) (lf 3473689) (lf 3473689))) (node (node (lf 8191210140077751713934) (lf 8265069165716397735952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691405495) (lf 8265069196502723313736) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321693) (lf 1071950179332341774) (lf 6510321693) (lf 6510321693)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p37087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43528b6c4fd020945ae24d87f10e7945a639c9167a16e106a8b2c08b0369458e38e8738a2c317040dc50f18bc21764878515f812a403a8aed00b1079456e045807f004145660de81b9007644d28abc84b0f6d1ffe42787ff0b05435e2ea90d6a2ab16f42b947c98f961f228a9c8550fdf20c43f75151838616bc2ff861f0f1b2024427878d1fa70fdc7e9514f8b5e45362ff861ea2971c741f790eea293439430f514785f60eca8a2c17b0ae5450e1fe873aa2830c1c1ac461b8b5a14bc30d513f81f63fda89ec55b0bed44ee7e58020a2731b346485137885e3b0a898c617226144d630b8403226a015c0fe51358c2e100c87990af03960082899c5ad0a621872898c4011fad44be8938808a25b17fc86951238e3a448a895c3e905c644a620d87c3224f213c426873ca24b05c4010508f8aae423a891c3df21d94486869818b102a07a43cbc7cb0f2d447e75d83411cc9447630485470c4d1ece42087b28efb21043be50b7a16e213287ad0f50f19446e020817f21cf005c06e47958f2a439c20d511981f6141288bc5570c1a15ca88ac5570ae5444e21a856ea22314ec24f84e2a21f1f1c85e81eaa21b106474b510b893213a2884c5570add441e4098810a20b054418c5103838a0f040ee510188ae168287fc2e1083543f607381eca1f7058c860c555218143e618383b0a1ef0c1c1da50f5909e2022879c617080643c60d181f8a1df187c876c80921d7213c4268738a1d3073407981f6a1cf204c3e347f7a18a1fda872c80921c7213c42650e1860e0dea86fc10d03b543761f18738a1b7073c30b8fd7076a06740d1831ca1b320247ea50d787f61ce286ac40503463f5a869c5b10c3d4346171841aa19f114c24a50cd90163f52865c47521931fdc3edc84b0fb51fe642087f8a18f15542d28567201a3f52862c84b10a1430e3fb884b0ef543062b387f910821e1c0ee50bf833606e285ec8130f291e164258784a17701ac09250b99022204c42250b7909e1f0a85ac78d109e1e0a859c1971fad42c60e984a90bed40ce3099032a15f07340fc4217806e085a856c60d086a15c2855c4a71fe142a60529034a14f1a2c34485a0a14b1ab436450a38c86191c0aa831ea143010406e478190261e0284fc0a501a9427609580d4a1371a9c05282ad04e141963409064a1331a1c36440df815e17da06dc0db000e037a821c6870d5a410c11c50978d4e09b2846c665211942461079090a12b1a8415e50938202017c2d047bd904e1ef2848c15106a240fa847c6070ae5423623c869aa11702ac13750898bee3f2c26680dc8fab201c3ea50878f461e62842c6350c861b12841c0dd2103133c26f85f6a0ff115424a507d82a241ee020817e8d3f1a7c35c50798cfa193283bc457004141d604f80c2a0e7108c2b08432a0e3083c31d864304720044190506f841e003c00b82390c7a0c82836c09d021e02fa835c5bb0b4141a6024856d0309404e0249012a0cf074c0e88020a0cb018411c5063809e0082830c15102fd1d7e424875ea0bf190c36447458e8a000a82ec1d107690c06101836506011d1e3a38002a0b71abc2fb444b884e137422550598b7615ca82bc4db099617da3d7c8470f5d41562f884e6a06f18bc40f8847102d20de213844a80cf019c2d04825904e20da3d3c209206d1d463a888248f47211c3d1474b8e961e9a40ec62f0ea22072351c6a30d4a17da829c6a10d9141463268021046e1934010870f209f06941bf504d802e099418f504b841219c4375822b00120c72824c6a704dd411e213804b0ce6111a822c427009619cc22447a9908e1ea23d8c6a70d891e963d288490f61410e007826e89d716341bf44e589d6177427250418b8612523b2c8070ec91f463b088390fa140fe375831ea07b20843cdc8390f3540ee32c8033043540e635880b104e140de33886eb063e002411548198e96206431750358d5a09ba819c6070b72189a818c769205f213c3c641078cca1a6a082c105001e041a816c6eb069e1c2a815c257049e199c34d5029816217da813c0ab0d4e09ca3efc8310fbd409630985bf0a92189a811c6130aae16e42d050218c2614e424f85049fe718547f94485814a0a9406a4479890a11e42d0501f8d5a1b2a80ec6af04dd406e35586c6a0330ee480bc7290e4e193280acfe703fe125e0e680208923125c2c48490a027109c2b6866f08951aae35586a90bed40462e181baa01f170c0de500d9016402e42587f6a013073405950078c0615940ed90058ff221043c350038bfe076c30e90018f0a212c4054fff893612f27fec209041609523f8c85709de1d4e3a987f09ff716fc29e84531fe23fd424a84a51ff319ec3644ff78c2a114c24f85370a093fd6309853d1fe7114c2844ff188a6184c29e85049fdf1c9439a46cf8d5a09ca366c6cf0c761b327f6c1c90e3a07ac7f5c7391fd31e544098856876707141e2839e837f1ac42fb41b5837e16340da43b1876617d41d84fe7833a072c0ff4fe58cc61a6a7f1c6bb0d7e19327f0cfe115a20efc5534fe187820f345b04fdf85da14b47eec0b902453f6e0e183e09fb31af4360864c9faf073c0fc43e187c23f4a7eac5a50bf6187a7e9c19303d13f4629a8fcf8b62188a7e6c5fd0a5616c430d4fcb8146029c2fb4fc98c8e18cc023822a9f8f054418e4fc58402085a7e1c04101ad) (ReplayFast.packedGroup 6 0x28bc5b58fcf1012438c817838b169e2a749159225a44a2bda915c1c307fa07a2914c44f2315486e0ce8020a26f07dc0e78408889b1d0c8198b69243628bc711838b169e113469b808d012e06045b1819f02a248a41be858b223a44da914c245244f1a54764444d8e86182c51781ab0e8640cc5b4921b07162d3c54e86030b5615548128b63089a2bdc86a8b5b22e22144429900b0e9e118c2b25225a1aa488e8b88b5aa4430c240ab521f8cde111a90ec49f0a0544de5b28445226d486e517816315390fb638e83ed22f9486630e900d0acd485e0ce8156a42b1a1c11c52138e0e4422908c577208e0d7a907c15902c244548fac707168d1d363a687e28ae716e42b951f3a3c2160e85e88570e791136517818b038601ac2db85550c06058c2268b6307fa47843c78797201615942318582889b1554517818b0b6e16fc1fe91e10f1e1e44805874f0aca11348f951358cca111a861d0c3035d413e118904ea1f7029406e50c78d2a11d284bc04b0ce608aa826c34d047e0df2821c30706ed40ee884911502fa111a80ac049088d401e24f85049fdb0fe439e44c7898e17da425c66508851d1e3a38756909300ec01f8570908f01742d04841833e008241fc5bd23e920e60d191349063180c87d48278c2e405240dc555200d205e2fd90c6902716bc8a5480787ea3fb210bc65f042d2016106909690070834821480180324132181c2012075081e1038302860b081c18242ff840e0bfa131c20504c510c621184308867108c21942158402085210dc2010435159e2aa85668ac715542b1421984020862109c20104251dc640987708fc3204c3f0474990721d223acc8390eb11d1e42487468f9f21243e747e790621f9a3b7c8310edd1d3e420874e8fcb210441f45d79096175a3ebc84b0fc91eae42587aa8f831f043eb475b900e1d6a3bbc8270eed18be423862e8e8b211c3a2462f902e18ba3f1c81b0c5d175e40285d68b07200c2c1474f9002160a24ec7e30939000e3a780028e931d2400151918e3a07248c8422f8cf2080e101822ea22716ec3069112a41b065c0fc44398c1e10e288ec613223942be30b90aea20b083c882506584164192845c20d211542a610690a8a04f0834813502d8ce240b281fc20f207d1e9e1a787a6a0970d3c825520b8d0e407a80ec20d20391b3e10686ce845708241154443884e110a224c42708911bc62ad86f082af15740ab4239841608e2135c20d04d5189e30986268aef155c2bb45718aae15c22bac5570ae912ae21584aa888b109c222520981463f0a223c427088d141630a850488bf10a422f4273841a09ca136c20d04d909c6106827084df083413745078c2a141a281c6150a05142630a85088a171854285431f841e0c7a190c20f06410c76107831c8633083c18c431b841e0c6a7e3c20f1f8d07f630b81fc83ef185c0fb4fd78c2e3f5a0fcc61703f107ee30b81fa9fff16fc7ff518d880a463284dc20d213540e610690389fcf185c7f35207832a06da0ffc61703fd481622a85a0a407079c900c5d309e147fe229853f0929472e28e91cb236947f624f84e6a3f743a401051f98a8a123a21cc5570e0610e28fbc61508a616828fac1b9037a05cc8ad50e98c2e43a28f9c42d091d47c620281a306f547be24c80b509cd47b62b08cd49fff184c8f647e9816a138a3edc8130fd111be2278fff08de1f6c3f250c9a19211b2079c0f301ee00828f6c6090a86189a8f5c1c31fa547a62ce8494a3cf127c8f2c6090a721382859c6132165478e0bd917aa3c3062c0f451df8a5e1b828eec1590371476e3059024a3b31c8c390864ca28f14ec27047dd8bc217d439a47cb90821f723c5c7cb0f15431638e83ef0e711ede8a39171218a1eda877d0ef0af645f28a3c71d07de451a8ebc0b91b0547560e58496a3a7113c8e751d18bfe47328e7c49b09dd442e36d84ef0d6a442a8e6c5af0e3a0fd487751198c2e114c29f9118a39703ec5b351458b7a45128e4c0cf004115962aa8564a38f02e40ef51c58f0a1f128e1c44f08e547063f58768a37f143481951858c0a46128dec20906ad46ee39784e4a373011c0c051b782d207728dac5290a5e14745b28b631fee2d9a3a6c003100e1d328d9c5ff038644828a2c707228940d61069034a2ab155c3079154a363074c25185f6a35f26b405c8b52a35b15540ac8566a357170c04a8147028a028406e80450082213e247859d036d1dce3e587728fd7213c3f550f78e4a43da8d4c03901a941261069048a34f1b8439e91a5a1c620a28d1c5d50b9207728d0c5550b5205a437c86030acd444e2ab9112a33f02e428a8122a15b155c856482f808a03522b7c831105d10e621c856ea0b3155c307870720b145162ab860f228946760cb861703ee06f40dc80f302e2456a8cdc6172165466642a87ad90621eb28cbc16303b946562ab9144a21f0b84073910f0835464e38e919187ea45f28c7c17d02ea00828c6c6170346073c0ff518b8d2a11ca8c4c59d0b360dea8c3c60f0e69461605c81daa30703a48c0c7370ba213ca408c49f0bed1f1e1ed881110261f1c868517f8dfa1932860c78303bd0de60b486030df243021bbc3770b3e0de28becfeb03d145ee0cd91798b7a06e28bbc5af0bfe45d630f917390122136427884d22e31c7439b516f8bbe17841da45738aae1c1c2b950d58c2e)) (q (ReplayFast.packedGroup 6 0x19ec331864ca1fb0fdc87e50e18d6202c413750c98b1a162c1ff90e096cf07245b2c3f103d52d8e0e790f6969f0c1c87b835906ae053c8dc4b478cda2bde021822a8d331a5c34c864c91ff19a447ec6a10c991f8e3f187d508611e06074878109e51f7e07481e68f0f1f043d0446f8cd6111a226c44d0e86170447e88ff08de40cc28687df02e605e48648b6524622d8c92d8b670f0e2bdc0cb81bd010a2a7601089b1839a03f40fb4787a1922d94226846f0fbe2a743a190330b8214349188b6324b62d9c2a089b10172036c34a85b30c0a05ec5a38159038636140ed83850f0e2d3c3f2819b0e2a06f41a0824b1ae9496e34a85b30936113c27787ed0fde4aa442a85cf0e6d48c622692a708dd4326226846f0fbe2a740bc81730e8640cc28686070aae170430988fd11fe3ffc88e853916c626c45b3844f0b661a548648af7032e06f4035808508e600843ec84a3039a438c92d85f6a19316cc22781c301d213d43f687f325521e5c2bf81e696d303840fb483d838607a23efc7df08de1d0c303844d0b8215c488a866f036a212404c84468fbf11343a1846f0c0e170488a90330ae23ffc5b1853916ce113c379842d0a1a16cc34a846d0fbe210c38a446f96d211343a185c1257a2d9430585a9153a4b0c2378b470df24684805883d0e2a1a541c292b888df05645b485a9089a1d0c2e086270a1a18042378af724622d8c21786952192432c227806b16ce06f42a0819b13622d3c1fd92b2a463070c22687430b82189c04c90250a7a06f44d88b67031202e40749230a5732d8c5a7809925450fb60c983ec88df11340cb8b690c021d0c2e092b9037a43a40e6806b013226c40fb8b630172149c07e85a7085e11bc5b347db8fb6215a961d2bd25854b162b1915da2ba1c52961cb6516d2113454e81b50126026404789b101b62d8c22292c181724afe2178d80a57b2da42aa844d0e8617043048fff0c4e2d8c28685390b4e2d9c95dc44f0d2a4aa43f6885324954aa63e5874f08e6062495452b9889a1d0c2e088fd11fe05c40bb8021010a06f295bc19703711fa63c1902f0fd61fa40f352b581ce07aa959c6030386159440d87f5021a40bc0f552b1894613a2957d0010c3d4ab605080d4a557166c24a52a980d606f2953d145168e0264807819b070a2d3a952c4530a054a8e0cd81bca54343a441f529f810a06640db529d8ba2130294dc7e50e294a668838620a52f167c0dc52958be6139a949c045252319bc224528f81f20082917d22f0acd4a36224866b09cd4a2e0308238a51303ec0a25287a4da1cd2942c093036940de81b86b8a507056403581b4a503024c0de527d89ea044c3705265862a1bc2911c49f0a15483e22784f4a3eb19cc41b4b5b8b3e06f2517c7ef101d21160cb81bc8fd3160427847818ba6079a3bfc4530a9d1dee35086c48ef3016c128444d8e8611344d887790a6614b45b18fff16c91de63a18a2f089a26c454e927d0c161de42dc920f0ef62d8c0388695244606bc3bf87810fbe211423a8715085a1bcc884477b8e8616e43058a2f153a40cc22689b11ffe2d9406d91f50172362c05c86f3221212043898d848ef32da49408b6324fa2a745178163089a26c403887430d2a432c5b286030c160e2c5a79223035e1de43bd877f205e1e1480587df24ca15942398b5b085a113c0e28b6703b614e424f87e8a44728bc22689b100e249f434a838b169e16040c5847315ee1f6486a90e324454a0654e87430c1611344d88fff0b7e2d9406d8627017214f43668d88a4cb28bc22689b1153a435493251f5871e47d2932caf70316070c932527f8be21cd293ec5b7145d49ee3f788550e79432e21786012196159293cc0e9100d49de0228446a4eb11748115247a48e2152939c4ef22a61cda938c0a101b11e4622780e924e21e42861d0c30acd49c63e58472a4df16d43798577085a1c4c23a526d8be213a2935c2330e1e1a32934c03f0135499e07081fea4cb039c0f343ed83920fb2931c09b24c300440bf525f8fde1e4a880c05f220149768ec85f6a4b71c5c39b525989b203628d6c6f32359495e21684e0a4ab13840228448905f1384050882ea4a7010406a52519fc6493e25084e0a49b1c3418586f0a49713bc924c5d10e6d435e7e580d89fa740bc87190d71fa51ca60e78307231a0ed41d887292115491e3f784f2a48b0ebc2fb4feb81ce0ff47f581eca487073c0ff5241802e05fa910c03909c5067e0cf9220a40702ac81a47918f221fb4901523f8d6a1b7a91ec4530a0948ee25184e2a473113c2785237807e11128e5c6950e292dae25085f6889b11345b591cb16ca182c812852516c548d605080dc9083069442051cb96d61134517911d0b123ffc5b1851916ce408407080fb15ee062c1fe873d10ae42f40f651bba22610d48dd51b587fa46ca5b5ca2f16d616c422691b52396038457b818b153a48ce2ff861f0386202481781e6a463076c85a81e6a45f402c405861ea45b1f9c3fd52198bf61be490c4fcf89ea15ce8a9873a889b11347e7854916c61a542a08b67089e28bc2da854716ca15cc305838f168e43245b485b90e0e40ec88486310c661994915c6c71da54326300842f21921592912c4ef0db61d4e3a988328ae705643058a9d02c605845b48573168d3f3e5178b6b1f9e2024871922b031a062c9128b4ea457) (q (ReplayFast.packedGroup 6 0x31dc63e8291184132ae03581269883310414b8caa99170d341da4c25a7f630cc6128299187531b663e8c8b053231b2a07c26f07714bae05292eaa81b1acc326540b8016037264dcceb19820a3c64d5407a80e31b2a04c0a504d5501e63b827718e51b9e6108c6d052e31f2182c6e706095016a028c2d18660a2c6125405a80a325c1488c9aa80b0a3414b8cc0a7f74fec14d829719d5500e183840ea80301dc9ffc75b0f3d4ff631d86c4a7f7326c14e8ca6a7f32b0c1f78acea7e726044c392e913290bfe9f9821a829305243d782fea7ef014403b53f587d20f8c1ef8b0ea7e74c3405f4237846e0df29f8c0f103d54fbe206837aa273185489c53ed80a6080a9f5c6130e854fa60858104a7cf042c06b53e581561b3a9f1c1c30bfe076a9f0c5af0c454ae62d292b8a7bf185436653dd86760cfc78553db87e60ff457a53d98362069a9ebc3570ada0d529eac6a7054e422a9e9c02f1f894f468238447007e09629e7c483208d4f363e0875ca797170488e53c9889e145c27853c78a3a13ca9e2c6eb06394d8601c812926c12fe62948bf8a013144c28c8bfc97f314742978bf881fb03f4804525d8c224972244c4890cca00fc22453c38b5a145c30e53c1829e02a401053bf8b5a188a9dec1a32777100c0fe53b98b661a5494d53b78a3a1cdc277c85510ae1fbc88384ef0af2187293dd27b23a54ed62d6852f21d94ece6d88eeb05363d929d8c26d04e6029415f43018dce0c029d7c03f0cca122422353ad8d4e19b415586c4a7573b5475086d51da54ea6154804301b94e9e2d793570c454e962b7880ea6af4d5c4074ef18c1e184441b4edd88c21a6a6dfc00b003203526dbc00901ad36866d08f051b8a0a347b14da19b4236dc1458d969b430a5c1488ef09b2336446df8f31052e36826dfc27f050236fa6c8cedd1dee0a146c853a3a7463c0c1408dc2a7470a1413f8d94a7433cdc6d382971dc54e7e1af939d82a20c829c3d39d270e368c1418d92a70f0a249c3539d9b8e3c1c1408f3a9dcf4e7414282971dcd4e766d5827f1b314e6e1448fa6a733001c00b8180a72f00140088180a72b006c00680dca727089438283569e4b1a544ac4eed9e4a3bb413f8f5ca723256428c8962a35f46bc54c538f8ee620529c6c0b9024d4e2e6bc827f1ae94e2605e80b713a14e1e14d8edea70b3f2c9295383a002077a9c0c25d17214dfe356826ca6fb023c9bdc08500414de61938e669dfb005c0c24e479f961fc406a4e2f9c8e3bf41a18e2e9c8f0d0419f8e4686f316a41bc5377808206129bac605017a0782945c6872515078e5b080b713c507660ec85cb03c519f633e8710a6e714d42948978a6e30124010536f8b5e187a9b6c4f30b8e18729b5c5fd0c394da639585f6a6cf17f4294861ca6cb03fc07e8020a6c701149b0c0a101ad4d7e05280d6a6bb011c2bb535b808e012c2b853598c661b2a974c1930b5e0fec97492c9a592187a9abc56f0dbd4d56107820d076224429a9c5b90c0e4d3e884934f22294d4688a910902a24d3e024817ea69b429c11c534b8aa242b42a7534988b614129a3c4a7004142b62dd90ac9b6b14b405c8db4a68b0b2473f53438d8a4d0631d869a8fe3010402285708e7f113c24d87f10e7d03ce99980f3267f4ccc0fe81fb0342125a99ec08d0102008297cc04325f14cee0508102a6731c7487653378be2138299ac1cf03f54c3e2c6859d092503e622d80f90a09398e321870a9c3b38749878333065e399270ece1d1d4a0d147315333839606740fc522f8bf648ba998c7870861485e0e59216a65f0674898532d839617da995c03901ad4ca624d84f2a64f1c941da53258a5a4c8e07382e502454c860e8831ca63f1bbc18e521b8342486a8e9c52523a54c7622784eea63702e46b553198baa078298bc5a90b6629ca98ac69516254c4e2df854909294c4625585f6a61f387c1968e16a61b1e6c3b05027856e409c15f4edb9db64c3c9868f23052e367a987c277051a0a2c6d1530d84fe0a046d84edba61a3bac6c782851db54c369868d8d05223b7a986c27b04f2364a0d3c14d034d4c2e31e870aa6133da46de82851e5d4c1e02393058ce208aa981c3f907fa0fcc58753018d2a469a97fc5fb10254bbe2d792eea5fb012441b52fb8e7a439430e52ef8b5216dc540467f8cfe19f42d052ed8bf6159a916c52521953ab630084c1245a159a198c3311d5943b6876861c86634bb419892eea5f319b415a822aa5e3185c2084ead9d764bc475652f7885e159297ac3b5203a0ec2979c00704dd4bc61968e72a5df0d1c73152ed9d4a0cd473252eb855a4122974c5cb0b9245f2973c2ef057d4b96133864ca5c7358469281191bcd4b8629a8620a5bf16bc80152dd81324b1e0cd900ea3274b1c246516f87fe0c1c8b750fd832643f2866c18b0386464a806d00d2341061e3c290cc8307061c0048182a5b714ac05c9002a5b31a0411c51f387fa47ca96bc0070135437e0738806a187062c0e185ab02c6180c86185670fea1ff4817878b21be079a96ad1eb217a215c1fd873ca5a714d440e52d180860352967c68f103b0b94370449d81560082036c8190939000e40e806d00051ca62018728a59b0ca41cf52cb814a09ba964cfd310114b1e01f8836a58710ac2fb52bd8ee6049295cc5fb0c394ace8b88af4a54f0b940738124a463) (ReplayFast.packedGroup 6 0x16fc229853d091d41de2149076aaaf149c09355558cd60ae2aa9c38f2aa30e2c5bd554f8d1e464aa15c3fd285555362dc87f129f1552e2ea8736a32714f422985bf2326521aaa4c66b0cc21232aa3c69517251d7e3af8756aa8b1a5437155438d1e521aaa0c68f04a954fe29680bb09831adc260553da062048a425cec310963b222bec57d0bad54ee0708ff0aa73150481955378cc21a6aa76c21d05e253b2a9ac3bf2931500e1dc9403076d54ce38186c10e69520681790e3290154c629f8ff2aa5f1a5429286e0aa5b144c0789328aa57096c15b55298a2603c40f7925f2651549e04b8494a39f15f48e755258d2a113c35b9224aa47051c27e813caa4308e422c86870a15547e31f86490e2251f2a8ec6390c821a6aa8dc6370c7e1a6aa8cc67f0d354196127906504b150be31f84290c8a10aca1755178c72190410582090d360942a8ac5d10979544e0cd837eaa230dfc1bb870d063d543e10493d6a3eb012c8fa550d885e2982a85c49b28ca21428d2c2df0e7a469436e4d3d835a34f2a84c0472975541e10e835ea73f4e7c1ab550581420402a81c151063d5406a448a48a9ff1c3c3868fd8a9fb18e432386c48ef31de40448258a9f72e441f68b84a9bf1a54a6f4feb83163faaa7cc5b9211e487ca0854f78906212422354f590821682a79d0e31fd953c60588272a9df115c83554ed810208c412754eb8412083415b44c384b21a647f244bf897e171c26154e987ea0fec5da54e7894a17daa72c7072421538e2c5858d06f93f9612c824f0d023f92a70c3a50571537e17291a6a9bb08749735135890244d2a6dc151076913e627c85f6a9b31a9c13954d78b1616341bd54d588ae022424954d38a8212aaa68c0e909e1533e71281ad1a71532ea6582b8a99b0944a4e8258a99718cc9d8436f86e20dbc2d054c985ca25faa63c38b176953162c385f6a98719a43358576a98316a42d98c008a23126c28884ef0e7952fe22b8494a97b14449b554bb8cda08aa947c0a501b103d607a928ea92f0ff4a4b54b984ca0edaa5bc45b0a1552d630a845320d552ce2f98504a963104420f47798ef209625d6cbad00e2272aa57c3f321d952b611382be89d7162c27547798ef2026aa3fd47f1e9d52ae1fa9162a95318c411c477f89261dfc24854a784b60edaa52c66b25f9528e2299412a94309041bf549f8a0e142c2298552a42344542dd9210a93b016c11c4e638c66398aa4dc20906a9526612e83a0a92f329c39c54958bfa434aa49c6b529231bcc39a548f909206daa46c38d07222902a45ca5b077e0bc4518548983164642a43c5bf0a7a433aa41d02f21c6520a94ec8291056438c3eb87390b924a72a42c70f08b2408aa41c3e929031cec2ea91e09f2f40bc87181eb0baa1cea7c5c49b1f0f113ca2c4f47843a093a799cf331e8e3e2c1cd8f969e673e1c79d83971e653e1e1ce83991f0d51fe3898f54a8fb10a42ac85a0a8f71adc36f5479818e033401052078b7a05cc9035477861a51caa3ac5850b2606da6b7cdbd0ac235baa39c19502ad51c62c2859303714a5e2c59296a8df06640345441833651040de546d9ebe3da42b08e3ca8d7125424794698cca20da4ffc52d0a52144c4ff546790a2455c1cf54658aaa18042eb407d918a231c010407b82f64a12000c07b000201f2865c5250d2a432aa31c73d22a64ca2a30c19b2501517e1af83550dd60c8246cc8d911b60082a2ec199010e06daa2dc099036948f629f923ca8b31c7493954578b7e14f431354558b12189aa29c5410c4e16242c685050be607da97bc60125ed51462ff92c8a38f18148e3522d8b4e48b290cc5af2431432e2d390caa21f0f9488754198d4e5062804c51d20110c061958300833b06740fb53dd86864f7257dc66f15f54f6602c93d881fb129c07e53a9814a4ea298bc5b7262d2d8e055826a842f10145b142018402085aa27c197226150462dc9410a60f0d4c98344398b7610e2a26c71d07be1ceaa13c39f22ae2144a1353478a12141c22d9346a897186c297880f0ade1b8aa0bc307044a088ca0b506b8aae41aa98ec517263951260e786170e4a18442fb5447839e07daa22c197037a43a48ad53b78e3a4edaa21c53f2839443620a910ca883162c1be543f8b2e17da8f2c42708564792a1ec5b90c0e4422a19c42b0c8a10a431f8541286550ee21384290b7e152404b848ea8731514a0e543783621682a1ac56f0db550a604c9428a8671b2428154319c5e0c9c71a542f8d92142aa16c427085615643079369221150ae16f91a6a853109c21485c309254e8e987900ea7434e8c9d0542787ea1ce2a12c211270e0a6477354238f160782a10d3b10571507e39285f68a47507c288852312ad507e4ad851712a950762138429012a170c247541b878a07140ee5419854e1b127c4c21d05de096277dcefb064e0c947844efb9df60ce47c4541786ee08c41199067202e0ed2a0ac21d06ad504e07a84a70a095046303857095f715b422448318b5620c2354c67b0d5219324cbc6150c2e504457d80eb132d504607880e7136944862cc8587012e06f2877c1c321dd334630a861319a244845ba851b16e1448628f853116dd334630a8613137226d428b89b2994f17242ea9120993711242704c979936325c145829919a1325e64b8293194d112e022866b08954fee322826e9843)))) (q (q (ReplayFast.packedGroup 6 0xf2c3a1860b204a589c5338a650a4a1a54a488a690a8240ccaaf54918b661a54292849b089e474c91292730fda1ad438b87e529221c52b13d465109557861c58bbca8cb070c8f952519f960372258c4b128c9212e1e58a0d031616dc42586110e8640942a3911d15a640cc2c4858b0b1a1a5456c855524a22b1c1c58abb071e2ab43928611117222dc183837d07fa08cc39e960b10a61bcc94d525183920fd438e873b10a6215c3a790bd089e07bcaf08ad6910318442a28097222610d437e84910d2e494434c484b879628342db818b15aa2204305902515a61a54292962715ae1504819884b15b1589e29291d30936113c3f692730b9e1d3a440c8811419589688a85770b76411ab10c49f01f15256297852917c9522e8ab83a0a21b54747fe4a338cd620da440cadb292a202487194968f2b0a0c74243cba9162204519910d0f2a0f2c1c496210e86182c9e585c116fe189c292925b0a822e02a20d441049e0544ac3c04703094436519888129160e2434a8795079a443416c82f12bf20f948d385250e864f2c5a9510d88c20794886840f250a024c0cd94610b16561a3cac8811466024c0e1962505b21d0c2e081bd03120f943ca562583ca57e420b9623881e3abab10ca332bf35184ae6c5c10e85561e886961504660db49c9869b08323a72519c881291611841c683910d2a28cc89583cd083228a41788e9d1d423fe433d86330d3528cea4588810e860e241c883e50386079489583c1079a1064ac38a332bf20bc4ae64a338d2a182c23083072726588417891a70e7a1434292851910ae189c5198a35217a1624ad59020ac433a7434d867b1d41561e0f28a2d05e2103474b47c983860f04a26871d100e214442c91570f92561a10ac65904292206a4588810e86182c9e585c128c2189c286854107122afc92d8ac0ac3f51e409e4afb80922beaac2c23100d122064408725291616cc1c883e50d2a0b8c39e91a710a6215429787e50ade285c38a86dd237f182ca494881ab0a522c2d9838907220fa450488831102282c34a9191289a1604429885710b2201c3f287cb220e1f2407087150de6586450b961d140a56b4a76835f06ae0c24a3c95dd00d6023423991bf030158761df82e90835586e1c48391141158662978622ac2f1624282561584ae413412751df8d2a477ab09c159220558462b8921f2229583e30c8742ac1b184406886c32b6d582e92696099fc61cd2a86d50d14b9522ea4587430b82024cb0481c3037a06241f4858303d15826a4587430b82182c31385410a1a40949e58add15be0fa4b03c0f128c5581641d85c921d551de0b89476ac07170c0bc804cac030e2455e548b8e86182c812839107ca522c50781c322561cf41e6838910a2215c5188a4f201642f40f4857b291a0874183835506ae0564379870714e6180c2b3548b8e86182c812839103ca103417183e52256522c74b55ff8e0e423a3a6c1670e9957f637e9264abf755b436e4417882a105aafcca09079a28aa20bc4171d2957de1788144abeb443475755f3841e08341d855f197163fdc5c655ef8a8a56728c3c707230d539630794e4ab7f0f34adf52c7812a4b1aaf6c0f920cd57ae1fe81eaabd30874ae455e7870a2ee2af2d2070041578e33586692211578607090208fe701040c041e78fe61e5c0f355df843a0bc415f50078a76401aaeec2f102792f56297851d17a9576e0c981eeabb34a6c42955d78e024932aeac2f5083d574e179841eaba3015c01055cf8d2a283aae6c40f1d2d471620d91c503bd206e05c842f1035572e3799414a8ef0744a3b528da51a138aae4c09305e206f4ae3c259049e066496c55c5811e570e0bb81b4ab83151c81955bf8c0a02f40ef55bd85f20e7aa9ed53d03d556ee0e49426ab7314c4093443d887a15daadbc49f0a76139aadac655043556ce2ce81bcaa1f083ca8755b182f640cc30385c12822445433794f7036956be13283b8ab5b087450255ab81c207aaad4c38b1585569e05b81deab4b0184080443b8fe2035a026c43b10921fc49ad804c8f2b1e540f454838b5e0fa40c59483194e563e404958f22f9568e28c86e0ab43163c2fb559f81a21392acec0d1028d5156304853928aa4872acdc5bd28c1566629c8626ab2f152481955958b82189aac9c43d287956460508146ab1f172c30f47538dc21d4c27a558d8d2a3ad2538d58d0a4214cc538558d92ee14644bd54d38a8e534a27dc4fb0b41562e4c8853d131956261f281ea8fd303a424d87e903bd443e0e1910eab0f106c16283a0ab0b0e34ac1c391140d56061c48aa8aaff0e241c68391147555f62d986952ac955ee3b987fca58b26fc1c289cc8c0318042178695258953be0cc94eeaa2b1fd43fd90e30fce545439c52058e1e4812947c2a9251d435e13a90d69f2f039c1fe8f96aaf319ac22152c58b664b12abbc19b037555d6229853f28d555ce0cd957181324042ab7c7050dfe1932ab6c6f30d6a3fba8ccd19905a95526229853d0b7e464c246866f2a921cd2ab5c1c907ea1c74403873b01c221447f884990bad55a62d492c4aacf524c38a556583920fd438e873b10a2214c8ab87e50e2a0cf4195839eaac71a3cab0c6f30e29557e4258a6aaaab411caaa8446aabb1ac4255555b85c2048a85dc3072829212e217884a9feb3fd4a4380e12175423e2dc908eaab3) (q (ReplayFast.packedGroup 6 0x18b69c78122840f1e8c3d793ed0c5a081a9e6c001279a10c285cc5af0d2a186c85c8714ad9706f40dc805700764f02b64c55d0aae0612b63c71d07e64ed2b62c649001a0c7c0c2929706f5523e2de8179291d5b0e375831aad83033c0a356bf80a200940868076ad7b463c84756bba34205a43fe878b03b1366600381029b1f36646c756b98b6a16040d58472a32b16f48ca404d8b760132380c3ff2d0a0c1c1d8837706aa0d5c1198231231e1c2438082690c995a161ff8e468d5f1abc1384c85990632142fb53b3a2464f828c0c7eb21c64602783c5030a0e116c0804ef3805a075c05f4d999b323bcc145828d1b8d3bce6cc8db9052e4eca6ccc29905360a3c6d84d8f9b323bcc6c7829d27653bce14996849b333bcc6cc82911e0d5ade7398e170ac239a2b5ac6af04d95ace0cb900ea47f3fdc07082ed247d5ac62fe852b0c41459ea2683c122cd470624d851501d613cc8cfd1c1233d5abe0a7817ead5b0f9c39e56ab832e44dcb5256a98132521ab53c4131095514e07d94530bba1784282859d03ed13de0f681eb0b02174c2ea857309ed079e24d85150386079ab52c19703f95a8e012865109725a862348430a5170db4945569f855652eab4ec3190636004431e8238ad374a647f656998216598c2998beaad2f05a41e78d70a33b46740e59444ad2b1a9c8455693837a090420f48398336403c0488838aacf1a54ab3565787ea0fa45e7551583da07ac2bd9514a6db1fac8178780a4bf1e4c9b687ef0af213d2900c51f2402202492f564b8a264ca2976c5a525d953c60e89656a9831694b2552658e1a4992a2ec5af29814bde2d392f6a82f170ca2e419d83960672838c6b129e141be1b683a520de41c413952a98b664aa292dc51324b549f6290927c9c8f0824a0b473f8aae391a287c50f0e7d5a462d9929aa1b757cc86d52cd87864b32b47c4a10d655a367cb8808ad17438ca55568787fa44ba91fc123016a48faa68c687214945f60c9917ca4bf03a428f96870c46172c2e3857903d6497ca685689815656920f3c0e903ce13ca9dfc531277d5a1e28f862124022022b42c2951b2533c640486209883310467856838cce5a06023822aacff4c1ca848734887b4c1421e822aacfb10ac21384e8993b0a5c64e4a2f945e13c2b3dc4590a0952de24f94b6a45b14bc916567987fa329a8f0d107217a434c2e591e0a5334a6442b52018fd640bc07481ed03d61604900567782b255cab38c0992ce1554eaa9958f947e0e145264ca7994e062c2d794812b1d59d6336821d0d8959ce3418710aab7039caad54a38a7e528a863c42f218d4a3e021928eace3170c98781baacdf08741aa566d894602cab35d629146d59a6b0586ff0c9a1c14b0552c38ab24b0ab33c5350c45599605a8caaacc714bc29a89e4acc31a5436d565f89d2139424f8550acbb3ec479f827d1ed14fbe0cd93eeacb718dc324870aaaef0214abb56598ab61c2ab2bc31328e5526e107949aacab45144f55653893e141ab28c6c30e69593e27284e70ada49fab26c3911495592e2fd8562ac9315742ad8320ab43127cad0850a90231854408443f887e15c2b23c2e501ce0ff416a564587fa1cf2b21d2e912e15906250826e8f0303a43c0563f843e0afab1ec2eb28f558ee0358f88a47f127c29b923f09cd1e063c0858109e958d617586e296cb07245b255e7893e14dc95255dd83d60b543d68792a27b193480b913caa2b172c30e536d8f2640bc3f7880926d92d960738b6482af0c4c0ab5491878e2f4aa25c6952895522ea458850a55f17fc95793e2a2bb45742b352bb812a06d2916c51d17cd212e425922d27961d0a916c84b0796583ca4895e70b6648b45f88bef0c16170431385550a1a150495d8beca45b212c3a185c12bce182c313850d0a8258ec30281c3079648b42d994910126496c5f98bbb250a10bc0c983fb02b24bdc3fa9515205e02d405e81ef089a0384aee522dabce524442583cb0e86182c2e086270a1a150434a925b17e64a8c85f806b02b248b2b03c6f90c01579e42583cb0e86182c2e090250c4e2f942a08be715a6070ca308bb703260feca94513b8b26066489d5491ac1e212c1e596352c7a579cb03963d0796212cb079635292240cc2a090330a1a16f492d838517755246b07963d0796212ca489634ac0f58f41e5860f0e8640948198be5176e14342a083fb2c0e2f9ab1ed59b109558ee42583cb24b62b5ab1cc4590b4158de1e79374ac6b16f4307914517362e548129033172614342a0925b172d40368068fd4ac670e1455d56278092123a288c5fd0a2152461c28bbea81f2e5c1e28bcea62f28bc30e4b5b8b162d6a8d2c3c70899212e1e5884b29221844b1391a5147e503c81295c114ca4c5c535869523421be48ae540fac4e0f2c8d28a3f2922212c0e18a6d0b5e17fc30f880b101a1e1480587e5234229acb198695281d58ce44d889d11022992a07c715067a0d0c0ee51a5ac6a524430883cb1096589cb198a6b0e86409453286030a8e1a548d292d5149946963928611060e4694379872f2ad210b427084e50be6128c25080d1281d46963088fef0d6a1b0c22683fd234958d6b1383cb29221d0c52c911d0b12201c070902101e229a2b19d4912c6357043a1562f82c6159ab16c0b503b158ae1f88baaac531b0c06895deaabf002c00e817ea923) (ReplayFast.packedGroup 6 0x4d76025935cae6f486c2d052a79f2e1da4953573585ea024c09e53c9889e146c27a4879adea4ae2277c51f10f21cf42e484ee8a2f16bc28b85c727921fac3f7880910aa18742e4873a8b8f16bc2e885c721d95cce3798fee995b32f41b28cacae2f1b5468953c388361f0c3e290e30f0a468c39c524d8e42493216ec2dd2e2d4c769e188090fd6438c924d24926395cc60b18564ae5f45cc9b75245875a4912b17c6032c5d3ab62e98eacae5b05f4026572b85b2107ab94c0390136003c06b57278c06058c0ed526fa4de05640d787132d715c9630785f6ab431844ad0572388261d0ab90c60b0c4d5c7e04781baae3b039caf5571b87620edc0e893c4ae331b0c15d555b8e3a45c41f9885122ae526295ac62d0c4140c695a90312ab51fa60e180b90a2a1fa2b8bc0b7024d4ad61f292b4ae2b0f9c28855b980e256e2b89c5f30bc2151421b80cf09c54a1e30886c3250d13f627e86ccae23521c36655dd81ce5772b7bc1972ded5c3e1a69104ad43083c1058376a33f194cb5044f18936467c278570d8c1a10d4270570b87fa450c7f4883cae1302648075707860e0ffc82183570476107ab82d0390d4e037c13857038146035ab80c0130032040ab7fc55b063d5bf60cb81f68ea703ac3a956f9815a040ab65cd7b021a34b203ac7c10eba01d23e8c7d101850bfe14d865905fd11f623e805d08bd57ee0cd8197080d44ee0ca913a89f307cc27c55d9abf61c527b7c5330d2a3dbaae5c5c128c156667d48fad0da63ebaa5cc12b03ed4db607d93bc93ab42d44ea51e181325aca8dbc1cd03ed421eaec94aa940305447e383ff063d27ae01090672971275630191b6938f14849b649a780524fb48438fc49327196414d93d292fb065ca23487981d6491c39b43dd87ba27ac43c91e090f71824acc487987ba27ac43c887b289e264c4d3487b90f627541c5897c90f7572c4e3887b07ba27ac43c944f134e1d0450089938b5e591442b9107229a264aae5c3dd13d621e41ff90c92086572c0cd9692ab9725f443c83dd13d60ffc10b90f72b96269ab0ec3ff21ee572e0e091f2a6934fc430f51e18e8228023bcc0210d1e1de24fcc0b52a5526de1ec873a90f321e44db49e18b165b2a43cc9e107e645c443c885713f225f24fed1e110ae45c24fcd107225a264a4dbca0107ba1d044f5487b871e25f217dc71d07de0beca3390c490f32784ae5871d0e7621448ab8993293226dc1ee89eb0e3a1d0450085af0bfe43b4b0e89f90c2214744fe83dd13d61c743a08a010b5e17fc876961d13f21b0c286887b10f2127c27384e101a6032cb7e83c5138e5be40b8802101fe4d22b7ec0b507ba27ac38e873b10a21e143a08a010b5e17fc876961d13f214340e281e102b25be60698197037216242e1921d2de61122a4cc1c5078e5262b0ec3dd13d61d042948a00ab970f744f58741140227844d391d11325509e89693f1a9e620221eec3dd27df20244f9d0e32d590f764f983dd26de28024f9c3dd140217fc4c943dd93e65be44d3968b0f860f744c983c108360b6438e81c9284e0be41f689d5072a104c43d88790e760e441c6885112fa271c8ab93ef0742096c9f8961d136d4fc610e94ff057127ce4f087252b9627ccb7e868f2d5a215c85e96f9134e0fa41c8897d0132264ca4381c327e227f2b7ed6ad10ae42f442a856f10a61f9417196f9134e0fa430586dd0d6a264c41e87350af65582ae5d6f9134e0fa434a85b313260e244ea912b224e0e341e6883b138e26dc38a83072b955be6b7c838913a92dae5b5864cadf35be42e090d513c2182c31383df0a1a4b744f996fb85c64c02b7bc5c12dee5a92b7cc39112f95bdeb6581f8adeb460440451498b5e4524a2640878332021c80756058b5e1a5485c96050e2944a61f49128abeb032c06980208fc7108c3f14417882e57d28d2c3c123495bce31886330d915bc6a618577222a13742dd9276895312a435985f5016550362ac855b0bd617b4a064e299c52387c1a18eba9c530cec19e8e28896712cc2338430addf120422156ed84ea1b121cbd6eb1d5e0e5c1ce8e8486070a6418156eb872e0e6c7435137a26e103a9a2cea1268a37c29c3c0d5014607da773c1111af536369c38ee7053a0a1c6c6416d829605b2b74c65d069600cc10c420786ca081ab73d36326c2123ab72c5c320ee0084043848eadc7015c99d5445832e06f4a228131039607daa29c54128a55b860cc80f703ed48ee04a85c30c1a10d485685452c06123c0b99077019248eaa7bc1b529ee40cab6fc2830d3d05ae0a5816aadbb115424956db86a23f1ab6cc011002e040ab67c00500220614a0b516b8a2645aaaf7c51328c5508ea1187fcabd3053c0ea542d812a06d4807819b032a50b42e195e92b92087c0c24ae78bf617f42ff8ae6a85b50b404a82f328870824105824ea85b565c04a920705e657bc2e196cf283a510c2869121201e06d4b59818902b250b2b6bc8d5070a236aa16c4270036183c20f910907b250b439781c103aa0eac15d80b52dae4b7c4af89632a5223dab6bc8a5118254a446156cf812a481cb6794790332457ab6ac2b90e6a3fbc3918272a7c717fc9f196d38f0a202c31056d1870a2c32b67c09505e6051c29f813d0aae183cb01900f036a5acc20f85990332066c08493c1015a507c20855dd83860ff4aee56cdad62))) (q (ReplayFast.packedGroup 6 0x36660c280051b3112f63f384bcaf13056496d517982f645e2bc3c71d0e7643949b757739c3e06b4698576da5ea09bc321831ca5b3093c96c8258a57f008431f8b55847240aa5a9c61110212a5e1fc8a9921aa0fcc54d49ad870a2a5a43cc51d10f114461fc851087974afc5a9976d0e8211341e59789135a514c5aa976f8a325beababc52d2ead2d4ebb68b532ece4afc57957678e82212aa2cc9f310752d4ebb697730e821134bc38741089a0e245a952bf8e825dba5a9c60b0b82189c2868741089a0f2c2308af328b22d541c685391686036c5a991af228a2d5cbb392beaee75db43a0844d07225dcabc3c38913595e0624a8491086e41da925c44f0a32492a5a4c0b91691493637f924cab771c74add577d8d2a3b4abb6d76d2efa572cbbe8a050e82113417197872f020f2abc3d6ad10ae42f442a856f10a61f941f3860b038620f4bbc95eb0af628b407080f12bb228d434a8a31012e3feabbed7872f165df2bc6cfe92e395e2e4b69789aefe0f2abc3c741089a170430583cb2f0b189c28696faaf07070c42cd71d0f2f1e5c42c96acaf032864b7d94530a3228d2bbfc5332df55df63a0844cadf70f9cb7d577b8be61382bbac00704555dc6386831506f50eee1dd96b0a00302e4b58900103b15dbe1c4844ca1b30ce47355037a7064362818c1c320613f6eb49904296db14349534af98a425162278c6df0e321c6c81b43cb8e822be4bba85c1089a2db427883cb0c16515c31392dd0a1a3f6c1c4945916a93f6e1f489ad0b063f6a1e5c3cb16d913c65b691db13063ffc550844d07d214b4bbb8aa30a7a0bdc2784b6d81324b74226900f032e2db2278c2ed1d35079e07482ed03ce16042785379a6f23a9aa2cc3e92eed2dbe305945696db0e245794b5d8afa1cda5a8c19722bd15f6a2c857d10a12be63a0844d153e5dd457c8b5d2ef20e241768b512b9626ca57cd77116da1d04bba976f10962be4859897d28a60f6407095ef16dd5dbe5b6976f153d5dc63a0844d2eea170430493cb0c4e26cc29c9770aef30f7c8b35777a28603a427b43cb87961132bbad7752eda28c2bb7c4ad089a26cc06d976eaeeb1d04226976d0c16515c812896d2ee30bb4bb85773871228aabb8c6cd05ee3a82bb7c0b905da0bdc6bd576d8e825db2873c04121ce0602bb6c39108995dae1c58a98aed31e5c42c8fecaecf5d3c91b81b48f234d6c98245b58b6a01c43c857658c06465abb1c16300e24bdcabdd57b27195d5e0e180e72ead20c60e18830a65b157499643bba002471a0dfc1bf07755b6e37596daaec309241ab575f8c7a1c3c18f837aa4c700ec9315371812a457c04381b5032a4dc28cfc02b233d5d5e17280b92a793c8e2a284e69e333c6470082cf1e455d3e0248444a637058498d47e98c0a1fa2170c2e123811e56783810481b31e5406c86b52eb542260229088ae87199493b4d35835a34d274ec7131d39052e76487131d9d036606c814b04fa0a1c35a82752e923ac474a82491d6a5d0c3698eb2ae8704e426980da80eb0144015865708ce12cc08a8074aa272d6ca8953ed8c1e15da33cc5bd221103660a5827d050e1e5435a82752eb65d2474a8043048e092411d8d311d6a39e4015846900a619e41678de9014204ac06c84ad233e1f343e087a30eba4fb41c58078ad473ad4839c7131d75052e0a596a31d1105b601a907282971e5472f814b1a56092c1238e8d0daa3a020a5c7951cbe012c13a867304560c8c0b684612e863a4c983834f1c323a147418027035a0a4c0a58e81047639d40299760840f052c10357438f2a397c74282932e863a020b6c7951cbe09d4bab8d2b2ebe092411d8e8d1cea5a8c7448673009608acba78323009619cc224855f15f60d3c70c8e83004e06b40a5816d040e1dd2b51d75f0f2a397c1248e8d047639d4bab8d2b00a609d401584692d460c8c3898e93260e0d3c70c8e83035a052cbb0c079040e1d52b51c6b50f2a397cbaf82491d1a5a8cba75757aeae5d7e74082931d095d5e3ca82471cbd5d4604d973b801e0352b9cc13905ed0c160a58304a13b028484e56a384ea4c1c338930515ee008c025803d2e725cecbab824904765a8c7478e251d8a5d4476894cf1cfa081404f84230cf2014c03c87550f461d149f6814b06c2412c75556a3851238647448e8d1cea11a4b5181ad00a65d763e0875d00f15ce66b597391b0e360468d82490476195c6c28d7708d2014c0d680790eae1f3c35b8430ae935d246be8d79050e361abadce5f1cde0a1c7325759aeb21e5614c8794aeb33a3c13f8eb6aeaf34e41448d2aaeab00fc237497992f25d4eba98e5f052e3a12ba9c28505023992ba1c2492e855d3e3898e9292f35d24397974f2e8102ee4bc80bb017a25a24bcc979016e2842ba8ced108d23b12ba7c2492e9a1c4c74982851d755d3674682851d695d2e76b87131da15d26ba48e8f050a3adaba4c29d05123a12ba0d73f2e825d14148974784f63a12ba2cd7d04f235e2ba1c7131d195d06b9f8e811af60a1474a573f84ea036ab9dd73b052a5cf61448e80ae773a3c13d8e9eae7335ec6c3827d1af12a760cb95c52e1206f40dc854d010a05c454e538387d2449a8c1c5ff038a0f1c05b93830c41450e3cb88590f261fbc8c14787ae3a3fa48a144338cbe10cc3c3820080df113c7e7400380de000ab16c1592c59) (q (ReplayFast.packedGroup 6 0x246e1a6834f0aed13d62918401266a038446c842b0ab2512457384f492331004aea45238a46100400d801512364cd2291c1ab0a462462491c163245d246644c8919187a250248cc5af1d4e48ba291c1ab0a4606ac4a08fd511320f841c589230a3a203c2b786f3123243cc2fa87350d6a1c4c36d4919880643c2291c6f31132109c2dd91090bc20e2c87989228a23218428881ab1262148c45a45118a222366307878c8a474fbc8a745118b5e0f8421585592892148c4a588b912a252f4405900b2342245c10b8511124d148e215855928922364b8a83e089eb16bc27a8523262d2366460895d229e202c80591a11232085c9c144f587c2148c99484f5089e2552430c8a507c2218447b851d0b5e17fc30e880b201606ac47191e112c2221c006801f0036005434a88eb187a23624b0c3e110c223dc28e86450b5e17fc30e880b201606ac471863f24fa30f44b0527d803e003400a801b110e23661c588d911e606048d0962f11aa1bcc8a051e187c2218447b851d0b5e17fc30e880f0ade202487187eb0e86492439e88eb07b249f4b9586e090c30f840068645003e006c31f80150e82239c1c4839111b2221cae581090da221840758df0a32f03c46f851678c2610ac2ac860b283d450e2909776a217070c0f550ed8a42450a794c0d91d3d24de45a80b9126d33c68c08cf09e3b20543b981209d4f058c45a4e2f81e257aa6f2c72f1b1d06ae1f081ab0a3a21345aec80927c125662ff919690eb170c21384290132123a0d5c8750355246eaea810290eb1d0443a41ab835623241f08b5d0e3a1cdc4b3885310aa16f48a287cb0fde15bc49087b7125a518443f891b25ba25625aec8c90c0615540d581c50c8a0f84213863f0d8e1c7439b885110aa215c2eb87ef0ade42f424d895f0c222d74a8d8f25272225647d68fb9089e0f1c2a8910b01a224125aed43910fe14843c091e111ed06ae46481c50c8a0f84213800d003e18fc45185b716ba1b1c38e873710a2214c3c2900b035630f40c0896702c658bc3798e53078e24149438d11816a5c9a0d5c7cb0b6e0f84a8d8f252722256468891c3089e06ac3a74b5d919207144af849b0a26181438e8b5c987b16ec4abc60f084e003400f8ea70ae124e612e8de492573cdc794828b1dc513be87685c70bf613bc1ee4875987a255c61e893907c23c748b38e2f038a4ecc43f892b0e3a5134a858874a767484c7175383871224a2717c85f1c5e148417683df224e20a4370927d8d1e50a28b3cf1d1272459c46388c9084e50f4383922b871a22ba8b3c93922ce0f74909c2ed2ef1459e61e89390b76109c30791090e0e459a8b7c3891259459e1ef838d22ce0bb44334f1d92720f8428e93b29d4f363488447c787821f1c8a74e2f8722220a702c427001a007ca08943d1b1b1c1c0bf4c3d9272191431f86c72a365df445e83c11d712db61ed953492c71c742d794ae929f065ca8f4939929e191431f893908c22586a8d922a92b75044983943c927324e4439894712af50ec3a1494f927221cc1f0842708521a3c34a89472876025c4a98493092216ec2a28951129617ec24d93b692730f84290871d0e6e215c883893927c2254a49cc3e10e3a1cdc42987cb10aa1fbc2b7891b128e2144322863f0d8e042c006801b11720714495894b01ae126c05c8605187a175a495c427001a10ac00d86090a86138c27086c301a9246e29085b30d2a113c93e4901878a245a476ceaf2dd63a9a461d41d065638ba44fce0506ca37e243bd4251b191e4e1b28f1c8f1b1c942ec43e187c2227c3c98391129d0f8648087930f1a23b41f089630b82212c43b92a300d6182c5b686268f1b230c1f089630b82246c495878d12c21e4c4a790d51272513442887850c06584c85f478d923624ac3c9894f23c61e3248dc3e112c6184c2e0819706c2547a480c92b0f260e244a743e18f26253c461914f1012438c1f0944d12711e361c6891a87c31e4c4a788c3229e202439283e10bb24e0c47645d98c2e073c96143e18f26253c461914f1016402c3c28809205e1844307895b12c2468448d85d902b20f844768217071224aa1f0c793129e070c1f095bf12562404183966e8bb31e4c4a788c3229e202c805860f12c2468448d86190c22256c3c685d90f0a202481792ed25ee1bcc4ab85c328fa45bc47681c307c256fc49590bb120145be324863f042e1c423c9d16f12361e4c305860f12c6230c80689608f2745bc48d9431084e484c44f944f0e8223b44b185af25d224ac461900d12c216f4884857102b24abc05a946110ee1e4c397967ca42745bc1c7891aa2df5e4444f97592862109c8b790c9242650c446183ff2f22227c2db8961169e058c3798741245e258abc8d431289e1d04476896325d224acbadc3ff1fb743240cd8fdaaeb30e2c495543192721d044b1917711855076717832928614c96bac975a8f27042c006801b01ae256c05c89630a56153c6c1478d92c617fc0cb819b11da24ac0e1878d10ee0fdc3c9478d925612b44b193250f1a18844b153258a1a507429147939186062441e87930ede02e4992462d8c5a1872ad3c3c72b4d499e0e09266af1f183c88445b5831616d28f4d00f0b8647a2afbc0972bed3f760708fdca30714d48c14451ae9a3612036c44f08a201b293ed27d23855e2e0878d1a9a5f34ac697839b1a61) (ReplayFast.packedGroup 6 0x31c4356820d05b202d4334835f057e057447f868704a131866578c590832075c1e84c1798ca12e462f4669817e31c4356820d05b20d541af937f060e200c128815d8ab6156491840bf82ba02fc64782c509fa31120aec669191e09ec191815d18d632d43cf876518c20b0416282c3182d318613d809f05ca3bca0aec21d02b922a662b8cf282bb19a41a780bf191e096c0ae8cf3115233846568c578e26339a454c55723ea4114268848119b5057613d820f013e096c102815c8e93107c226415d8aae075c55288a9005a0b6405a85ef0bd615642ae84fd2c9e51c40598ef3130628143b0813d02ba00f48318748982f337c657928b18a128de017802d18ad0f5e2ab858f0b0a305a05fc669191e02fc51b83d6982f28ccabc803f092928de630820f11fa1b6463143d798c21b5c63240bf817e0f5c0eb8ce30dae33a21ebc5db016a17ac05f84e704b60b6415d827b15420f5c67184b719d10f5e13d80b50bb6096c16c80bf057617ac2738aa10cd20c8c2ab83d7182e0d3c8fa8c791a0a343451b8cfc98f312d4aa44c17805a09ec04f8c17023a12dc7798ca50ec21e6c1094c178aae34146838c9f05fe12e408c8cfd0912305a1ebc2c304f602d42ed825b05b202fc15d85eb09ce2a8433483d70d1e19a464782d906be094412c805b0ec633e425b8cf48ec70db490a43d78d1e2a842ab8aa50b1e16141a791f5091a2a7c389842f1a0502fe6418669041e323c47e80bf03ae1b6467340bf823a083c47e802d04f6027c19180bf0ec21e6c1eb8ce72b6a3264389904c87af027c016811d04f602fc3b187bd064610641eb46698cd231e2826c34f19e519a6334839b0bde17b412d82f90772315413d825b05b202d40eb8a9b043a0ada67cc20b19f633e434388fe8cd319a410882f906a923fe2ad855911fd19a63348c9886b71ad4350835a8cd319a417c904cac7b06b4606504d8412156c2ac835919de19c4343864d047e1a8466dcce70daa33a2334c2c118dd0d6e2ad855904161a1c326822506b619a46524cb5805e084a656cc710bde17b42c88593049628dc124823f043a32d4826834d197e0ee465e8cad050a0e6c5a64cb5997e155c2c985850376316cac4856103ae285251bca370de6303e2f685db0e6928de638827b049608242ab85930b0a23f411f821d196a05642b081bb146e0b046074cb598e209ec10e823f18e217bc2f685910b26319c6778cb5209a0d341dc8cdb073658f2b34c8fd191d593e0878c46ac7b0d945a6562f8aae15740c0561983ae584e0d695acac17164c2c281bcab0f155c2ae9586abfb00fc51948fd8cf623f2af5c5db0b0a04e431348fd8ab6156433088fcaba317ac2ab85db251a1112ae4c0390ab2157405095d0ab7f31740d68c12981f303c0d68c58ab13316c0d68c10a98b1614a624f2d84f2371a6cfcf2d2e7a367c1438db09e5b36e479682851ec9557613a82f6a8fb51f4b7d554d84520d5aaa4c4b719fd54d627f8502aa17005400d8100a97b5a347ea54af8b86026486753dda7ba14b429489f4a7bb27bc29a8bfc89ff18542c784ff0bed38d671a93dd1c620d0472a547d8a5a14944e050958d92429484a4e35a7ba0ce419e8e34a7ff00a410993ff00f151063a58820a877009408d8076a0f31c3483c543982a206026b7cd6f1b6513d617584f4a18f0b8c172887293fb0fc44fe42ff805e0bfa32fc525218d00de01b865e924716944914433806e10ca2d5c5ab2e6112ce32b84b2866f1964b6f4305866e0c12a19c5ab2c5d0c0e1a2830282db196c0b653838e4e4e0aa17d42f035550c6a1981aaa85302c4aae51e5a3ca06aaa12c6112cd1507ea208182a83b1844b0551cb8b66472a828d6a120a14edea3095c8a767182caa453a58c1e593a863c5a9218d1e062908780a2bb16a48ae4f8b8a263e2a21ec60d08794e46296963c8b5b16b4b0c53838e1a57f2998c6072a99454e39b9153279142d685a91c6a5e31b849d292b880cf4bc411c806500cd4c5e29596cca4fb1da43b7902f101e5452932c039255948be3939264a3c31f5441186b88cbf197c9988200887f183421f51978c2e17dc2c981f8a2df4dcc4bf852d14f5459e1068007003602ac99f4e2796c6389a753c1191d3538be76584b91d85024604881b69c4f07ec0e6826a9937139c2a8843709d130f60d1951092c339fc1608e9092bb57043048fff193524de20080fb266924b61738899879a106a3f6c1850042066441f479781e25622288c18b2e150f863cb8e2e8357191431f86c7035607941f0801b002a04248cb44f5816e048a0d5c51103561fb444c88b509ea250c702894102c6003400f81810c8a18fc3638e2690c30e2c49647ed8fda13d42888861125a0e2c4514861a1aa21823f6c861039e459a288c8610c2e065c28887ed0b824354a8f47ed90c21444a2784f512a643548b7451190c213d40d589430c1606ac322863f0d8e065c30b85c128fa192438886270fda144485f47ed832e170400d801503ee040c098c1311089144628889352a365df2291c7ed10a6492a288d0251ffe21bc90489371b1113d6430861703560f84324863f0b5e144427a944f032e148c49a85c328fa22d42ff871108064b1c0fe886f01c2147c4aad6f50c39148e0d584f5289e25541f044f5835613d41f08523126a255645a85ff2639249e88483530ae1))))) (q (q (q (ReplayFast.packedGroup 6 0x5a48d090052c6d06ce0d996c9286d5b360088005030959f60b486032847508c8d0564f82d2593ab34c3fd164d5946b50936d035603cab27c6f922b958f62de9548ac5f54441bf8151252d460e8e89183133146ae29f91aaac570364747962b1d3d3a3e06c8e8eac5709dc7375613a812363a9c3c03924ca4e1aadac1c5291556b61358b632af302bc0fb548b8e3a09741f9948b22e126de0e085d5136e4832aa4c60f2877425ca1d547184da09ac3199774a8771e4488453fd994e281a9fac15503a94df6081933b094633d27fcc6a11ff14c7e1f983f916f1420e0048155210540be817971ca623005c00480d4a507183c0265261ad161e0a77ec0071df92bde3388af6a07340e4136826b1cc602bc2ab85f69d8b3b4476284651d95495636393aaa4833164b579310a4630bbc20f50638a6a0fc483151fb8a6a258a8f0c17b0369451e29a93a6a267073c1db511f8d9a5bcc8c950e581d6592a85ac52921ca4daa6dbc0171b6d417e31e905ea0df20a436f506dad1a453a7c1c3b1263e0eda77fce171cca0cfc70f4e1786720cec70b4e73a23e0cf419c8e729c931c94658c6112ca123b62f981d120d213a21ccce6b064e3aa21cbc8ed072e32c41cc8e8286833bfc7c18341067e3e6c8488e48a0c7039c0e481eb21ea4f827c1ceff064e3e0a826c30f0de13f160758fce9e3b42d48f54ef38b8647fa6ccd6d91b3138be00282f504464b62692c5f30bc2033c29d80fb09c600fc09f4d1385ea4b62686c49f228d34269be81b49a0f3c7495c4d058fca1f2c3be926f0e29197e941865e993f1a5429986e098c7195c8f0864e9837065ca2394490946040c02b884497fb060ca1c8356946f09bc870826d03a617da3b3c1c306f10fae9fa876707d60fdc58e4767ac562c423b0cfcb21411d7ea1e9015211d193e32b8031086112de0558102896b12d469b8ded02263a6a25ac4b5022e047c69244b59a5a04546f343d79d3634dc08c8d82818b091c26883d68183168468284b50b4204bc06280c1009206f4b1740c18aae04cc09780c107af411412484948183176c09581330bd6139c9ea8c71095a042c0608243146e027c6438c6b0502318c32a8fc4818304bc6068a370bb604ac09985eb09ce4f54638809f095a042c64783d72ba2118463780530266042c641864f01810f5e51b93d518e2027c256800b11fa31bc0298c830c9e321c23580c181821d7ca1d40c5896a1684099812b025e2ff400580c5190612dc644966907ad1d662948a16818b168425a855723ea0314327cc6b05020a6c63893d5191103160958133025e2ff402480230216193c3b080c5193e3152327c767025604cc0978bfd0046155c085879b0eb2303432784430c660bc4845464f8aae47d424a824318de193c6354bfd8aae51acae84767821604bc2ab91f518e204cc5fe87668c9f014c03b8fc508c2193c2214767813e30346358c89004a03043b38751066d2ff604f8557146655e41eb800b0046118412188fd01821d843ac8c6f1836014c03b44b58266168425a8c82966718c49fe44b58b42341409581330bd6176c271812f091e189c17a8557181a320423384b517f62f945fe8bf901f640dc5994d058256307a681c61109cd340618886f099fb18344084cf98c1a47f267ac61109c5337e7178d8299b717fcb6981d888ff11fc2e24cb59c6a540c1984cb38b724d3a658c3971d4932b6002926098f303442734c6793ae06249404c63a61a03024acc23306fd061e0c3895898c305a40b08a6a98b3001c9204c53adc247ea1c0d0a7070105960b28ad898a319943319108989f03ac1728e0098970fc4bab4c458bfe44ca60bc391143522a62ae96fe8f7f14e424f925523f919a668a86d71a1112262c8859306f50576397835e817f057439780bf06bd057619180bf146e22a433482130f3e1d940ae82d9016a0afc3df8d15016a176c2f585570dae319c6778d0903ae305c55080c509d204642448c1a8f7f05743df8d14982f155c25684b91a021994b7748ff890648da454c28d0cd302fc0ae8ca8817f19a40ae80bf1a261b5468a4749852a33a205fc21d0cd2057405f8c710b1e16441ad868d0e5e19a405f8c7105b20d6483788a9052210643a448039a1e1c4c68c47bf82ba5c5a334c0b5100619a40ae8cef052223fc60b81d70f7e092c60c94752c2523fe0ae8cef052202d42ed88030bd619a4274815d11fe075c63348ff843a2a82401c15d19de02fc638835b0d02092c15586a7052251d44018c5921163112401c1d72c7a56b23dfc4b91a0119a62f585570bb647d4822848109cd0d6e106855b0ab21a9c336864c858f1efc628415d817e31c40ae8211058e09d41488295240619a49bf83a519d231441ad87bf859232ba334c0bf18e2057416382750bde17b4334834f076a4dfa334c0bf18e20b1c13a9203052219a41ac8caf26fe0c1c40142c782ba02fc63886ad041a156c2ac82c70d0e1efa163c15d017e31c4356820d0ab6156416387bf844a1932163c15d017e31c4191867b18f20e541638caf18b232c463081d7005a1efc3b2906d1896480c15588fe858f31e40ae80bf18e2156410e9203188a318c20c81d7089a5a1454c82c705920d9462983a5189d327e0eb8c7a98f3057405f8c71043a4dfa631c2c918a131161648c4491ff1b546594669858e0b24629415d817e) (ReplayFast.packedGroup 6 0x13bc17984ad00de107c20187410a2f2a04a448b4089df13bc7ff871d07ba48c41ec84030a2e07143c388c5966e171e29994de8a2f2854a448a9289df12b40378a8129122d040c5c403246101be53c818b2b7a01bc561894100de0e549fc89fd127e28540cb84ef0b8e038407d97090a2d13be0378ac3218a21542b7839527f224fc50a871d07ba14d440e84ef24662baa037c93f142a27f438e806f15b20f7c8b8885721c6441c46283dd118e2d4457048c78a5e5bea462c53521ea599c57585791f8901be4fe893f142a2314463883900de2b841ee852f07e6537a49fc93f15ce0f7249fd5a9127e01be4fe81a30e3a23144638403277a4db407981f901c22bacb8983f30a3a01bc57049fd95265e5c4fe906307ba4b1c570852f258e2b841fa916310aa1fbc9808ef305be5d624feca9313fa28522e3c2f50126051428685450a76171c5708f8715d55e5e54983ed1585145e570851715d55d66575960d15494b862ff92e0a38b02dc17391c4ab7b45dc0c555a78c8e0082a56c3c7291548fe0e295a6a2d356f41ac47c78f8e29aa49ec3f307820b8c38e9168903f45cc896418b94f2062c40f893ca4671a3c34a923315c143d629a8769101220a49df92e115c217e491f493d959e583c49e944f152616bc7ed83dd2d1a599a7edd44f15264b1c570852f07fe107c1fe82d9260124f6561893d12830e2456c493d9586513c54985af127a0f7487e90f52ccd24f656185af1fda214c42a87e50ade024c1c28ab5127a1844b1495d905be2a9249ec68f0d2a2b842a291e8903f207c2ff818b14f23f6c592893d17a252b49f78620927b3f6c5928941127a17fc2d794ad0c3a202440787eb21c615bc7f68bb310722f5c34a924b103a2f7c9b683dca95b14d4297851d07ba2f5c89f8bde9fb717fc8a88cdb99b62eca779c0f1241d336e1fe91271012188430d853517ae4b1c1ee4b8385d64ad2478c0d32959207e40f960e91df142c0d5481f83162e0c779944f07fe207c7ed8b0a903f23bc47895d507ba14d4172914f274e202440790e30ade1cdc40e871b0e321a4c34a86910c5e2cdc40f95730d72056405b83cf19b53bce7798b82a95f0b9405b92b49de717fc8e48ef307b948ce29b94aea3930ffcaea4daf8d1e3e225c1d44f0b062c645abd3f1229d24ee5ed8b8283f72f6c5ab418b83f6062c49d8ace927f0e4456c493ba1aa20666d78a928317472440c818b07222f420c5c1fb21aa20648e483910b622cbc0c592331096039c1ee48218a3a460240cd1c903f629e4bac90d5080644b4407856f102a1dcc40587851012438c49f893b0bfe1cdcaea85d50e361c641ee853505ca207436f86930d22206441086b9016e0b740d681daaeb35d64bcad1b516495d66bac91b507fe43dc2f9830706ee184492695f311e65a14119823106aa3f8c8338049008213a2bacd1b5071e2c2ab22c217071a291aa13cf9707b947260fd8a6121aa2f0e512858387fa449c404914d0af6160c41e4bbd819247224aac4d3057d07ee0fd8954870f0e1c561495592aa0e2c1c88bbc92ab29541c48a6a91330ba444c41fb83f62ecc567942714c107ee5e1872514f2184430c92ef12aa10040e781fb232e038424c849f2c8a2bac28e93c723021fbc40488550c3a172439b564581c244b440487eb284e4f1c5e3495588021c940e786110c324bbc50a85ff12a92f6e29a969a92ab07ec8cb80e1093e29f428e895497872f0c5ed9427180b46d458c4bdb95864ba45494bc394aa4ba45124b3b871e2e3a573d1731fa113be2d784ee94f32cec5ed8a79180a2b9cb974b3b94f230142d797591012438cb228b3b21aa3fb45e14ef38a6a5a343104bef816e0f3c0ef45cf87fa449a2e6c5cf0b9929e63a08a7917dd2fee04a8ef294f329e41c48bfb17855e4e42583dc94f30e4453c4bfb8b82066c30586270a1a5becb848bfaaf23024c4225777aeee5e44782829d1b2d5e4614c829b1b895dde6ee8f11052e3eaabbac40301e517362e69272adf316cc34a929ba536148a7e7c0f11f9d15f68b8849b0af906de2e08197036d3186304881089ff018c2c785f709fe5be20b2cc6102ca2832144cd711ca20a2471c575995ce187ab7ac0f9093e5cc2961c1ab0c2a4b0a77ac00926ed38b6b958f6904ee3cfa1a4ce2d06923bd2b77c5570fe24942495c92b2dea09fcb7756f5adea3c0ab9ec6e90e215cc6002800f01b95cae13f828b068a38dab92c5890b161a32b8ac72507715bfe31f8238adeb24ac13c8eeeaddf3cdc13b8f60adb35b64b6fd6df2dd709fc1458e80adbf398413c8e5eadb33994b69ce8504ee3a52b34c4290856140c0d5565b861a4172a86d50d078a0f0c553550d96c20f3c568540b8e4a5ad2984c0a52da541e6a868a5a9eaf5e1c50f4f3b98b2005c003860f269e4fb42dd846e9e5b446cb784e3b961659e45234dafacf2285200ec00b003a0604a4d4dab8032502a65cc3f32cd132de9848cb71b9609ec79f4cb7852209e46d74c338ce208fc104965b1cc640b4420907906f930b6616833b06523d5a616ce3d064a38ea614cc29198230b41428cb6985330cc65c8291185130ce13d82791865367e6cf96d91b5609ec7964dabadb23cec1488daaadb30a4c14a827d1b45002600b800901b95b4e01c80dc9e2f0b2478b56378aae5c9218bc64b0e1a008418b86f0a86f)) (q (ReplayFast.packedGroup 6 0x21542e391a70ede2fa4347911f1fe915f638e857c9683514c8128bf31f162fa24b3c12114d65224597860b16820f741f985c712cd2d06a298547204a2fcc3668be90a323b3240fc12114d6207c5fb4b378a4203ac36f84f302461ad48f749679ffe2fa2277c5330a461f2c277496589fe1682310d71320cd13be2db8071245105861c88a80824304840b086211526513c56784ef14f21d046258aee8c4304843a08aef09de29e42fe85af0c424b24561462182421d0457784ef14f217f429486210b5e1874404942702c204847ed462182422b3c090874115de13bc53c85290bfa16bc30e968b101107be17994b0824307bc0b08121289e13bc53c86050c4214a44b28161024218842778a7903de259c1ee944f25c2203c2b7880921c602e429482e50e6e54bc2ea8b372cee4b7a4b3c1ef02c20484a27862109de29e44b38b190b5e4fc49b34967a3920482310c1ef09de29e430285292d0e18824b2d69b16311ece2e180952ae90dae3478bfa83df0584090944f09de1d045a081ef07ba1dac53c41ef824205843a0944f16822d7c5e481c303de1d0491941ef8e8225940b0808b12ce51dca278b4107f6064c2778a792a52301c07a8fed10a6215c3f287b3217a07bc17a8093028a2ecc29f8c0128ba1a54980871505be0b243798b7706d62e3e17c941496bf04841ff8161289e1d045a084ef14f2107c17a876b07b92cee04c92d8936f4d7c15c493f833206f228bd5910289048628b84ef14f218140b0893f0e822cec5f183dd25c2203c2b788150ee6202c3c2880921c629e405c85290c0a16bc4db92db2f2a077c0ac833b16be2e3c0da806b05de048410e93f901c20674a2f4b3b82c21d045f184ef14f214a40cb85af26ce4bec40483d90fd607f407080fb2c962f7a49fc1610a2e13bc53c8b3b07ba1d04296819722ee24fc5e483ef05ca4c04b848c009677058428b84ef14f2312c3a0819716a245c459d8c0110a621543f287ef0ade474c60380fb03ee17842fa945d2ace5982592c6350d35022e04595c28a2f13bc53c8bc707ba145c592874117c6336eb4696b08a2f13bc53c8bc707ba145c3a08b4122e65ac228bcbc709de145c53c4bc782c21d042778a790c0a2f1c5928be30a5218844048fd319b52f1e3a084ef14f22f1c5a08c4ba2e2215c8838c058b5e4d9a5e3c16109de29e43a091d112ce25941fa871d2956214442a91570ade52645bb82f3285a107c6008b3b28ba104434a96612aca1ad45d4928529da53740b89478978708749db4bb382c213bc53c850d1676170c04a845329464dc42474b3b8a521494600493ba53a1b7a479ce9b1d96206636a8ec88ed70ff4bab41618e82058228bcc4b07b9063642888550bae1fbc8e7416182c22854ad4851721aa058440c8aee82c3145c0b08a8109de29e43028529031a4354b4d8a5483f702e498b418d82c22f0c54041618a2e23cc2778a79031a43543b584ef14f20f74896880921c616c430281fb1276058449bd54b25b507ee2778a7907ba02e4896880f0ade20543b986050a560b9440e812727221a3c0358f8903f51dae86a912d10121fac2009335126e03841c58b3a8a9f527c2a7418d8a2e23cc2008725039e0ed417c84ef14f22ecc1ee80b90a5a1dac5e4818d07f20b947f6885310aa1ecc3b7856f06d6049c40e9391045a01ac3478b7705de095a3b5c4ef14f2145c4798bb307ba14b405c918d042e03845d4816105ca048c3b4876b21c61e14aa591849767100499a90d5126e03845e48c0707f257ba479c517295a44b440490e311e62ecc1ee85b109de29e41ff8bc7030613bc53c83dd083e38ec0b0931b2002036c1578e16978f0ffc183904321ee107c11d81c12f120d52479d4ad225a202487188f317673fb460248f3a95a145c479838f1c7523ce1ff84ef14f218145a786f305ea44b440687e50b6242e438a868f07fe46d44798b37012e391c12c4b3bac962f1a4fec5f10be60ed228bc9fd14c22cec4fe8517159e2984896906327e22eca831c9fd0a2e2b3c530912d101e15bc40a877309de29e42949063080657541ee979516be2074172963aaf2b29e49c883dca0c727f428b8a612f2a2b3a260c0bd098127f628b92ef09de29e43c3d17326cd145e5f187870a2e0fcc831478795de13bc53c89fd0a2e1e1cbcc83dd0a5a45c41f982e510aa469c3b7963b8d1e58ec9c6579985e64fe2bcbd1c72f1b21343c154df81c2592a831ca8115de060c5d4838302c22f242018e2089df1d04a6f84ad00de2bbc2778be32f1a2ea4bcb944f16820ff41ff841f20c60f3c1778b76a0c7107c83182f507b95e5e1c28bc8af1b513c5a0975b25aa2f22bacd78d0e79537e27784ad00de2f8ca6f90d50f0d537e256806f15022bbca56d46516814fe6201841ea4670e145d450f58a325982277c74109de12b403789fca0c73e1c7e7c41d1d5d27f657781c5295a2dda277c74109dd250634a8753889e0b943a944ef895a01bc57784ef128227f27c3c2e51d2927f65e490c50f6e215442b8ba90ade42f44fe962907b927f65e491eb1682065cb848c010d2a14cc40e4941895a01bc277893f07ba4b1c1798c01083e0f642018b412c1a1c746038519089e3f3a49fc2e512ce25948b883f310ae42f45b28b41107224fc60044ef895a01bc27787410f0d24fe29993008f0f2a041c58bc889df) (q (ReplayFast.packedGroup 6 0x24ec35895ff02b21c1c7028e4907960f3417483e31de6287444293c892771ac438386071fde1ad42dc91092bfe05f410b934708de409417183e7071225c452880b90a5a24ea9e4d24d2bfe05f438385b90c0e155c3098fef27923f8c0e990670e1e1174a7a5347839e4f22358c3912a9a1ac41c693471436290c0e19571012e0fa4b5683e110ae291485e95ab1ff555c650d896f16de079c52246b187221ac2ab3d2e5076d1ac6303954d204a0e344b782ed0d625de451e46b1871a181caa68889087238142dc85570c26073c39285f72afe068c2029383240a193435883b6aa9b0e441c68a41268e290ca46c5252df54d1e9a395c1071a0e444b753479ffe5dfca4653318b72181c3f880d718b24cc2826d669268d081e19482068c9f12e432747278e4e4132932c12924c916ae30185aa896700ac2594ad982422b6221fc5bd087d2a76bc88a9ca4df16cc93744c3803e5b12212d443098501b6212806c92bb151c4ae41e78a26079a89dc599227513e630a84f88b6b1854ad0451b8a3616d2aa0c1fd215e040a971d2e32d96044cbc5553d832e45e2a78c38907222872a58d4ef20cd52b6074953ca4eb3f2c21d43818e1e49d20dfc1cf0c0e16e43098557060e068c20296a1037e1c9caeb41bf837e1c3c1c0513d83a6128c89e549987120e3457f546b87120e344dd542798a254624add09712b5500e1c8838d14354f2639285570c261c1c8c393c7a0ae50f2384c7092b254f0e18692168fb7144c24d873d0fb612ea9dbcc510d354d7e2a1935ea6e3181c2ab8613086a580c2a191bb1f965b929afd0ad2c5a46ea81ec17329e12f863928be120794a860cb92a0a64318543879638a637147c6785317858239e2477c429085623ba94ec7072a0d49567ec9186a4670bc4b0f41bfa02e06fc3265229a87a15042a485470ebe11bc89a86310c664952868c3e721a147be1f68b90887f05e421f47c587624c841db441b88b240821f1c3e30f8a106a5b5d01716d538ee53187b714911f163e187c521c61e1471d50f7832e43a430b81cf0e4a43dcb7085f72b4e12aa8e7c04b092147162c681f69c2f29cc3134c61832e318470b519383360c1ca3b8bd7046e500c8338085254531860cb91928f93127c63086c30a72340c2c780d301961f2428251b58a4e5d8a8d6c6cd1d41466e3618bc6a3272f5c10e8a9d108a21643618085267612dc15e4c0198020d5a11bc26704ca1934010870f046d45a6382954ca24f05dc1138354895f12bc0ef5111817a27ea887c29b1af943fe1f390fea1ef03ec4be50dd9392275c3db89e29feb07141e0871d07be3fd4881506f80d62112831c5d5230940f69028fd8a063034494342d38fe6010400b80d6840b08141695007811a4b62800c0b52e313fd60ac91689fb751445bc407f833201fc0de4f8b8c224442779c3e92785385e0428e169c77468c86e4e17a36e00824eac9d52e391efe30487be9b330f348e283ca99571484893906e980f0874a0a8c01a35a0d525fdd1a30e6d2f8e2a3959e97c3069442090672b5d2f7e17183e727852f0e2e08bc29037169c40d43cd879a0f2a5ebc1772e3d2f5628c8ef297a3402c97b4bc98c122f1e29c91fc97671bcc4914b779c3e3ac42b08eba96bf07cc3514b418b263f2a59fc9991612470458346cf8d9e4f94abc4b198992135c2fb46cb8c7a1b2a585ccab03692a0681e833694fb03ac29082d7024a1b84116806b2a8129ce2f081f694c303ac9e34a558aa23a6a4f9cbd517b22f5428c8be08d97190c36548c581f6401a42cc9b10f9303fc01047c787ca1f2220ac58518c1063624d85130c0a07148b8871d0319058607593c880df0584090806f0f8e170420a885913e60f7446296ab01c2295443d8a790ed23f7a52ac5c10c26065ca8f81212d561b34b808c8f0372182c6cc8627153a5bdc60d840893e7216446285c12f2123161c48b1890b3070c425885907b910560b087c70b8201bc09084152b960f7452a88c510f629e429680b905da211403581270ed327cc3b448c587ba066c2e083e7118a0e3429e8453161655c40bb809910f651aa52ac4152b960f74176819b0b821b3452a90d51d424b740de824d1da61a54bbc8bd694ab0f741768105167e0f9c4628521238203ac53c85431c2110564258a5507ba443c20a85c12eae21ec53c4a5587ba0794366810501ce37c2523c0f700d11f1e09087428ea707141e081de80df0584090806f0b82182c3e383dd0ea629e43b58b2f148e1cf42e3885517d21fbc5b790e517e5291e1ec83f321662f42512c1c3103f0ff4bac47c78b824f2c8128a790c4e2fa42a0925b17e501be090816117ee01bc2d793671012438c2c18b2f22e21cf45e883d923351d4e3048fff0c4e2fa428685390d2a1d4c5f94161903e0e240b0881f1682295449e8a610f8e591451247c78c16070c1f4838d148e0c1c9c982e32d5a44ac429885510ae0f343f2856f217a20f4b8e87970af60f7453e95d92cd61a3c34a919314e5058640f8389103e05843e38b4114aa2a042948b5f07ba02e486a903114492d7eb2296a714491f1e0908b4115021f1c5304b418722207a0b0c81f00de05824b3c2e52381207e0908a6b2bc2207c0908a6b21aa5194597481f82422f4440f860b02422f440e28a6b29122cbc4b38a790c0a2d041ee852d0afa2fcc8b883f305ca) (ReplayFast.packedGroup 6 0x1704313850d204a0e24098838d08260f9c171930117162c1442783cc887710ec1e08413026217041c4875303ce01bc2d48769109e180c3fb8099043a0f9cb5682e310a22154805876f0f5a15bc603830713362c5453e8fdf162e03847fd484f8e4a23ac474888d16251fde39285c10826392436187050dfe479444287f70de6301c2b183072db610b4427488591d2464c58947698ed22212446c307249a45a48c9488587ce0b8cbbf93010a4a268a3b4c6951c921bcca2c87148ea70f042e081e700de180c2d481310c160e3446a88d1293226641f396ad2efe24b44288b0520160264ab981590ace1594379842d1fde48bc3b443e3861e50521e0c38d0262079c03783e3182e180c1c88a1f0782071438e944d07be5de442882d905d21e148ab83cb0ea60e8410e89f887c710ec1f181e700de180c2d4813129e20c1c60387f78fee5ab23b4c6bd1fb21a64b6e443b87960f9cb5690b711310f8ea01813187c61704bc8813103ce0f8c03785c1032e1da44468603110a513421d8850910b5c244ed476985da5de409883e30c1617043138197071a22340dc884502b200ec3b48171013224d44998c6111091da6b848b8882630f8c30585c10c4e25f409883e321aa17043b4888d0712211404c89ce911b0f8c30587c98b825e123b4c3e312fa038430585c10c4e1434176884500d61da409243e38722250430583e3204a1f2449e8a5a8f9343541c48a4e87c70f8c0f3806f0c06182c1c682e307ce24ecbbc8973147a24b4b5688550ede1eb42b7821d14fa515c52f43e3839e1c943e48405231a03841f394a707c51f261c482e3039e182c3c687251282079c03786030b52293c4b883e72afe2234b56892d043a214442a900b0ede1eb42b78c0714fa0c3452987c914a24ecc29692ce9b3314643ed494187222504a298d99127a5dbc52f4d999282514c86a83892ede294a4a0c39112811f6e34a87da925b0f2c6cc892d0baa43ac3e149419282118449d49419de6085cbbf89409de70e441c6977f12dd306e91b974f036d2f7e1c4964c973f0f64b524b8f97fa541a5c5d6ad216e4342427c5c10132150c4274b818a3255124a0c38912e112fe251928c88771e148ee910285c314844a041e78826079c8a284bf071a0b8421d884b11b31f1c4de443b85c20e3425f81e7228a181c5c08b8b038a10ec81289c30c0a40cc5b7850d0afa271221dc1e7228a0e3417088d9206614345c7945308752e3e0f3914505c20e34819850d097e2e045c581c5171e18142be96fb173d2e3eb7d8b9c971716e430389bd17164094a9c8b8924b62e325c0d145279640cc7ff850d08775bec4e042e1af06042c1c684bf03ce451430382ed2ef22c048198b81171602e421d945705c22e3221dc197228a16e430385570c262e243588695136210eca138d849703150cbbf8b8896ff572c5894b09a4b62c8a3f3d2751af91ac62a69032897f079c8a285b90c0e155c3098725097e1ac49c1819b207a1f9c5849025087248141c6886510ce266432693710386270cab9809916fa271429e84a52ab24a9480986a11fdd2df61f4873d22d6215c2c090bd03d12c263f381e70d6212fc8a28413071a236442589c110ca219c58489c5167e51f44e14b3f8b72066c2ab932127061c943038613087e14e4408849f1fc6419c27084e72aee2bec724873e96130e340f391450fce12fc46c81c307c123662dc8999160a4f2ca9c87898f122c1a3f3d783071a0bb408581e70d6240f425f91450fce2c1c29688d901320f9c59f9543234d23660f39145097e0e34358903d0fce2c1c29696fb16091f9e8a288d511a21c949b8977f16091f6e37088290fd6438c92546b183ce451420986b1109651ac358838d03ce451457c838917021f6c3b58b7e8fb7451448689090e4a181c2ab881103a24dc4bbf8b7c8f13496c58446b183ce4514a4c84bf8e4a079c2dc86070aae184c46c8197039e4354859897d291e17dc81984f9015a0dd4a698c1b09550f8e17191992d590dd62ab863b0c8e190c38885a100c611f4af24373a3b249520f3c39107c61ac4aff81590c0e16e438391090aae184c5ef84bf1de6079c3c4838906e60f040e2871d289a0f7c4289157171e0e7a1b9ca4b043a025c1789415049e09641ba837308f11e260be8707221240ec23791870e2e45a417c878907820714a2683df28cd1e2652e948d14b5079e35895ff07c612fc5ef817d0c0e16e43839109206644d49a38b6f03ce0f04b5141e7943e29744b981e714bd12fe5ef83e30d6257fc0be87071c0a16e430384bf28a6409481d90330c7248a407982d907b25de452e8a5f24f6296a25fcbdf07c6181c2dc86b10e0e442421695ff02b21f6c1e583cd05d202ecbbc81d914ba25cc3c486b70a5a1f9c25f47db87c6181c2dc86b10e0e4424aff8e050aae184c9a384390fb6461c35e83892792068c92692052a1e19329e4ca4b242625c23edc4390e0e155c39087db03464814a8791d8a68f0f8c49d4ef387960f341748ef32ef2287a5efc6b10e0e444c1f195c112770f9c171977912e6171c52d47dba73a50521f1c6070b721ac438391091fde57fc0be81591c0a155c30983e308de1f6c926830727ae08245f08885879a2f7a3edc6b12bfe05f438386071fde16e488483e308de24ec35a842d071253c452883e90c0a1f6ca2b8a5287c7)))) (q (q (ReplayFast.packedGroup 6 0x10e4702860b0d8642b488989252abe45fa492c4350a86493a48ec5b910f515f6289857c8ff3127cb8647dba02e559a35cc005043e401a239c3f30b8d0ece0a6934e86cf1b3475c43158e1a0c548f8406d8ade207202ac05508e61ae40368afd04be2c3417e8b2719721c748b8885110a6455c3f283b306561fda17ec3ff2461097e5868205870a2c6a036d44f032e1f6c090860300da100cb5084c31072062c5a585d916e101b63ed8197289e04842d486030aaa1fe45c8891d263e2e148b881c50e3a214442991572016175c3f2820507420e7c12f82fd2e122e8434a85c70e2a27241b386f7250a1d3c0ac92f700d91fe68d083850fea21345da47db832e513c2de87db08064cccb498c3c85f72d840e282fa8fb716f40cb944f0fb64c7c94090dd0b8e5c245d047db832e513c3fc87db0f6e23a6b848bc08fb7513c3ed47f98fb61c748b883f310a2214c8ab87e506560eca3edc38517691ae602a87428cfb1454075946288e701545138473147117361bc812088e711cc4748a6301da29b420183f31f321b349b694c905de3d72239c0ed14da292420084730242060c0b495d305de532471e447388021c940e783b50c1e44c4879932f0b1a4f149a8405580aa24b2089c6950b6614cc8a98523089e1f6c3e5811308e512ae5dd8b6f176d0dd6255844f0b9901563a0860b079603b402a8b0306ea2c740e2871d07e645c442888530f0a455c80587e5073e4684597832b165240944cf80ed238e4d7c59543758e8203b41ba8b2f02d246843fa87fd21c61e2c5fd437581da1d0447288e70b82182c313850d06ea2cb45b785411652267c2d986950b8e20741fc882d16221f940cd9383290a1c547ec973286eb170427686cd19da12ac594959706ea267a255c6950a46113c954437589da03ac0f0c1050d9a382a02ac3cb06ea078403787410c1603b402a867d07e645c4428900b23422e5ca298b6f095519f630180ed170e19f42ecc1690df21a548ae40558b82189c076805507e645c40c68851201646845ca93cb0a8612ae4df85c7172501560768b8723420e143fc8bab0a4601520f0c3cb06ea1d0425581970c16523c2e0874101da176402a867d038a45c442887850d722dbc43d8be529f218140ac81e128a602e44f246b9a5ba2f9a33ecbcf16de2f2a02ac5c10c4e14340768055279640945e5818d17c901561b080ed0cfa071438e83f322e20634428885522ae1eb42b7820500aa27947ff89e680ab0b940758fc5103a32ac16b80550d261ae4a20822e8cfb4b745e545d9832e523c2e086270a1a11842ec867d28a621ec4d894f902e624941f993010b8e431c438937b10892496a298197126224bc4ec8859173e171a33ec1ab179e25341f994450b8e27a22ecc6950b66148c22787cb20de11ca255c1970b82184c204951f124a5bda1e6c3f31d810dd62e0860b0c4e1d0430980ed0e4a42cc0e7897d09fa0dd403780e107b21434076873d19de214442a85f709f2402c3f78499234213cc5cb4375a1661704305862712fa13f407083d921aa073c39285d90a1a065c3a086130aae523cb1b84f9093202b41ba84ab29a639242a183cd0dfa19f44998be7248e1cf2499c6951f5924b6076892d0e822882496c74101da28fc4968a590e3a0fcc8b8885110a6455c80587e507664684535832b14ca2dbcacb8fff14d225d453380eb0ae50cae2d9869506561c52496c0ed21aa563a492c0ed125e24943db891491d702e44df48e99c76295a2b9c5732c952366387895891330c1c92691872e5a16ec5f0488d908252d2442c21d171d213e901814087c71bfc1f1483dabd217da3fbd2dd16711f1e0d580fb285d0bee5ac8b4b05f62d823c4c1710612485a3b4c37900dd1d4e13a827704f639945a38d7c8e3f1c4c7b14563816e444225fc0db0c1a1cfa1f0c46f057d0f360cb86170aae16f4306896484c3001c25f42058e3e09841d041e7a22e411a0c7d5b514c504c6308919681db5c8c2098131109603b2077ca4f085e2942076c13101da0fa40f387690722070c3e396ad05c60f844b9885510ae277c2b790bd221603843a989db0d2a5beca9786dd0a1a277435a843b2ca503b6098878903ce1da41ee838907d20e4430185a903865ab417183e122562144429885510ae0f3480587e50f5a15bc85e910b107a038407780ed031e08142b18745860e301a2b1c97113a2274ca978753139d081630185a9095a392437985670ac61c540b384230ca61a4434a84310f9a1e8c3a2820304091e263b48131071a23643b4838d0262070c1f4839112de1e244e18b7d138a5ab4171885510ae15bc85e952f2216270407087528f131da41c6813103ce0f7430185a903861e241e583cd05d244a23c4c3dd0c161b0c72486f32d5a0f8442889c5201614e424f92570ac51da6bc181308ea702647fd443bade61efa1e0c6650f7d04c609883c10b8210ec3058769204a4f2c31385410f12513442987e510a2455c3c2838d02161d4c0f3806f0c0616a41c48b7f0d2a1c543798ff48f132c7c5848b208ed310ec0988769127a26723b4c38d0262079c037843b07121da41e086030b520bb4bbc8b0f07ce5ab4bbf892d10a2215458f821d20161dbc3d6856f013255cc53e81591646159421695588ed32c0490989988ea717043138999204a4f2c2a08789160910ee21d860b0782) (q (ReplayFast.packedGroup 6 0x1d3e3a181b78e8206da0efc6b7016e371a0dbc055036e077c3a7478182d2508a3a7c84b0fce09d419ac0db1af9077e19a81c300de180c07689410f0202dc3a781de866b570419a465f8a662e4a19ac5b9126a0cd21b3c1c31fa607843c185c917dd0cd6076897505d6197a0dbc05501da0cd42e0893d0c16189c037850d036e0d9c5818b2b02d216a437c80bd286e1adc756436780aa0cd40db893d0b82182c31389c70a820d9a4e3c06f04ea036c3f389c716de27424e3c27501b61f9c0768c1b1b822594b4b86f91b960bdc9838de492cb2e542178b928fcf03b44b241b78c16170449e86270a1a09d407693cb1ffe21ec3f38197138e4c449c39377036d27463668dc8938f4f2c2e0887b01da182c313850d1ffe24cc05b827505d60bdc6d84965816e02f44f3493d8b8209d407685570c0e40cc286895b127a4f2ca1895392b2e1f9c0cb90e9291e1b3406e961102e643dcad689599e1237241408f3c927b24f413a80db0b82256c30382f70f63363c76d95e30f6124f62e08935a066143413a80ed1ffe21ec49982eb05ee1b347b3493393d20dd44f247e7965a0dd4594433581da288451f833514d646841c287f5149a438c86a917114b10cd630580ed2066143419a94532b8240945348a6714ca126ca92433581da16e413a95490c1628fc4ba873f016e0bac6c98db10cbe299c35b8dc70e5e578ca0c93511b960cd46c8465f9ffe21ec32f8a648ed31a8c362473f8b72182c3099311097e1cac659465f9b3229a2255d28101260bd4ae3432b85ea363a17dc60f04ea35f475d8c7d0e561cfa0c4c4a3287d03a60cb915880ab0154a32832b01d201540c48b4b147212ac5b082fb2956066c428900b234204842de90df250226e2255c92d16960e7e1c28b5883130cac0748055031204841cf876714922e44a55885110a6215442b900b0f961fbc85e8b65139250b45d083f597aa2e9cb068ba50743197c97b439f865601540748189024224b43b387e683d30e1452b4189865603a402a81e9073e16f40c483a1172252ac42b90bd16ca51844e443a1831216f4a3081c309561c741fa94ab2d16201cadd88510f061da419491570c0a07641d080b504b60bbc74a82bb021e1b0c4fd44ab93c60bbc7c34189a9f616f4a748385176a5a2cadd9191100e0bbc3c1832903123a540ec9281021e43721cfca630e3a070c1fa94ab10a2455c1d0825b073e29243c287690652181417781d9200229ea0f4c32b00aa03a4255892d03d1247629b848e90eb02b4b1b47e9816a5cd20f4c5bd03d21f9e96a8b8483d3070c1fe83850e7a0bbc42b8e95217a0b9463381e88fbf0bcc49244ab865603a402a92d5125a295a195c74301d301543a080e883c30fec8be40e9879612ac07687e701d207843c0832b0ece5e4a3c0c84b137d0cae19581c301da212c4ec89e729561c741fa860510a2455c1cf8769a95621443c2832928350cae2ab819b0b82184c0e180ed27961b0c8f2887113b252ac38e83f510a2214c8ab87e5073e0cac48e89e483c3182c0e180ed03c225045c38b992d16180c93c878303be2e5c8e380b523362e520f0c5c1038603b40f08b872d1649e43c18b97238e21ec5ca41e18f0207843ef87e883c3066c0f08769290a03b421c853d296a21d4386876b12922f343268807094a54ea3f4c1c301da2f9449e8bca8fbf03b42d986952aca1dac5e647818b821e0443d80ed179e595cb4595bb10761e0c195935f17cd1e060e180ed21da49e43ef8781138e15ec3f7883b0f0621549af87371796468c34a83430e291da60e180ed179e24f45f641e181da1fa493c8bcc81d3170407681e1109626fc3b58b9510f603a45cb41e18796070c0f087691266066c305948f0b82189c9c180ed0e4a184c425887110e6279c49d92dd13ca153434a94851fb24edc39a8dc51f56487c25c8f9e92671c9407693cb0d86479472488710de624cc4f285b30d2a1c543f28523167e27a20f0c1c303c2275403741e182161c940cd85c10c16184c076862703c224ec6be80b9126a2dbca428be5276e563249dc55724e924d608592dd0a99078643d836681d3042c0f280e903c11f9e0768a3f0fce212c4ba47e7838603b41bc8a6b0fce29641fa92792d1656ec534883b16de0cac53247e7a06616e42ab810b0c16184c0768725126a1f9c53349359c92150c29c86f314ca5be453444ab8c16070c07684ab16f60fec42589bf1e3a3f4c8be8b950f06172436181df228602d45e38b968957250449a80ed095613bc1fd81e52c4512ae2e0860b01da256449d92d517721fa4255493b9ffe24ea4acc4610d2a3ad4628869b0cf63ae24a0c76700dd24f693091c6927703b496a8bb6926b03b4ac7491d8872247449947e781721f9a499d37102e642b2496c3ff07fa3aba492c3ff083d1d3e7cb878289df212c4e6405580aa13bc3a0892d161a1d3c5a5491da40a47623a7c18b07162e12277c05501da11344968b9b1606182c2779453204a2e5c5c985b7089e1a5428c85230f961b34b5c8c8d0e9d13be07684ef1732058c30181a9030624744928b87038a5e340ee49258c16184c39281cf231a31742fb8e530a021b3248ec0ed2aa113be07689bf12662e1c0e2838b16f613bcbcb8b9489df068c2dc85570c2603b40d4891d172e13bc5c99205124924ce07690d52aa124b61c78054924b) (ReplayFast.packedGroup 6 0x77e1f98ac683b341c482d41b79ad636042b08d8a8313212c58e40e98b824ada033d4110b72181ca7b405580ce06a402a80ed01d206241028b9b036e07645d4818302c60bd413841d98e5e1cb439980ed173609d40ec876704ea03b45cd81d92a121ccc1448b3305ea077c2dd8ba12a6e1a546d0428984ea0764a8485570e5a1ccc35d82f51db6501451b41d98e5e1cb4399827529865bc49f69115212e161c2dd8ba10d2a0bd476d8da12686155c0ec41b783520cac5d4818302c6394435b8ba50c2206dc05a80cf05121bcc261428982c6180c48f8921286620c439c8b0d07b203ca0dbc275036e0a2484b90e109d10cae0768b9b0352183c1958c5906ce130c0d4827522360104b578c5901da2e6c98382f50b910d9e17a843e8657183c2db827506560d9c5d286b71ca21da49f691150b762e84ba186951f551da6675860f0aae1cac9288039035a35521b3c5b70656183c13a90ad17420d9c261cfef0f210d9e34a80cf0c1e155c2db891f12421bcc39587150fca148c5d3853b2dea1e2c4088bbd1722072ca448b0c865703b45cd832b0ed22e92195c60f04ea42b45d086950656425c9f68d0d0de64a6c5d34205835209d43b6818306ce130c102476d81da1d04305861304ea1db4396872f211e2e640b18c5d1caa1e042258e4b0f062e54928896500721524aac8e4d0a262e5a3c1c0ed0a8e39341388135204a34a42338b928f03058c305827501da35c405e8b950a8e1aec72687811c7a1b64146827b1c9e38c471c8e530496213a3c0c16318ba09d43c08e39050238c412487131c9d1e063098a368edb03b43a08915122e182c309876d1732180c0b18c5d1ca21adc5ca85471c9a1b4c8ae8e4f1ca61bcc33d87dd0e6a476480d86651a191db6305861304ea16e4847872b040a5704b77420584ea256c3a080ed1b1e0b641028b950ed302f439fc6b71b8d08163a0860b0a8e2f1c8dd8b971b322e4a0c4c0e900ce06a402a8275040a272405b8d7d01b618440c482eb0b6e02dc0768b9b1c3e058c09090ad174201c434a8533024e34143b642058352081439f8182840b03b43a081a90e7e08145cc473f81da1d044df80b704ea1cfc6be46af84ea3fbc39a86af2c551d9e796804109ba133cb5794c52f1d1d3e0bf96af29b5173606c8eb68b9309d464b962b2c824074b1b45638e5e39ca261d5c1223512ae1468e64887f09d46cf8d8f203a59fa1bcceb7221e39921b3c5b90aae182c309872d0e5e578ca1e8cb3029e415c3b443358e82557217dc0392ea109c616f8e3c840b058c70f41e9946e21da0dbce311ca20a6c6b8418fa8ca2c0a0c4cc5924a503a61c7806780aa06dc033879101d21d3c8e481b700ce03a43a78a49289e1c945868b8507f6070c48f892100aa4a1404982f502b21cf416f88511ece32fc3c286cd26ea548c5d280410c221e2a033c0e90e9e063c0c4805504ea019c9639461250a024c17a85bd02423bf4a0f826b0466078c983950903c1078e12c95372c55019e0c7818901d21d3c02a8275250a0bd48828067260e5424b1e8fc902423bf413881e18df25972033c2f5083e024c5ad928503c2093c12c833102421a042b5855700cd063e0c481b7031e01520c4c0e90e9e06dc02a91c904ea07a40c4963d0242513c8d083850fea173c58d4189831204840f0c1690c061be48ae868f01260bd412c41df84ea1ec20ecc6bb146d06262de84aa81d303a43a781b700aa06240ec892d0f210766074874f03b20784090860f03bd07860e1967c83bf015419a827506f20cd42de805503b20bec3798e7283b30cd40c4874f01d206dc02a827503b256d40f141d98ac602dc0e185cd07fe184443f887d016a066c13a85bd06f24e0c951841f25ba236412689f51fc61a54bbb418981d2070c0db8055031227245c280b703c23f4c2e490c0831303a40e183350e9e06dc02a81df03124374a748367176a1c74a55968b10a21e0c8ab92cd03b1062639281df031209d43b382eb024216f410283fd1f9d081666084bf1b61077e05b8189870a275a074c3350e9e06dc02a82750312036c2b1820501d22cf44d4852d1b864b742a940e98336158c13a80db289e100c0fe8b6301d24e046d140e9a1e6070420196a104ea036c0ef887f13f603a4a1b85bd0241077e20190f303825a840ef80e90b7a1e0409041df84ea18dc322895f0d8a077a0c4c3350e9e06dc102818910fa272443f89a901d220e42de89f502421a54301964e83131d3c19a8205036e01542618b0d0ffa184439281890242180c0b486f922ba1a543fb418987fe107c47b88f50336155c2de843f207a4a8c120808506fe008483381888ffb56d459344c3833609d4a27840321e64ccc0fe95112ebe5a840e08b630ffa048426180e91072535c18f86350d361e045d0869527023ce23c0c603016e1e023fec40303361f9e2de9692840b0cd43a781b700aa1f9c0db8205066a1d3c0db8055070a513cada8bb48fcf2c34a278791ab6a2e421bcc5bd212e1e4433c4335836e015413a897f016e0cd40db8a490e9e01543f3897f038602dc1bc81210aae18340c782750e4a31f46be8fcb270a4b4477f47e7836e289c02a81b712fe02dc524874f0fce5aec09047e7836e18443a78055031e1c94200932f2262436c2c686fd269d1e2e29d849f2bda204239cc7f50ffa438c3c593190e71))) (q (ReplayFast.packedGroup 6 0x1c6c38b85d522e2246416f82e5135d2466896880f0ade202c805878523be246429a93a70d6a461c09081630b565c9c8c280b718c52466896880f0ade477c926886f135e276c4bd93a728f61ad44ee9187123250724bdc86f0a3a14a44ef89dd0c223f8c4174977a25a2024871873d07b2575248ccbb302411de63bc89770bfe24648bb85af043a25ec1728b5712e125ee177897b0c3a4bec40a880f07f21dcc2b78fc512e125ee30b851d0a6a4dcc4bd897112e6184424f83f90802073c3928cc30bed24662ff8a31123225b2518c71d07e645c49da8857220e16bc4b193670a1a1474b148a7714de03ecafb49778ef25e6410b917712e614d49708815101e1dcc2b782ef043a22561728fc48ef31de416c82df1f924fe451847798ef217fc5188fa70c2e17fc44a8401039e1c941db90e12c6e4bbc4bb853525c218b4b4d880f01c215bc921947b0b265124528497792e20fe497d850d0a3a14bc9b98b7f12f6579c4bb4a318bfe24644b6955b0e3a0fcc9da896305ea28c4286851d012e4a2451a496d949616bc1fc92fb0a3a14a42978a5f14ba44fc52d4779842e17fc3bc889512da47ec51648958bfe556c69280b70a6a4b849d392b5101e1adc07080eb0ade297452f91df1fee296a3bcc4030bfe1f1c9fc93bd26da04cc36687792ab60fcc51a851d1f651de69de80e126da297c43c8895024106860d083b5076e0c3413287790076008402b81f48ef30874a83815d0de64b9c38a80390ef13f26172896c8343100410e82ef25b241940d04fc58dc21b7c34786b504b2599415f4fa792da2f6c51541a18342490a7cfc5350a5e276a7c3c923024118b62ff80b70a6a18b2692d55b12e50da675783691cf12db628e8fa896d3127c29d80f9102207340e58d25004120be24f85371fee20bc8fe40918b860242220c44127d91ffe06c8ebe88c70e2c5db41af8aaa058c2d587ff08c606ba16dc25d0e3a0f6c16d917110a221548ab87ad16da0b540e08b689f0b127c29d95b701f22ef27b6ce8116c65024b9a4953919203b44a94e2f977e03b45624895912a100c9b6977521e2297cb96931d14b502360468e2e9ebb065c9c39253036927860d5810300c22782796c2751e593cde59880ed15292786b5089e106fd3cd6b438fd49e5b56b406c4f1da1d21f1c8ad4e418806022cb2847598eb228426f4ce411eda15847bf4827841a12744134ba38a3a4bc25cec53300e21f943e5877d24de472a583d4330241290e1728de88a372e7458389c31486146c5d14f198c624c2a3fdd6a715a502460cd8177012112f63fd85d3097905ae013816a82cb157c076816302c93c5e0389556839307245634f05a4d24882779c05d20413aeeaad89d8965f0e2c4e649498a1a0dd245fc94901da22fa549cb2f01da2a4a756c0ed15113a8e4ec80ed13113a764cf80ed13013a5e59480ed151939564f280ed1319394e2d9918a9c9f05640744e4b85d602dc6bd4e3b871e2e526f9c52d0a662f921c1cb9507062ee26f4ce9d1d45379641486dc9bb7212c510451b8d2a146a6e3c1c31639370e0d68d2c9b63284c1c78ab29b430e3c5574d938c664d02699ce971afe04646994d91871e2c0a446d4a31119362e2a396c09ad717049514d5581da586a6a9c38b157d1b8e41686e29aa317044224d4f80de2b623e1cf970f8643fa682cd051ad2046c7084d05822a04346ed479189b21e423c0c7811a09351635090989a7f05d482c4d1d9bf60a046f94ced99da3472094c1292dc510ce75884331cc9343679a8e390ac23cfa18cc153063134167d28d5108d23e7267cd1d90de23f62261cbf9098533b66a282811a7d20e6353883899d7003c96b426d87fe09b2146cc99197e0a346184cc1856a028492c4cb38ea63a124adc95b197d32ae6b88dc10ac2372a646cdbf1fc6036a633cf051b8a0a0479c4c5daea635f249ec93d1ecd211e4238d3098a30014b9d4c1b84ea09ba083c435020d10f6021931102fe10f260bc0a505524b42603c38b14912ffe79b939b1b852fee15792d0908f35f40868de880b3016442349c7938e3c625f0c27501a92f562f0977a804b014c0124bc79a6235f408d8eb296ff438436690a524062dfa5d4c5df20a92e7e2ef926c82cb059451f4b8f8bc24a525c5c551296e154a5bfc6850a092df60ff9092968f14cc9ee431ba73e0c6a3c0cb471f3e11ac6a7409f813e1e025a3c46508ce354a59fcb3f1f5529b65368fa6967f3c141418f3896133e9c781829b1b8529b679b82831e0527e6356901f294609ca4f7d04719f241124eac3851309274e13a826c86673e1478183331c9907fe30b973683eb486c0ff4109815607d408449c7938e37ec1608df6938f0b1478b468784a21a1ca66496590820df2012c02500ed256e05f8c30928333cc670856118b924f679e82c51c1524d65b1908b2b4a073c82d492d88c2111a48bc10b020105ae0d6816a8fa30a043e8484f8d420a9c41cc8050e4a28da418c6ad0f611ff63e8930d27a51f4601790748f630a94965479182720acc06d47838902411a3b6c5350ed91e0601887d108611db6294852f13dd1da633592768ecf0b944cf473981d62b5a0efc3e703bd172617282e31315130e8048bff0a4a300a1b3c52513f50cae19580e701e227a2195c99f01d62cb2144c695151909c6353907101be09ca102d0a30bed) (q (ReplayFast.packedGroup 6 0x8d40fb95370fb90ed610786410c8e0ed44344649a522138227ac0030bfe024c5a8808b0f8e065c8749179024216940da815902e20bd4a2184f500425b8407b82352e6a0514286861d1016402c97686f30fba54dc26c8f8901b9125e0fb946f092d13d68ce8589032e43a40da8a4722491106432886d0f6e21a2214c86b0f6e21ba210c71d27690f3643c89de876b1b243c9415b8006056c191896d063f065c201944f26661f9c61e415b8006065c20181fd01c243c499996a121e6513c2ff815b187a01841da831f22f6523c9e0842110b607ea18fc5ff0006056c1da8403032e07f407090f3038204842d28fd510161e14805831f02b2076c2b2841f08460bbc05b88f903f50c7e0cb8403289e4ccc85796a10372535c18f86491a110ed6098944f2e5e26f20adc6190006065ca278131080607f407090f3038242bc99996a10bfe45149fc83bb02420b640ad83b51faa05644f0880b102a205c42c87850ee61bcc31f864503b61f7436480b72cd21434092806b201e154c361896311f50eee0cb840327f205dc0ad43b5826243cc2f98197080642bc0fe93332d42513c4f088590c7e10a432286c90a0614344b1886e82b74a5ca5081b48263100c99996a1289e065c5a88e411e3a1de4baf81bd036a011c17a94d704b22c9418f40038c321d0c1dd838f07760e2c0018401039e1c941db83cd04ca0ed41dd912d101e15bc40a87732be6056c098890d120e242c0fd82ef112a038410f81f4879b0ed41dd912d102a1dcc1c5813102b6000c2008b430a6a2a4c27a43b5877644b440490e302b60f340988fed1375000e1dd838f0bfe04c41dd85b102b60f3400189bb229626f218acb4322962d120adc3bb071e056a0eecfe7063d056e86a81dd077604c4001d12d101e15bc40587851012438c29a8315000645c4489890f1125000e18a8535225a203c2b7880921c6056c1729171103a244c48786910d261cdc0fd84f10e361c64071800317590c5629a912d101e15bc40a877310161e142ff923f016e0bac27a8b5701c203ac5c4947b2be107761dd912d10161e1440490e30346100c1e681310c2e17fc432886711b2222c0e78725231a0c541da83b701c20c4c05590a51042271439b80ff0baa209c22081dd03b602d444b82ef1fb258fa44bc9ab21c2412414e963703063972220c725076e05640b181212c6e11043ed90e091271cdc83184f0911f10d4229891c911745c44de48498aae33f21ddc893112e212420081cf0e4a0edc09886170bfe4b8429a88091016203c871900b0ade25bc8d081212c6e438413a969b111e222c39b84f10baa02e41dd833b25bd25beb4d8a3a9127225c1e68131112625ba44bd0d5109107ee8a7880f0ade20543b9880921c614d417284f503f613c2449c38512e121268bb8a411092292c1e689730bfe2f6a424c849079a453c407856f102a1dcc40587851012438c2d781a30806224c44b89730bfe14d4529954b148a0cec96d84f1903a0b94349869109e21cda522d14f10161e142ff83bb03ba29740ac8a45215a296a529cbef24ce13d2522c34321712906424896da01a0482424c13122ee28f23a3c5ff0b4a45d22cfc49919e90f36b078131079a167c3a3838f166d167e09883cd0b3e1d1e0e78401265e3e0c8b395d31481167e09883cd0f8e17fc52280fb12da45c40e283f30e3a21449da87472232114ca5195310bba17ac24c85f3094a175c0fb86c90aaa16342cf86410cf604840ff884923fd291609883cd0bfe29144b687b716f2294a1e6c13121aa4ef49b680e1079a44b440490e3104245c41c78b8c879b4db436693bd01c24db486a81310bfe29141e683c51766297a1e6d36d277a43542018b6d2f320f345164b6d85be556c52f8f6702662db25d9c51d19e1291651e8a4516f314744b14b37a25a20248718fed22e22de23c9c3f90f263e32520d76d1f0528a65148a2d079e28f2514c3c5078e28a23a3ca41149e1edc52d407985ca07ec59b80e501c61d1c03c43e1a08e0f82098c1312c1d2ebe4029186975b3f349c78b3696af31149c795b8968f03ac28f85ff295d2cde295938c9527038499a41318c3204c253bd57f2aa529be0858b4694c304b4660410980be04220d2c1a52b0928d6b7a8c5088831c0c2204a3182422a4a4eed1452c791da626e876893975e446304237841a08da4bdc2e5166d25deb6492408fdb1fb40bf4919803244f2476c01721051df62f088ec8b2b5ad481c41b3807606ca18bc649062d13fe2ca84fe8ef3100cb2840c5818a47d2316c4b918c509c637987071f0d06be896880d0efa1f2c405900b101216c429786952d7206ba0d0c22706be010415b41318ef225dc0984187a9ba0adc3968270826344b4407856f102a1dcc40687e51012438c2d891711fda1cdc39e85d50ba21c5c1ec891902620bbc10e889510d6272c43481cf034104c6896880b20161e1430b862d039e0edc8709637024216acb938187085a25ec09891ae92f702d416f9389053a33d428693a68c5b44b4407856f102a1dcc40487eb0b62272c5a682e50a6a2984316939105ba2ec40708baf1fee2eb248cd12d1012438c39e83d90e6e45c4407856f102a1dcc4058785042e49340d196a111b22464177821d12f621bc44ac535112925ee38b85d524aa3f640908d1129b92466896880921c61cf41ec96a10e6e) (ReplayFast.packedGroup 6 0x16942ff861f1016402c3179433024216942ff80310c3e203c2b7871325a518be09085a5006217fc30f880921c6023c3a2862e8e9b2c048a58afe8e8b070c2ff861f0ca340bc404462fa2e2287a18ac6df0dc2194431783150f9a159432781da8def023c5798b47162d0dae5ed8b12832b17fc8e892c9149500c60908031032a3cd41b5461d8c2258221b5c08f201a26620cac1211e6a00c4090808f0bfe187437b819502d21be41c292190a3a14bc58b874d06d645720cac1210062187437b85a5011e17fc46a88d101264a1417a8efd2d9a107c96c83d9008e4bec010852f032a457c3a646f7a01a023c37aca1b07162bfa30ed1c90c39145e04c91e8806300c430e81211e6a169404785ff0a2e4d244cd45178b4a187c405900b035d09c61c5899a835f0c1c60083ff21f21d14b42801b27f500c637b861d1042048404785ff006251dc0d7809305ea510a0d7c08b0b4a024c17a95d507b206bc97d850d0a3a14bc0a2851701ea00840438b34835f005431f81ab085214fc5aa408d9fee1eca018c1210b4a17fc30e88210c3e2024871808f10920e2c090808f0b4a17fc30f880921c62124491880b201616ac32d827102c6203c2b7878511ae02340d786f505be1cdc2ea871b23465c9c01880bd053a1f8c34886dc90933fb450e48278aba1e2a410c1212eb63cd41ff8121011e2d3c3798271110e0c1c40b81592d0a0d523f3d43906bd1e4e2c48171217d1de612e82df1ed902360478af3011a221237bcf35024118760908f3522ee048404785ff133a187458086f9070a0e3c85c8b0f143e4b1c58f461d811e238c46f81210b4a17fc37b808b0ef24aec963808702e22c3c01093f10c391de604588e311be2c7c30d8809101620343f590e320161f2c92483a116462c84308853b093e03e49468bbd02e24a1237bc08f143e3f540b18923035e2024405880f0de61bd437b8b1f21c61e14805856f0716025c2d58b0f011e17fc39b85d50e2e1c6c0ed80310ef214a405e84b915ea36bc36d477991c6237446f8b210fc619dca0e474d960a0e14589468b858a3d0a30ec61d0c36147458f94a31645192629a8b8289eb212422d91d4892f0cf438a44298c7e191436496688843065c62943b581d64c6a18ac15f0e990b768228afb06ad056e10791bc825326dc15f408fac1e000e18a841d085201ac1da8421092e000c0cb97092a2e10a4047808500d60ed4085815b289e185c2ff8619047a5274b4e86310c7a18fc344868b036606e490b85a30b7a342430f812108921c2c0e689b1102a230c0fb85350aa21dcc070812926fa341c16e90271691125e0018429010a01ac1da815b289e1084122823d293a485431e939f0e5e4eaa214c003032e06f42de8121036a0564b8483b502b6513c21496cd1dfa4b645aa863b04e6125c12b867b0881125e11f88170de6290a214c3b50bfe000c0cb81bd0b46187c40587851012438c0da815928865c24085815b289e1864ae281710d2608741a695ad092e4ab42148e4b04ae40ac27a951b0cf60714697885912c2076c08d8a54892f042c0cb92e303ee07347ae44298006513c0cb815b2e121864349821d2b5a06d41a681712b8a0ed42ff81bd0b46187c40587851012438c0ac944302164ab40308e4b16aa13d431f81c51a5e21640ed811b0aa23a9a18ac003032e0ed40fe80e1083e0b6418a806b08521dbc407914e862b000c0cb81bd0b7a04840da81590b46513c20f82ef2b5a48342fa81c10bc207f4b8483b502b617fc30f88171012202c37990e30f0a076c39a80b7062a13d41cb91052e1e125a27acfed1699125e12a939f0c7a54da18ac23b00c208e4739863d273e0c52220c9611d4110a629a81248843000ca27819725c214d41728815257a038473b9345059e1b3c74043b582b6000ca2781970c2e17fc1da849708825c2421484f50ef202140478793037205648828649024205cc01081cd136207dc25b933b0d9a02b4b1b8421048e3bea210c4210e5a0aea3c9c5bd024205a4324477982b6000c0cb81bd036a16f40ac81210c9348642978385139d13d64de96c7138110a62148866892f000c3e3819721d20ed40ad944f0bfe5c24940809305ea4a1488685a30b7a04841e692d9208a011c3f68b55039618c431e81f704561c2c07080fb20622fe430e880921c621e48b88fed17610f3600280110fd90ed627a85ff0006065c8bc8121076a16940cb91792e125714177821d083e0f64897861d0c36143428e876d13e2184436189b1093e1924b6a43b58006065cb8484f508421074001819703fa125c00184f5032e5c24a278421048e056c999945f04820ed41e644218006513c20f83d90bfe1de44d7842113651de6aad82df13b63e7c98044978006125c20e81b50ef208240cb81fd05de0f3600184f5289e0f34437955b10c51de60018197092e10740fe82ef036a1e4c12a8ffd0ef11e4e0018197092e10740fe82ef036a403ca8d951d0799125e001849704ae065c27a81b502e205dc0ad900f0d2608741a6835328862d6c30c8779285e07dc2fa81cd0fba1bc40108d45046a2e2c7f1876d1d991de60ad80612dfe0f3224bc003032e056c80781b502e205dc349821d288606f42c4951b047e0f340cb8496879b000c0bb817109ea065c8bc8121289e038442c83cd10f2556c4da4693a5b2419412c8fe5049e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cf442987e50dba295c2db8ea1071e417c5c2821d0d0e558c9cf46dd8d5221f401b857b24620f6420082ef07160b9450b886314c61edc524821d0dba1a3c38994cd0d0e3e0431d872f28411b7639e88550ade0b948d386dd0a4245bc35a8a7f1fee21e415c457b806e062c01b81970e8221f4354923107b2171c47480370d5221f43a0923107b2171c1778197289e5c245718bd90f6e2e8410e88f90c7618f4a10872f273d00de3a0857b10fa222c3fb82fd0d5209d454a8a27164e32e4172881522c6171c42888551672402c3b7856f05de08747e28e610a5a00dc59e85ab1d3210d409047f7911621f4354857b0e82232c65c85c70fed232e17e888b8e82222c43e857b16360e2c513488b90fa1aa42bd874116360fe42e38b39010e0bbc04c92d9043a5b4242cc3251eb10eee0d18403215e07f499983bb21e51fe629b87f8877727841dd885890fb1aa429a93e11012438c491873c8fc70fe448546a98e821aa42bd887d03161aa444589e307e6458c42987e512aa1f8c2bd887d13ae0bbc465838b12fd232e10e81972a7a5c244fa945d11f21a5431e87150de64e7a445c57b0d5221b443ec74113511aa62bd887d0d52062c437c9810bfe243a354c87d0af61aa400188cb130e222c090886f2a7a2752445c0030b5e26248b18857220e4d9c4c786c305de1c7442f885d0bf60e1495c93b5130a0ed44c6821d29ba23c4af382b90196486c367487d85fa15ec354886d880248c2354c981133619242d780310bfe0e2c97d896b0a1a14bc28e8529134226944d1886d237515ee2bd8a25127e15ec44580e70e82201c568457b9226222c17e85cf0fea1f644aa81e5035e0ff439e874110ae21f44f18843217a1f8c5b39191249a4514070857b0242180c91882ef25ba08744fa8c010d2a0e841b6908713f609449a286f319625bcc35449558e822652445c937127e16bc0f285cf101245349b385ad27c24dbc445898f131a14341da85f90d8621b48fe493f85fa244a491c3d92461244e3a089131246289456289378b9e14d45ae492392262476bb490fc92271d0448992e925aa2652489c9870b06275a40fcfeb0baa207a487d72f133919f61fc867c921714d497d48978d323e220ecc1d904e5068610e82ef06be225c9cc8bfd0fe60684a6c94dc920f38c478085611e1523ee3698f6291f3533434d9537299523864fe80e30761225644a8aa891bf2aa41fd8a8491bb0224a5f4315871e0c5246bc999138a54b44e148d3810a24fa467c9850b8e2aba324c3f90c9123366038b8491970fcc4c4489786be05441ab48958716281a449c34d2229222e3a3898890f34f94af3484393c625fca4489a880db01b4421486f930e0e2c4b4486d810e54147fb48698b1256ca433d4e106ad218e2e38a74832b298c50f85af0329216e36c8eb49043015440a83c52a01205602a83c516191f8e02a83c513911d1e4b4948913011d165688ab925d22a2238dc3c500a91c661c78b908def1414283845921491a463928cb10c1e19e48aa8fef0ed20f8602483e08ca313444aa464987fa266a30fc03b0e9d059e00d800f000e005c0b344f18a1a567426144238716285a1dac51d0a6a26421b5c6f32c090c561c28a0883f7453c047880921c60e3c42441e7a6a241749a741afaa1650ba0b3d5f313d5057e87090350a1503961a681e70ae9038e27092eb09c501e60479302806300c409085a50bfe187c03c80e303861942071c5a50bfe187c405900b234214d4407856f0f0a2024871808f11a6233c0fd82e5103a0394071873723be1a442ea871b0e320c52093d171160101e609085a50bfe00c430f968d006204842ff85a50c3e202c80580790aca108c1da81af0e4a049c5ed808f11ae13c2093c8170de617fc2d2861f1016402c2b2880f0ade1f5c3c2808f016e076c2e9953f024e2f6c41041278bfe02dc32485a50c3e20543b9853505d6049c028802b01c209d4407856f101a1f9430886f70e6a0e2c35a87e328965d748cf4079811e0ed409085a50bfe00c430f880921c6202c80581af02c621243a3815910b60dac03c821d05de1d1203cc5ff011e00c4090816302be059c2d2861f101e15bc40a87731012438c03c436b8bfe023c29a8159021618641b5855321721bcc2b0835f23ea3e740eb8dd32a0e036a42dc5ff011e00c41da81210b4a187c405900b035e14d440490e302c621240ac88150ee602dc1758b0a90434e4458a47e38e2a524cb1a47478242058c0ac85ff0b4a00c41da861f1016402c0d787471c921bcca60842d011e17fc30f880921c6212440687e50e2a42e4347967106d51d1e0b1815f02ce16942ff861f101e15bc40a87731012438c047874700f3232c46680788e8f17fc30f880f0ade02dc32480e117b61bde29a808f0dee20747fb93148e8b505c59d43b5806204842d285ff0c3e20241da81c3205d18be2ff96870c3d0ed61da82750bfe04842d280310c3e202c805808f0c5e1594211917311ba13c629a85ff0c3e203c2b7880921c624dc278462f876a09d42ff81210b4a18bc018861f101e15bc40a87731012438c0d4808f02ce057c3a288e111ba01e629a84f1103a1a5403c47458e8e04821dac031024216942ff861f10161e14407856f1012438c04785ff256602dc91f853505d6192440e83b501c21a54a3d8b23163e3fdc590462f8242) (ReplayFast.packedGroup 6 0xdc179810927f2049c3a08079285a1f7c20f83d903de061c09041efab3600da0c3c0550bb20f1440a916317422144429885520161f2c3f783f48213061c08481270e8201e438d838b03f5061e03c874110da04240c38b0d071e289a0c3c12700f21d04084818728ca29220c3c0790e82049c1c2946514ad04260848187006e16f4bc881ee830f01e401b8741024e04240fd82f3083e0f64a16812128ba0e140c38ba117222c3434a9163032e2144429900b0fca1f2c049871507421a4c3798ba5208a40c20fdc57b1769061e1c291ee82130424436874100f2061c12f4109806e50b4179860f0b7a1a4403f872f02121b7449181732db624fc0499517257d061e093812100f200dc3a082f3083e0f64a16928501261ae40ac96cd030a4b645aa81d102a2088431e97150e160aa4724973501c2061c5c28bc52c0e2f020c3c38511d22e845d28bd10f1d049e3a08079030e2b4401b82f303f62b149fc8a95024e522450b41fb8e8201e421181278e8201e40c38ad1024e00dc1799145285a107c0908ae307b2458c428885320161f2c1d0962915d1061e3a0807910da2a540938187142e07ecb0e8ac483f71d0403c8423030f1d0403c88c90d02049e03c8741156e049c1c78a16824f01e401b82f30e8250b455b841f15c6049c568957d152a0e142018ac4824f01e43a080370fbe0e145624079862a049c03c8167a25e44b203cc187024e0dac18a85ff006e0bcc03c93f902ce3d5a0c3c5830629049e01b82f302ce01e49fc831500620dac0fd8127229e202487183fd22e21c1c0ad91390c1e155c01b82f327f2238ca76821d253a463c0638186824f17fc8a78809024e5e1c51e94811601049e8a7880921c60ff4093436b862a00c401b959b00f10c5630d836b006e0bcc03c93f90b5e059c18a8a8922c6215c88393672c522a3a18ac61b06d60c5401b85af02ce329c505968b10124d9cb148a108c3700dc179807927f2059c278c3fd07e62a221b5c315006e0bcc03c93f912c10c5601b82f300f24fe40b3942d083e0f6418a9145024217ec2d7836b15122554546436bac5218ba18ac03705e6107c1ec8079285a4fe40b381fb062a17ec278812080f3059c30d836b00f217fc04786192f0e06541c591b3161d0dae01b836b0c36574c1ec85af0e7a215c88393670eb258a46a9461b86d616bc01b82f3285a451420f812100620f642fd9629225e186a317c5fb0b5e186c404880b101a438c80587cb29562b241d08aca8c37186c9b38adc86d716bc0b381fb06d6023c2ff86f50e990dae0fd889506d6059c0fd803705e650b42de841f07b218bc04784108deb47447ed462f95562abc38e852f276a0dd42fe8ab32c1a2ac21b5c03102ce07ec555812125fe2aa20b3c03705e62494317886700621c1c724860f242205d439291870d6a056c2d7886d06d600dc2c186f5225a2024407889721c615bc1c58b150e7a14a41ec86db02ce4cf46d746f5909242d4511462f83f6219c436836b0b5e18bc37a486791aa219c4b683070e0e5052433c8d510da0dac0fd8619006e219c3838e491196172c2fe8a1123e62a3a46ac03705e6249446a496d90da0dac4b0c1fb150a237eb3c8a0691ab04842fd886d06d607ec30c803710ce232e4658a870716280a465c8cb07fa1d66b14875890cf237c3b6436b83f600dc179944f083e50b41b580310c1e45142de869100fe1cbc37e81090dba58440b98a01127e160c46888d500410dae01b942d05e6107c1ec81fb06d604842fd886686d74514348836b155d219e01b942d05e6107c1ec87df03f60c543f6c21d01261a0400a92d88d0300dca1682f3083e0f8c10e80932a2e3f9412c824f10ce1a047ec43158b5e2abc17ec52f25f507ee0fd831505fa1fb41c785ff011e5cbc50f41fb806e0bcc49281fa8fdb160c17e41fb85fa0c542c181fa862b0bf40188037011e1fb418a49558a5e4ce249fc1d304ca5c52491c5bd006e4594b0844f1806e0c56179841f0b7a51842084109806e0bcc20f80d12c1a0aecb9a810925010bf617e85af006e0bcc18a93f909e2248c1c78a031416573cab2492385fa0c54278838f0b5e00dc17993f91406282cb45880926ce284406886110d860aec8388f22907f59e454642fd85fa0c5627883148eb316bc30c8a110eb217f497d44f1806e248c0cb90e90f8e0bcc20f942d07b24a14049951702b220fc2784923806e248ca1682f3083e0f64942809328c205642de84f18242186437c92192c0a13c4294960d15b9248e3f681ef83de00da3f6c03705e62494a168323250a024ca8b86b912461a442de81732db601fc5aa863f20ce48cc3f680ab2e29248e01b928502b20bcc49286b901260c8c09096cd030a4b640e881512e2a0aa40a3850d2431244e30686788963402c3c29727096216aa487c5ff21dd23a60e195da91975a1c86947878f0e2842288ca630a222c9a44bc38b11b50e8e01b8097112d0be617c8309074651e4a95488ba1722b223b6ca8527fa2ada1b3ca6f0eda0d9c4fa487d81ce03ac5484879a2da1a32431ca0321be282a38dca1714c61c6c52447f7a2e22aaa2ecc603172217645ec46dda6b61fc415f46a983365dc418390f928ee45a489382368af71c6c5c242ef8de61c1c583418b9512280c5738980806f00dc0c587410af600dc43e86a924620bbc1ec840105ca)) (q (ReplayFast.packedGroup 6 0x183c2ab91550cf20f840f7d3eb2409079e307819b291d062e047805482cf0ff454541318466538a093c12705320a5c6c341279aea0a74737410984f235b42b08da481b70a441428e370ac23c9a001c0db05ea107c1ec8131031600c406d959b05ea000c09380370c1e04241d581e7078e059c1d141e78e0e183c2ab8c7d1d2a1734742872d04ee09ec7328d7d04464944b788fcb2bd24202084c10903de3a5417c831503cd0be64028cb283df0f1c51491b31601079e39a87172d6a243c2e683c7160104261e783151c5239cca3895090b99036e0c580310c1e04c40018127006e04240f3831f083a0be41e78c7d03de183c7148e7318b2036ca84843e863f00dc01883ab0e0e0f642ff841d2e82444cbc383a3236621bc2e38b1e83cf049c098818b0062000c3078557006e107c0f3870722720eac18f823b06ee13ac449431f86be4c94ba9831f0e5a4e149c543abad6a2eba18fd32518ba1cb49c241e78c1e0be40f383cf1ce60c5663e81ef8e5e16542e64109831600c42de91450c1e066ca478127000604c495181ef083e090408441ef806200dc4ee9145083a0be42b181ee85f3460c18a418b8006049c0c5831f05f2566ca3092c70242168c56485fb0a5e13c497d42f98316049c00182f8863f049c001818b05f2049c001818b1512262427892011f2e336c566880915963f549df8121159216f404c888e831704c400181272e5e172c2fd948b02420f0c18f83f322c6215c88385af03164514b33898483171d1c0c5881f10c50c7e1f9916310ae441c9f0850d02625cbc2e5948b078617ec09085fd00061864acd84290eda16b4383815b063e220441f8a0e863f16bc54794890f0d0bce1189614826300dc00181311506049c54d91cd0bf60484a448807140a039cacd89828263000c01885ff006e049c9ed978715ea4dbc8d98809145a3e5cacd89ae8007100c0d18003024e00dc0fe80e102620bcc18f8a9b140a2b9c4c1431f85be0c7c4c48f2d228d0c7e16f825d22e20fcc8cc4131a5ba04c4001831f0a6a14bc4c6431f863e04842fd8003024e0eac4b188b487570c7c09092b91012438c09884032666068c85796a10006049c68483bb02b248643fb431f834645e418f43a38b06287a1ccc60f0aae3b6cb15940701921cbc39684cf107a5bc21b5cf2904f23a3a18acb0120da26f217cca892cf2282a179c2f527f1049e8e4812682bf057c14582991d3d057e73082931cdd049e1ff8127060e43e401b904329a21ca4b4488ef2be65c1c20f86f304760d540ac88170e020482093c3ff006e0bcc492815f024e08ec1bb84eb2a92060c8168e2882bf0bcc0af88df21aa2a12093c92505e6057c86a872507fe00dc30c81af1dfe39cc0c18cad18b215b4929872f0e62049c0808c2510ee438481a963709d20eb42a79379073214d41fe898085e7513c0af83ff25ba107c0d782f905e6091c11d951285f32a141fe88ce85e7066c3928eff1ce605643798731102e04842ab85bd207a523c11a425f81b23b120afc08f00620ffc01b861904be057c8a78809083e06bc179812703cf552411d84ea824f049c739872f03cd0bce4d58f9715e1079e392860f03ce1c0c9c195f31dfe32b462c874f0c3e010408082f91dfe15b42ab855f05e6118418a82550d321a7421983391cd239bc3168d74862b090c119877f0efa2daa17cc99718910bceb2f855306ce436475941fb9af635f41458d7482bf00c49c1860f0e4a0ffcaf9808f0c32097c2ab8037083e06bc0af85870b1a16eca6b84eb11b208ec0fd9325191a3f8c41c855306ce4e820afc08f035e183c39295f30c32155caa481e70e5e4c9463690e1146e12fcb1b82690d5a0de41d683cf06ee46241208231048624d40af90671936453c2a78809092a1fac1b3851b23ae235a11ac19b07fe5a8401b88d32d2608d212fc0310c1e00dc39283ff2d4240f42de819b0aae023c20f92a3291e234c12081af046b419c1bf8021076e165c1348a3681b710f406d41fb875a4384a6241ef9b1e427cb1540e5869e03920d0d6132c55061eba9938b18b9049e739856b1dfd04260cd962f06ed01e61f983f9157100de0f7803705e606849fc818702121d0403c8cb903f600dc17993f9024e1d0403c8a2711ea2c9c47b81c50e3a458c4289157201608d4177941483f700dc17981a127f2061c3a080791972042410e962903de049c0e181fb29121c748b8968b1142228c53d88510fea18148ab8235282a0d54379870702b24bbc2b38120846b0874a7682f883f7519453141ef806e0bcc0d08109285a107c10e80931e8e3f941b69414834307bc0c38109227200dc179821d0342155c3078707282a4e7c31e86ed11f253342dd80972212093c96c806508f10686084821d006e0bcc0d081fb0e5e4b64a1080970c7623e20fdc011272e517a0f7c03705e60424a16841f030e10440cb821d01261a4a0c3c03705e6249408481870c1e1c1c724921102ea056c392803705e6107c1f1821d282a0e941d382b72586031ca3c9255267a08d41274187830e00dc179841f02120074436872522721d041f1821d0d72221439887050e5e0ae413383ab074a4b0cb378425074606049cb93d90b8a15749a6951904a1061e084803705e61fb2084c187006e0bcc08493f9024e1d0403c882103de1c6438d41ef806e0bcc4928108830f) (q (ReplayFast.packedGroup 6 0x2294464836b073f000c97488b086d752f4425885e857750c40d780d78356109c006842b0ab2006c31f863701ae00dc03d812105761f1c06a839f011e21fc05b836b289233d44a18537078e3c9434d8dc486d700dc03d80b7011e191431b895f06d6250c1e386c50e7d0dae01b864500360daa1cfc037001a006c06a86451192000c458885f073e4ae440490e3218a22d41b5c72506d50e7e213842b0a1a14ac67a88c085771d0406bc39f12a6182c1e580d7117222f41c887c91105035e1cf8953079606aca2982bb0c161e34006801f01da254449880d703020eec16e43cb835614f421443bb82c60714076800d002a251c04d881b00e2252c69491e50d86469206bc0ed0356514c15d8427001a006c2e0887b16de035c4a592c1128d0e7e006801f00360054047807d0bf6023c45c9149116a0e344578217071222c21b5c26f05df100489942dd913a03b444142bd9a7a158469a42bb90be03b4439429f86d6173203acd9f057601ea039c03705be01ea000c34d041205c40bd80011ebe109c8fa82dd010e2ef2000c0731eca0d4c7b4821100f606a405a800100ea143438f82bd0d1e096c14f87ab10561b8203ace0103523d8403a80931a9500060859265025a352c7b084b308ce1f043ae800080e7042c1a98f6902f606a4020844b1ebe024c32d8d4b005601cc09692351ec212b423393cc80e705ec2258f5f0126352c01583531ed2196c08581a91c02014403987570f9e0bbc25684d90862119c7b042ef86a63da49d482bd8e3e08fc4e34235855a43ea0f3c0d91d6e3a143a98e9483b70af443b807a81230ff41f38b1c811b16bc99c407b83b602341e58b4b073e076c1e5808d169601ec17781e7087e1be4301838f02d2457451c869516e24b1c04841e780f603b422681db011a0f2c5a580552a1a1c9448285570c1e0eec51c917b0b7a05cc0f382348777076c04683cb071e2d2a177c1db011a01ec17783cb16b22d2c57e805521aa5432177c1db011a0f2c1c28b4a83b7023403d80ed089a023c00181db15e60e1457841db8b0601ea046c3cb011a0bbc5ac81db071628e2177c1db00f60bbc047915107162862177c07b03b6023c8a7880921c60234515949715e5076e1e5808d00f603b422681db07762d620edc3cb05de45141f690c507de21443c2807b01da11341dd89051206065cb848b71087e180c0e281db0b8e26e20edd5c5250a05640b881db097e1fa21f6c3cb05de01ec076844d07760fb457e43bba28a00c2177c3cb00f603b4226914500622d84076844d0062513c96a8afc812328944dc408d87960bbc03d80ed089a000c04693bd15f9023603d80ed089a000c0468a39012252245b0408d83360bbc03d809101da11340018b61038a240c48291e3087e155430193bb15fa1c74a55968b100e03c407388510fb21fd45ba89b90bae0234045849916e20e845b986110a764a3428280f90f262ef2177c09100f603b4226800316c2240c482847915fa100caea83bb00f603b4226800301222d8423c8afd080628e40d188d921e617d487883f322c62144760900b0d920bbc350873488f30384403409180f603b42268003079603b4226872915fa5194bad8a3880f701ec0488a97150502461fe807b812213dc0018a990a3628142d789ad08f2024c27b928505ea22ac453808b00f605c421f85fb25f6143428e814501ea2a8a28dc51b09ef583c048c3cb154d0236048808c88f30f2c55385af130611e4550852b26d6202487184f7089a000c7f68a9888f311e427bc3cb2e4511e628f8a9f07962a9c2268003153216bc27b89830c2220bc397911308f217ec3f1451f87962a9c22680031532260c1c58a0525d22a0ca278a9b07de171a28dc0032ed513de551898301d60f2c553851f23022d72278cfe909ed12fe21081f301e511e6090844c887f048422680ed15490be617c8314887b0a4c13e8f390e263cfa219c6b70849018e27f80a900c60402212cbf101da2ba2211c0ed15c90fd6307953287c7245407688ac87572e4c1ba8b9685ef083497241ef83de155c2de819b240a4fac17b819b07fe236217bc1ef0e1e18f40cd91452ae6540c119837c83df1c3c31e819b228a08cc46c837d03de28048bd41ef8e8607bc17b83a3848e35aa17bc1e70c6216f42ab819b26420f8c17b83a30e1e408c22e823306fa236431e91450d620fd4a8183aa87eb1c3c0cd823306fa2364320863f207a0e94afa82bc85ef0f8c17b81ee87c707bc17a95f887c30f3c1e183c9158d07a692881e88747183c39786c3088e19e2128c0c90946340a0f7c19b0b7a155c0f789dd04660e8c33f825087471c3c0cd85570b7a08cc1be837f2642184c1d18251049e19ec34b809319a2154468543a3a80a325ca0383a5213507be387863d033616f48a2860f0aae07bc1d18fef22aa1cd4a8185e7214e0df21d1c03727d6155c2de819b0e1e168422e90a70cfe190431f863d228a183c1be825701260e8c1f081732a0657d4392893a87c3066c2ab85bd0e1e168422e92050c8218fc0f3860f0ae2584426695f502aa4da21d5c0e908190e8e2de819b0aae429c387837d11b207bc31e863b228a0aec1d2880104e50c7e7bc8f730da63df218acfb90dae3efa17cc6d91f7507be361803703ce066c2de860f0aae0be4156872f0cf207bcaaa42f98e5e1b0c01b819b0b7a) (ReplayFast.packedGroup 6 0x78a0f0c037260e0c8ca38950900f6000c090950d03c1035e17a80d687db09e4a3f4015802a3dda1f1c3e31e2209fc7a743e385320a1c772436b96120dac14c829d1b290f3e274813909c10d261a48eea834300dc0d0807a879b16742c691f880fb0c8c03e43cba06a076a1e1cb2b01da2a3a1ddc037264a01ea1d5d22d17d614645fa439facc65a644f6439d998a47b462d41f1a66a465c0f88fd6840b22a410243799dd20a5c6d6436b9e1e0a5c6ec4341824e0de2193c1e902790bf64ff82fd0a3a14844fd42fd93fe27dc29a8c0285bb162c2cd849309a2125201dc03b2c4d0ae606c8eca850703b4459401980320a0c48a820d041e22dc15c88e503160f1449781cf2e290ae600c8283116e212c5128870850700641c683e284bb083410494eb1db601ea080c2b92c5601ea00cc1010032107401b807b041a0824b158209041e0b72080c20d041e0ec400c803700f6040412e83cf1165097610686470c821b2479e8647041619043648f99059a3c6a080c019006e01ec1068209041e0f0c080825d1dee0a0c79982dd8e5e0cc212ec101003200dc03d83c3041a083c1d88209073a0d02080c019006e01ec1e1820d0412083c79883271dbd006601b807b00324d54323820d0c821b2412e83f31e91006600c81ab11120f643a0891f194e0e2c46884031211006600c82dd122210049aa4019806e01ec43280190026234408080e705fa08349aa825d07e237f217ec86511a2039c0098019020200dc03d820d05fa24e448842fd8c8e082c320820f07fe1b2444f890885bb00dc03d825d10ca00dc03d820d115a36fc1e380b71b450a26724807a84df18c49ac424f8bbe4cda0f4c00d041a12720d7c84b160506ae17a80950006035e0499443006e0bd4942809301ae02340d592d883274244a8186ef0e6902560d78289173600dc03d8ab700aa0f1c5c88095289e2c3204ac1af156e0a245cd803700f6093c5d08055078e2e44392891f032648ec30896cf012a59fc9424095a58e02546894193835e0a245cd824f17424b1c5c28095156e0fec01b807b00aa0f1c5c88ba50d6e02f40c9860f0e6607a40da803700f65a0477a8d8f083a37420f4c60f0bc200dc3198635036a3bf47e3826f2e29064e0d78289173600dc03d8ab7174a093c5d092c7170a02541fd8193038601541e38b910e4a07a484282dd0d8a1a9c3e2841d235654a45d342dd8cc219ac9d141e9835e0a245cd824f1742025455b803700f601541e38b910e4a1cd40f486630cde4e8a0f4c00d035e247c1448b9b006e01ec1278ba1156e01541e38b91174a1adc05e92c703d21c9439a8e632d9e1c2c37582dd2e2a0bf4833804725090b7601b807b174a1adc979800d0ab618f448f87b320ce50a43638d170bed07a639280950b864b1c01b95492c0610e490382dd0e6a1bf417e836b2242155c01b81e900f50dae006863b0e2209a406e8021187653ba17ec03700f658ac20e971a85bb003459990850d8a1c4418e86a7203217a4a58428981da2ada127c00d051218440d78461123e00dc03d8ab700aa0f1c5c88725049e2e9c29d849f01f20b745de80cf104d0b767c582dd00924592127c519049d0b7600687250c221e2c29d95d11f150aee14b8ee4851306bc5d28ab70a4a06bc127c0ed173600dc03d869500aa0f1c5c8944f28562c320d7c60b0e8217049e58627204a14342a083ab01da2abc559925b156106aea54968081af003400783cc811b095cb41824e803f00dc03d8055078e1d045c8401b832e5c24a278003006e01ec00d8385157202341e185cb2915006e006801b024254f4a27800315522aac45683ef2542233a00dd44f000617ec00f801b15522aac557871d07de4ed200fc5fb0df242e41c28abc8037065cb8480030b5e023400d928500f2204c00f408d80062ae4b638abc8037065cb8480030b5e01e400d82fd1591006e00681e502b2006c379815b02e2451409095c5032e5c2401b85af218a0234428850d2016159421680d705ea024c25f814481af143430c83670c220ed44d8849f24a6138a00fc90b1311006e8a281210bf64bb48ae87f520161a3c871880b218a4ae4286801b289e145c144401ba28a04842fd8a89032e5c24445400d83561854006860f00361d0400f88c9000622c406b88a50f1a1f1c45a885f218a215c8838fd1110616f44a740d7803e006c3a0839f1191007e006860f084e06bc2de857102b2035c00681af228a007c047801b00065b5a0d7c01f011e006c00181af001a109c15d815927da1c1c00d801f000616bca288891071e243215dc0d7003e023c00d8003035f236c1c5888681af006c00f80030b5e00dc03d81ab084e4abca2880b5016e02f44358f8b1251007e006801b0e82007c4a180d7228a255c45190c910c1035e00d8741006e01ec490807d879e015200fc01b0e82007c47b800d006e01eca4483c71146451402a401f801a183c00d8741006e01ec3c6955b1285006e006860f084e006c00f80ed11ce1e34047893112a65044702817b1202062a00fc07d003e22e203ec00d11724514915401f87220b7200dc1e5109606ba00ac7131efd003600680ed0576035c00a89530b06239a00ac00d0576035c01b807b006206bc21481ab0c8a18fc31b853b0a7e257c36293950d363c9435b80bd1bb9003615d80d7001a007c00d801500fa)))) (q (q (ReplayFast.packedGroup 6 0x40943a14131862a1d0cb1886110412151c31393cb01e616142c4858d21d20c7c127872f0e5a04c4a6288b5289207cc04081a5081104c63c9858d21d2162c10480f30be607dc07b801b0f8e3404046819f28725c540988408833f4f0c0cf8408849f0c7c2a386110c4e163410484e509c2093c35885f310be1d3c1a781f7242e03dc2ac431f8d86229a18ad63120890be618f82f90daa0c52460c63b09420ffa45ec0c9039a59b245cc68d004122de3f184e0916b185c99688b38412006c2ac88b28bbf17c42ef80431167012c27148b18de60a2220ac41510f515d6387902284eb09d42ba40d584ea0352354c2750d51191613a8644879709d41e548af84ea502a456c2752e7101ee49f807a87eb0fd403d48ab98f201ea35cc6b900f50036006807a8c7f18fc03d48a797c601ea452d02700f518de31b807a914723c403d4129825201ea328c65100f500de01b807a905f09d441748a184ea49c244fd5df00f50bee13a82fa913b09d48d4489984ea2dfa30dc61b00f5225e13a9308912709d46df489184ea314241cc275107109b613a826c911f09d44ee488d84ea494a445c27521cd2216442807a8b97172c03d45c58b8a01ea444d12700f5221ea83807a8af715ec03d437386e601ea2b6c56d00f508de11b807a910742ec03d4881a2d201ea43fd41500f521de13a904890e72f0c03d486f84ea4942436c2752469002613a800890d709d46d5486784ea28d2432c2752e61218e13a8b328ec309d43b0486184ea4e1242fc27515ed212613a9470908309d451b483f84ea499241ed60d00f5209e13a9548904309d4988481784ea23b240ac2751c4d204e13a9704901b09d4a044805a12a01ea400c2752d291fb613a909c8ef709d43bd47e984ea42223f1c275212d1f7e943807a8fb709d4b5a47c9adaa01ea3e3c27521c11f1613a93048f6709d497a47a7a9da01ea3c9c27529751e3e13a95088f1b09d4402478b84ea42123c3c27529f910ae215807a8eff3d1c03d4429885201ea3bec27526fd1de613a92028edb09d481a475984ea4ab23a9c27516c51d3e13a93068e9b09d48544747900201ea39fc2750f4d1ca613a901c8117022c03d46bd8d7a01ea15ac2b500f50ac6158807a843f087c03d4227844e01ea115c27504550aa6154807a855f0abc03d42b3856601ea156c2ad00f5034e069807a85570aac03d42a3854601ea153c2a700f50a96152807a84cf099c03d471f84ea3f82065c0cb00f5087610e807a84d709d413540dd84ea037215fc2bf00f51b06360807a8443088403d4229845201ea15bc2b700f50bc6178807a818f031c03d40cd819a01ea132c26500f51c6e658807a8d871b0c03d471983464812068c0d100f51c061a7834d01b515d62f785e90bea028c9c291a90369144601b807b0aea144206acc5101aa0fc405283b68deb46dc00d46dd80de1a5457046c598e21b1413c827719311b1665f827f19291ac630587348d53249ca1d469d9af60a4c6c346998d2606d414e8e25299e3afc1b181d714111a4e755829d1d491a463898faa8d034ea414f465b96ee06dc1428e891c32158474940db81b632da326ccb70242036e06d8b768a230484084c511036e0a446f4829d1add036e06d81091add005600a864d050e1c7cb2e464d9e5e1c4c79542ef8e4a0bba322c7250c221cd4274904b13f9079601b807b142e289c531871d03c91446a368cab052a39447d085611f610a3e01b815f00f50866a00821882bf057c75b8e65051e3a5217bc6ad004107960f2955b0a21003600682f68c7f003435444f5801a13d231bc00d2be91876006861c8c5f00349b2462d801a2da2310c00d1f09187e006888c8c37003467c45ff801a2df22ecc00d12c907fe00681fe83eb00340fa45cb801a1f6a2e2c00d1131165e0068b6a8b2b003448c457b801a49521b9c00d06e506fe00681be8adb00344e54237801a08da2b1c00d0c4115660068bbc8aa7003499e452b801a2a7207ac00d01e9147e00696f68a370034ab74517801a486a27bc00d227512fe006968489670034380449d801a5af223cc00d28491136006941c887f0034440442b801a53fa214c00d28f1109e00688408843003472343ff801a49721fdc00d27810fc6006906681e7003407943ef801a4cfa193c00d0d310bce00691d883c700348c741e1801a46720d5c00d20a1035e0069018811b00347f1408b801a3f62010c00d0c99006e006802080030bd401b807b01260b7c0f18001001a0bd40498037250a510c5ad80d7011a107c0d5808b03c205140b88411032e5acc87486930842428498384d90fb9000600682f5012600dc942944316b6035c046807b083e06ac04581e1028a451400d803102e21d04434819b258e51840d2961500422ef4119836d0146029c2a593930a16476434d8d45298a09643988001002a0f1c35b8bdc83c300340b88093246a12fc5de841103320bca00dc2f5006e01ec06b8741083e006c3bc8ad08037000c00d841081af003404680932c160bd4a21803703561c9404580d7064e5cc4308878b0d9a00dc0f0807a864f0bd4049803700f6078e0a3813d09fa078616f8ea081af0034942808d035605c4bad808b01260bd4a218d1320ce00841a69715014a0c9a046c32301ae0bd420f83230e82024c9428037011a01ec96382332b360ffc77e81e104d6) (q (ReplayFast.packedGroup 6 0x1de420e804f251e4eb411d822f053a35dc01b841d0476013c9d6928f03d61de4117829d08420b446b0422f9cfa10841688dee83d700dc027928f275a071c76a404f8e82013a0e3c29d1b11013e17a8037182e071c2ab860d03d644e402780de83d71f1c0f5871e809f155c01b82470492082489c8223096608bc3b6804e845f155c13488af1081013e89c8395006e1f1c11d8209083a21dc394965b0bee006c1d6804f1d721a643a784211b121a4c14e83631cfa3b4476b822f0f4a0c02210cebf053a35fa1b3cfd722ce145a0e3c037038e091c0da960b0e9e1844457873504d744e441c41c7928600dc20e8c17048e08ec1b3878d04d6071c3a9939908fe0ddc210447f84d6005c4e986430c761f6c1048321069e11321b3c037182e1f1c1b381eb0fc618442744367806e082420e822306ce0d349cc939707e21eca210c699108d0d9e20e80370842088c89c894306ce305c12382490f8e08ec1048611115e251c2f783ad07e2210441c83590d3218ec32292912e7a211c23f9100928f184410493270bee40b418785910b1e1a3430e494386ce00dc20e876d0d5a1df49ef8007015e048430888af264e1b34b798841205a14dc1158449191624fe6408c550ac2324a49cc29d2e95211e20e8369108e5dcc4b84367806e305c30883668d331a646c443678f8e038c27386a710ee44e439680af108258dca62858f01890bf628682fd1fe60d9a49ac3b5132924c632d8120923b3a2c759827f1cd524267368d85052e3ad2467ce6b1d960a6475948c78b26163c2ae8908909316242c68068905f29b4417828705323b8a417cf4d04fe3c3a3fbcdd9050a3d323e1d73f2e91104e68e84128f73527c2a787a985fa32123a5c27f18d518aeb9f8be109be0fa63968fca8577319c15d828507d116be6f08faf052e3c522d6cce918720a5c65244139aca358c13f8d6687d309fc6cb43e387c62cfa06fc7c70fb6037c13543df81e62ab21edc12117310aee15d8da885af1a9c4904263853e098c148828b04f2397c97c8d7884c73a04142827f1af64be4730422d85163b820fec039008206d20f5c877000e5a7a0e3c8490f1a0d02079c0f3032203b454280190b5e071c4c281eb155e173c81b8809156a4d9c21f8ab083d7231c0c841c781da06440798a8525d22aa4a418a0703360fa40859709119d064607680f3150a06445598af903fa26120c8c0ed156e03cc5428413045a26140c890df07a906460c880ed130a03cc542860b07d23e5c41493911562233c1c895e7105e281c7fc96a883230e54076898505da03cc54283e90f860f4c3dd87b90e961ea439e891d01ce215442b87ad217a591c16b81ed03d606440e382630c56080a116c0ed03fb0254ac140f381da560420990d507aa03b41ed81a30b5a07f4070933301e6261417687f710aa1eb416b822d2a2103ce2d681a3003203b420990d507aa0f7c38e80f321e207e40fe85f301c203ec17182db15661b3406685731ed62ac409986c309cd1cee3898f948b5b03b40d183d9080a16b4557972301da104c1ea871d16de2acc39d88550fde24c42a48543130a4394558493188260f5438e873b10aa1fbc2df80ed1ffe385ca6f8ab08b5b03b41ec84610b5a5dbc5599453119d16b60768ab70b5a104c202912307a9230631988c08ffb0a043fe46b985e21ae2494c3231969059e1f38166924f4ec408043298a32483a0b5c32902d52496000884a85ef083417b426d84da00da491c04314c1007600e80189243306c01b42b79db60ada0adc15b0031247ea4d80189233083c37580208adb57142b647c985ca29f22e2c5570b891abe35787c88c371b0430d45cbabe6172a48ac0370e85205e2ae8816857f363c15f491197ce03b456f490f98e209f613e8279050e333a13eccbf04fa33a2486c06f159d242e06988f88137127c304809a89e30ff4278873c921301a400d4905869a1e3a481ce350662060c0a89352821f043c4818d61023a379a481c1171dcd24063e3876d1e0d23e610f82be8957212c50141fb91f207ec14884aa91f307ec74a82971cc123de0aa835891eb1b0c27248f187e20ee2477cc09181617da476cccb199a17da17bc67b05ed0f861f083d5078e0efc55648e9977e023c55d48e793da023c4c548e39d66360c14b8e6a8137238c782809a91c7015c77948df86ca3a0a46dc8db1eb60ca472148db91b61b5472d83291f1d236e7c883291cb91c6630b871891af0fcc4ec48d587e6024227dc0ed2b7a2fda26ac61509f5131e26a84c6821f3a6c6c1810f1bd92346294852d13d9232e294851d0846232a1d5c3ab01da0692465c5290a3a2fb2464cb310a3a2cb245ec6b7167905062148140916b03b455c48a782e6006a38fc7e309d11a7e014821287ab2aac0768b8687a70f5407683d28bbf2f4c0768ad08a77145c523801a862b3dfc7ba86d31ef5093e38f949115b5067e32b869e82635c541db8405278903e60988073033e14ec07d849f118a03e437b819d117a22cc2ce8a72833f04c417a91ac826318440988005000e010c025803d1f16067c3a186190a8e4f2c18f824f1b16177c45a813f0d6a0b6424c80e10d9a088c124831501da01f4aa38ed2862b36c445385190629229e6d08a0e862b48e43f58829170106960d28aed0a322b8a0d2c52f0a3a2b7a0cfc611033d04c63088131033f) (ReplayFast.packedGroup 6 0x98ca9a84c285eb0fc405483fb11ee0752177c037003e0004ba0427f86f20a1413f8d9a83fb007c01b861710c61e2c3c381e5056e19b4010877b083e1ccc16f81fd127a32fc5af41fd85be3a041428dba83cb00dcb9f81e5026e218c3c5803901ba028c44b813510d60bbc04b81fc85df00dc495866d00421ccc131c3311d6507f601b81e500725cfc000874110d6002426182630c2a163c17741e5806e5cfc0fe804301ba19b40f280a30c2e43a42c9830083cb00dc0fe804310da5cfc17a81450cda4be4431877b0e5e21ac179874101ba028c05393a90002219435a8367097e000c0f2836911163244b1b4369806e07f497c872f2e7e0bd49d494e50242112c15e43678a1a107c01b8411047223c412b834d0d1e1e0ca728121057a0d9ca158a2686cf048495c9435101d07f697580372e7e0004004801f280e1b14399872d0e5e0bbc3b096f1008a07f21b1c74d0a0d0af615e8e1f1c3209e470d433186161a8c664827919750c2e6388279198d0bee3c988b684c7143417d85532826032426141e787761cbc00f803707760adc39982630d8a501c0f3872d10c10c0639986a32dda09de396908083cf0d7c0f341fd856e00dc09087f3060207f2131c01f056e0eec01b82770e66098cb78812108960c06b7596b684ef09dc17e8357003e0adc02080370d8a501c1dd82ef06020ea41d390808603000400f82b700822ff401b83bb280e1b141cc82ee85fb007c20f42ef8e661cb44374277803e079c01b4263856e5bc40fec2b7006e0484225946d1a1a09dc48341e784c6079a0cac323066241f471a401f85ea007a072d1392c6d03562828507016f1164364401f81aa185405b804f083a00dcb9f8891093e007c0528831101a1ec4394889d2bce18cc31d80e52a0a240491184d70b3a166c2c785f7075a0deca90869b04a9039640681a5266a135c072401f806e02dc4488821009e07f40509505111a06543c882ef1dfe247400f8003011e14d4a2f8984803f00dc02780b7032a07f4050888d1dfe0bbc3a0801e85df02dc01b889103fa0bbca8241fd806e013c05b80d52e7e4c9424f87910a0a594c3429052832b00dc027932481ab1b343a080b7009e00dc449973f0c2203543e380a5101a1ec49758485111a3fbc02280e318da4d2c7318355075a323c46040d583fa02dc01b973f0e82013c99284d909ba1cbc48e8e73032a035402093ed02ba00c44e48521174d0356397872d016e00dcb9f84cf09ba184441088930e82013c20e8be101aa028ca62978f0fe600c400fc15d003d07f605b80372e7e184444986cd083a1d0402781fd01aa4c9426c872d123a13dc0ca970913e60f1c75c40d58e4a03520f8cc8918d60a6463d41eb9ffe14e4a2a9033087502de3a080b703e207ac01b804f030e4f5417e8ff70d990bf60c386111882323c41c42cda49a06aa05bc037009e02dc0c3401f803e2ada05bc1eb0e6607ac01b8877015e10748b381f127aa1e3435387c7041a013c16c872d0e5e02dc3739636816f1afc35a80370242098428685510c2a20442da85950b2623f446c86df1066441c95c8c1f059a19241fc80b715890b3664e822e84d35bcc3bd41f183d61cb4399804f006e061c43187c710ee4f5485280af0f7107ae01b804f068106963e3881522ce1ca40f840e58f8e08343a980ab0f2a0d9c7eb80050b3a140c25b40638da616ba027c41d009e018c11d803701ca06941438e7d006e0b343ff41a580c600dc02785cc81cb013c0318e8f006d02ee234919f00565d72031c66d03d608ec17a804f0412107401b86110e5a1cbc35d82690f2644e403184cf01ca069406a80ba834b18441bb8309061611340d58b4111b103968cb81cd17f502ee05d96490c5502ee1ac8861260631fa031c037009e07ac308872f04d21e4c39687410476091c12482f5083a0b6405d84d100c60bbc25f81a501ca3a2c7438d2b1af2046c32440e5850a03920d2c41d1d5e2f1c32440e59aee0b346bf40638996134401b861104d21e4c89c866d00c603940d295e7219e417c27594c502aa0c820d2c0370d9a3ae474882851b11065649a83b50a422bb2072c34d036a112407296370b1213ac0aa832120be140c0ca8ecd006e069453883c72ee506564f9814a80c7132c268879322721aec308866d04120d641bb8397032a0bf41809113029627cc90e850709ea018a180c44923d2060217ec55d029e415a0cac66d04121b3482f96730d921a142828195018a1124a6291e9029e06020cac5572c6e15a405485fe817700dc30882690f261ad410480bb069a0ec41bb839705fa478488485890b16168c378808d0d1a1b3424f84e30a1a13f436f83ef10661d1488381950c46531a17ec03705fa1b3424f84e309fa0fbc3a28031176a4b5459342fd9b125d34168c7131db102ee05d803684d30b4401b41eb85ea013c01b81eb0e5e1d04399872d04d20b46023804300964d744984269806e25e433696ed0d4a1dec89c8d891142435c17e854f190508be39d8f9a83d70bd402787c3006d02ee2bb8930809f0bd401b8247009e4a3c9d6823b083a07ac1bb84eb254608bc13494cf0176361a134c047069a4182117c037083a07ac1178003009e096c16c8741117a1adc4fd95dd15d108be86a881483d7013c94793ad047607ac75b8d7d083a00dc35b836927122afa0f5c03703d6))) (q (ReplayFast.packedGroup 6 0x161424a80270aae47d42f585db048e0b1c0438c170e5e139a016c1090aae009c8fa848309a6164c01a8353202200b463d8c0d183e586462a402d804e155c8fa84d30a8a1344016804f03e100d6013855d20d2009c3f180370aae47d42698c5518f60de460f402d805a00d44ad427b803e5572062c58f0aae161401380c504f6021a084c0270aae04242ad91f5041217b434b861c810f155c638890f0896021a084c27d02110b1e2c785850a8a549a13ec209004e155c8fa855b0bda163c2c885db0b0a1cd404680c508961344043849518e208f444c868c8213155c084802682db009c16c804b0aae47d433982090ab615742c2890f005a30e426980a50036237417b8668821347d42f6871a817f009c35a804b0aae47d433982090ab615742c2890f005a30ac26980a50036237417b8cd2806b30e41498c2a805b00b43a48cbe805b0a4414e8cce804f009c02385570aba164cb848180804f042401385ef0bda163c2c885930b0a00b41a7803502da124c80880bf18f609f41c3824918e20ee44878cbd047e036cac4839b06fa2f7c52c427d98f602fc01a802704fa30ac043829d18e24eb4667427d98f602fc0168671004e307c14e83a9191105b6084821d005a00d40b682470ce2009c3bd8cd282db00d405f8247197e333c487829d070e30aa05fc21d021100d608482d9006a02fc638816d058e09f410e42c78412572415a8279047a0b1a0b6c109017e31c416c8087043902fe01a8109017e00b433880270b1e16441c3816d18720d6c155824b047a1dec346416d8ab6163c2c2816d091a0bdc61f416d89161b5461b4035821202fc16c8027006a0e1c4ad93ad18720a4c10e4035821216142c7848f092602fc16c8209006a30c410e890f11fa248c49e4035821231c413c821c805b00b401a8c92805b00b4013858f0b0a09241578493026a5cfa01ac02d004e11841a18c5b198a05b401a87c10eba0c14b9f810b076a025c0968c1127ee31321a1cc7b005a0e1c638827906850e1e01393a8868700b4182c5ed0bb60ad439a416f8d1a5032016c10908c208242c7858502de124c1a18387005a303c47e8c3e805b256c2ab80bf18b6075c56c802d06090e1e2c2858f02de0fba1a1c5850b1e05bc24986670212009c2088343004e04242c2858f02de124c3338387073a0eec4a04411870e0e744a08c430777303c1d4d41905620a14638438785b20e1a0b7c10908c2091c1dd816f073a0e1e1d480bf188505be123895b0aae2b640b78305959e0efc10e416f8aae2b64123895b083200b61ca855715b20c8c6158cd518b633140b6802d0f9a1f4c3d78777060a05bc65e8307070d0eee084824708fe0ea42ab806e87530e7405f8343983a158461a41098aae16141dd84112b0e0ea401e843b0f8a1e4c1a181090a2201bc1ef43438842107460e8343188510ee2ad8557087619c4385443b8776561c01b83a9004e155c04c8097033e353c4a0843b07be2e540b288eb183911fe6348c4303ae33ca1d4c47f006e16142c784930cce156c2ab870b2b0e51d42ab83a9087603cc49f8b9888ff16142c784930cce561c20883bb004e156c2ab8593010e31c4808870b275a04241d4806f1a9e0f2455a443b867a0cec63443a98aae2504adf83a8863b17bc2f6855b0aba0edc1dc84050639108663283431a31107614a8c5b06863352208c58f0b0a091c1f7c24909250eee97c858f0b0a0fbc24986670aae156c1dd43efa5f2009c2ad85570b1e1614125848d026e5cfc11083bb8e16303a0cfc38d01e5009e01383b50a6e17ac2c785910bb616140cf84e90776124c1238087047a31c41ad86cd0d190eee124808718e209ee34b835a833f009c1da854509b2067c1248c17121d067e1da84d90086009c104855d0b1e16142498247121e0294a6a801a813f31c4043c087186209e46154087850a09ec65f40278bd6176c01386c309d1009e104855d0c6e021c1548c71056a00dc1da8545095a11842ab855d0fe6027c6448c8118aa303432b802708621f54411819e813f320410485570aba00f41258181190e315432983bb013e305c15795c918e231d41628c46813f320425685eb0bb613a460f82ab18f631c40eb809e877703640f843b58b1e1614247824b09190ea60908a6b01da28521ccc5572cb10dee0798a3e86f3075c19d83de83e3155c2c78585183e31ec14e8285052232246388c75018a091c9ea8c0d188e04341248c0d1902163c2c28c87092611a472a40d981b2010c60b875918e2311c63d827918ea08ec1678c6e81b303641bc874b18f503660f88c1701b232221bcd2eb18e109fe13f828c86630cc414082851c610cc671c82971c550bbe2948535131d0a2e38082b684ff30ac1458c2283cb09fc01b40db806e036c9d681e5003e07ea13fc4010f19098e0fd803683fb09fc4ac40db8e8207f401b88630f161e1c0f2801f056e19b4399872d0e5e00843bd86a505de5d04198836901b6098a1b4c2b7006e4d7402580470c99036e01b9741056e08ac1b480db06cf05540a7835881b70adc01b83670242060406d436786ce1aa21b4d3cf226a04f412b806105e90d9e2c485bb0a9603d42854331806e0794614878b0f0e218c15b866d00421a9435196370aba04848fa91b901b5098e3c5878710c60adc33680210d4a1dec0a1814700ae00f404b822b05ea) (q (ReplayFast.packedGroup 6 0xdc00082b704ea0ebc3ed42758342000400f82b70d4e00dca028109108100060d092eb01b6000400f8037280e1b1413b40018002007c01b85e1075a09d415b43ad8bea17a42f785e1075a204a25bc34b1c79068600f810103420e9417e41a1803e0682259c1790b7a234a249c74704e5122e2c7855b117105a60b4806e8633004499d819c8137026c29980711a6d07260e481c51b8d07260e48a8a82f305e445341b98372066c18c4485829e4dda23fcf370a520f0a22dc38d08b511be1c6963283bb46340ee445b871e283221dc06f1585108606688f8883b107472283451df11076197832d1c6510465cb8521137d10261f98a58851b03cc14643ef815e40a21eec7030dfa07bc01043bb8172181440d92f7085e12f21dad433200a5c9a1d4cf3f0502372a1d1cf411a8e11a47a2438785d60ba40bd43839fde064a1bcc209041a04021adcad50a262b5a134c5210a662f9a0bdc74301ab05ec06a8087133e51944c5417b931605ec4e680d525aa267a0bdc17b0b82182caca850d04d2279c95190bf00d6056486592dd1ca905ee2e0860b2b2a143413486130c32262c43883dd2caa26fc02a807d078a276439283f5127605ec9c181ef011600340ed83a300e909a62e0887b1ffe24ca0bdd6552589035643888e702f6035413483610653102428f426991ce03542e0898b02f627641c18871139a1e24951860b2b2a556c2b640d582f603544ec417b870e239c1c289bf0c1621c40bd85c1032e25f4aca80e11fda2154b84852b0fde279443d832913d10356043898b07060e5406a83dd06b6214446b916281ab1c1c06a417b8716021a06ac60f1316185c47380d5287a444c21689e706f21ad40bd83831d46073c3929637093209a41c3d0d5139909a630285b91fda21443eb84bb0a1a189a0bdc98b11ce035421c908f02f6021c1348ea3037e2cba134d08f02f6021c0ba83792226279c3028871287a01242dc8557038a15f41c589e9139a18bc29e924d0e323fcc39682690af50de688989e70c0a21c4847943d0092183c7f7873513b217c40e283830afa05d44f4862f1fe10356473860f131627941bc8fef13b20e0caad80d4870726fc1e2818a81ab183c39a87230be23fbc438908f287a01240ba821d124e235c16c8d99260227a4286862f01a90de6847943d0092155c23784cb0d86512475d435ba0161e1438e81c509625d94b9394330b56279c1e380b50de610b43ef4343a49a022a182c72f057d0a360368a3f1096207c4df406d80da0c147ff828d17290c160368b971726113c28c86070c320254aa389bf0b66148c08987e50ba21c7438a92252ada0f52036d5390b7221ec0368b0307be2e543b589be80db54e400c83df0b72181c2ab86130c32065ca2b887b291e26c45ca96111f8605cc317801b12fa5bf422d85f30b42142c341805507c201b4402428d8c3202544df84ad051a40ca036c619012a26fc256903300da0a365cb854d25ba19f45bd406d8b72209c1108619012a26fc819850d16de2e4caa3875f0b661bcc036871484ff00f48e7427d83de1c2a0f8cbe50a2a2f9a020c04110c21834a1c416f821609ea0b6c1392e7d042613f828d05220a5c64a40ef924e036635686a1020103164048c04810f021c4b5896901da25d43a0897f0006590a05fd1130e5e1fe2043c96901da023c4ba874112fd013e383875e806b00d401382490aae1b746434035809e021c062803504760ac42f785910b2602fc39f837d01b252e420383eb18fd02fe05f8557004e411449f40c5809e00d415881f10b0a163c2c885930bc6030412385ef03ee02fca3a80ee810f00d412380bf28ea0ac42f78593018a021c9ea81f7009e07c4077cc1f18aa303463d81d7035a12aa062c035048e02fc1588557004e411410485ef0bda010c97c823b0fda231c05283b9069e24fa043c0bf006a0ac42ab8027208a31c43978941050a30d40438c1c817f091c2ab855d008e582c0c04035806a17b42ed80bf069e1cd205fc557181e19c4b2c40bd81da3a5c81b8ae2810f1584621406990be0aba01acc89047600d42ed85ed0e6a011c2ab855d06a6061201ac2470bd6176c2ab8027208a00d427485ef0bda51d403482a318e20ee40438c351862307461788ef073606b483c4087806a17ac2ed8557004e41142748069181e51d42c8859306fa021c05e8c5f035a305205ec03709720874abf8382810f00dca3a8087043a0dea043c6710aae156c191870a80d351d42c8859306fa17bc2f685eb0bb601a40438365017a56fc14e8c1d035a23ba05ec557004e41145048a5101de02f461a408799ae0a746174069995e0a746134035806a0abc02182090bde17b42ae858f0b260ee411d80a50036091c3f68068806b0abc0438c71006a1d3c05f828719e60abc0438c71050e092462b40bf8492200a01ac08718e209242ab8027208a091ca3a80bf19fe319466c8d0f183211a40d680350736296a05fc2af050e00d2043c2af0086082411d80a50ea6091c46340358492155c01390450b22164c6708cd719ce091c11d9475182656fc1be8caf08d20d94527402d8b1e16440b74027821200b401a80270ce6156c0628249010e0bdc677816d017e333a0b6c29302d900d601385570ce6156c10e870a805b0424013855723ea08242f5855d0b0a00b401a86c31a06237431b40358b1e) (ReplayFast.packedGroup 6 0x1bc8618b0281cf1b0c0ed80190c6e007401b80e72b9a55da073c1310512024436181db003218dc00e93c52e2a505c14480d301a202d4361803725222f5494f86251c3a039a098c28901221b0c0ed801d02020b6406880b5006e42b40bf93c5026238740fe874282633874098417f8d86076c00c863705120074048810102fe16f4abb41ab867e0cec781417fa15a0b6406880b5006e3bfc098c3df06f603cc4df8b0317260a345ab8b9a81231c940e78130803b007436181db01220064069907b030a032c259401d82fe024436181db122a007431b80cb01a6145c0d5837d03020a241ab82770e120dcc1c0831a83570e5c31b401d8d8624540bf86170122076c06980d1006e083c323864b02b60df438381971ffe07ac1bb801c81cf03cc4df839f17362c0c5bd932307ee039c93e417f922a024436181db01a618440bf828906fa06ac269959483571b0c8f381db01a602440bf828906fa17043098fff03564ddc1a897150bde0e5c31b910d0d86076c04886370c82117c32383510dfe034c1be80d1006e06c42d082330e210e5e2e088d283571b0c0ed861101220fac26480d302fe0a241be87250c264514b1b801907e2021436181db01a602440bf828906fa1c943089145003213dc131417f879e1c8439186c3006e10340ed81010122034c065861107d6134c0bf820f21224e7431b81ab287a19d482787f3049a2d6a0bfc6c303b6184404883eb09a60f3c39183b101a60e5c1bb8019030a41ec1ee817e87d740ccaca87f286ef1b0c01b8fff03b6034406980cb06ee21fa1e7c6c303b602441d88037081a032caf4861301a6184438d837d2122565458c8489072d0ec636181ea81231b0c48a81eb01210ebe1ea83df01e626fc02a82fd24f22c0a1cbc0370d9a0fac2058ec081231b0c0ed80d1063200dc0a781512e2a1b34206839701223b021d6c3df01e6023c5cd437d9b1a060200ec6cd0026190400e970108be1c442e091372d5616841d883eb19f50dde383823303360074213423384660df4387851b06ee0f641d680ed128a171c0bd43ad9176171c42e4233841608cc28d426b806a09aa1d3c0ed15c50e763e392a48727118457d43698cc624621b2c0ed15b909c682391f504e241aa199c137279e0afa06dc0db1f6109d607685c104ea263c304887b1ffe56544c889491ca909d607696ad10aa15bc1f385c90c165654a978e5504ea4b744c896ab01c257ba196ceef065a3d62188d4070d8a2182116ceed04f208b2184c12b026a2122103c41d066506b66e18e1a82d706b41b282070eea1ed40b580ed07250bf6076940e85af16b414c829d18450a562de87f109ed0a4625083ce84b30bc412c428f8a2e511a0bfc17f12260612145c6eb092509de31e863505e61c6a13ac5410a7a3952138c58b255509b60aa85f6802f005c3e380df0e5207442fb42638b8206f2101c7c701c507f6079806c83cf1b340fe41e58a92151c22341d580de10ec1c48ad883432ffc3fb829d050e369a07bcd152e2e334a06dcf69052a372a050c6fd0e06008203bc0a10eb203dc00d407380e61b5c47d40739f4a1b547b0402ba9c642fa00ac015005610f41f686908057597414982791ea9007e021862a8003007c03981a10002029449086ad1d4100060d0801f006e0a7c06d84d900023a54b698e651d0a3acc98b823f10b5000600f8037053e036c25681a109b2137400096df03aa09e47458e8903ce34ac08f8467005639d411f81e4805700ac02988df00ee1d543ab87a30f9e080c314843083cf092c0f2c6d91d19075600f80370342075411e8e7703ca20fc6f341e5803e0b3c74041d5806e007c14f81d5047e3fe422041d584ae351475041a1803e00dc0d081a5834a075414882851d010756ba38e94834b5d146bd41a1806e007c0ca8c21008200dc3998838832b307c63a829118f501060208eb71d3e0a446c3404180820a7434e40419d2a0a546be4003a3ea3ffc82240018082055400080030086083c051801b006e036c00f889101f207541d3841e824331c44a082790739010600192eb000600dc00080db0e5e241426f96f1024219b406d84dd003e00dc5bb893f060231cc13c8c768063132c26890572c6e009c946400385fa1cb400087330e8200dc48280db0e5e007c0d08793034a30a404f8041060e0c2400184030062134482b819503aa02a40a1810f108500c60188036834b00dc06d87330d761cb41d2826d2c9244e440941a1800e0b5c1b440418e6600dc00080db0e5e007c1b48793008200c6018828b0241010601b8001003e036c397873306d21e4c04f8c2907b21aec396874109a2415c0aa83a7064218f40ca804103e61b2449e82df1d020a146bd404183aa02a40204195a32a516c82240418286043c04393f3108646cc13840318c1a246a000c0010e5e007c14740018342036c018860d0aae000400f80370082079c35381952212161c20f8275074a1bbc409419589ba07ea020c0db0c1a00dc02081e50349010630b80db0c1a155c1078037056e133c26e84d92de244242c693f922624e7420f863d0c861bbca62804103e618b40a286d1293a4d12018c0010e82068400f8263083e065497581e7080609dc01883110fe60d7a018c8cd0062225213bc40108060c6a13ac41f074a09b418d40018342036c00084df04c7007c1314001803e))))) (q (q (q (ReplayFast.packedGroup 6 0x35443c482db0ad904c6016838d017a064401640bd8c32019203ec00100fa00b4076838d07bd01f601680ed00fa00b407680bd21aa580205ec001228a00b40768e97017a182c2e095950a1a212c72a8389157a4a8c03592a6817b000401680ed017a2b8203eca0f072200b60008131005a39540f8945303ea062c03e8a6527962f9456995ef031a03844be8bca83e3000474b802d109639520c5c00107e60fe418c407d800200b472a813115a616dca328b2903162fa43018163071e2e4c03e8be501f205fc0f8842d0aca1fd48718fed04522eda0f8c5470c16080c18f407d80022b4c098802d1caa5194594945300fa07d20c5c001026200b472a8ad328ca2ca4a2981f52b822f9403ec18d17964354231402d80022b4c1468b29005a2e4c0c583c517960e14188402d800201f41468b2902622b4c01681f501d607c413482e5050e2edc114821710aa2f2c3d683f32ab60b5410e825b02fd0a1e00082e501d6460441486df0d6a182408583f91fda21543f787ad09e60b5424c825b01a6411410e822309d255741438759189d07c6000802d03ea03ac1468b2917ca07c433e9329176e1fbc42a8229800245c410b8bca805b0004169828d165204c40168725039e1052016c00100fa04c45698bcb2ab61b0c3df8bc90c6608a4065827300590b4e181800115a62f946f9807d17d2042c098860b2b2a29940b191d705a6388a181c001051a2ca409889450c4a14e418d8bcb042e2edc2958302863700045f2807d17d20a345948ad3128a071438e917110a214ac2588a6486332f2c188d0d5176d01f60008ad3051a2ca418881a30262251403e95ff042e49340ac8bcb038a45c4aad83f310a221543c2876f0f5a15bc8c28be50e1208741b987c9290a07d203ec001051a2ca418881a30262181c085861915a62e4c0c5807d078a2f2c39281cf231a10149c184ff07ea15d42e54311800204c43038557051a2ca43098ad3176e0c448a296ab20662e4c070850d0f6e3fb45e588550e4a073c85987ef2c6e13e424c84f303e90c460008bb706070e2c532428d800228945694131800207e456981310b063a5a13ec391141d08ce07884f083f300041d38bea83eb000448841eb82c60eea0eec72511e100f601c803d057d04c60008130839300042908ad68387000456a808f0849070600094950a5214bc1b241bb80020eaa05dc053017500760008209041a00720d8cca31e1a328426341af8002101a06dcde31b7a0a4c06d418f84121b3482f841b011905fe000801d803a1d0a074c55d03960c0200ec01d005a133c26c872d0e5e00cc00986110c4e531407483eb02b904c65f5808f15a503a689c814f102e0d7206ac0ed011e0f1c0c440d380265574b6c4037893e59ea019c033006e000400980650c324f2c03e845a806700dc00080130c22034c397872d006603541c383491c5a5cac25b40d586220ada069c033020101960008742806f00043a180010026186401b80f307be01541f0806501a6035424f81e681ab4f2c06a8b03063a512206ac3df28ca0dea069c019019e04ac064828f035d01960098001006e18641ef805507c203cc9e5837b056e040436284cf2892063a01bc0130c2600043088033056e040436284d909ba1cb47e5892b01e6227406a84112ab2197a019c27b002500b69928012803b061c009c6c3002600cc00e8037095a00b446a8064805b1b0c0ed801d002600b406980cb06be1b0c3ee80190a2e07e2016c01d0d86076c06580d1006e03a401687430b8207ac94f8102805b00b438383230d861bcc01981db016a00dc0bf8d4f0262077c2049433076a1fd42ea90e30e6d04c600986c3095a04c20bfc02d06461b0c00984ad07ce04c67438e671d7e2a0410a402d8d8600cc00e81db01a202d401b86111dfe00b2074c6c3006600740ed80d1016a00dc30880e9026205fc70e802d87aa0fcc016417f826200741aa413181d21b0c39586f3002600cc00e81db01a6032c05a80370c2212b410781310e0e05fc032c0651d5d05fe1f381df0812353c1da81c103ea0722098c6eb11525b0c81f81dd02aa204436688d51d8103a630886c303b6034c395801d0066004c074820f09ee00dc8b0874281d30d5439580d301a21b0c01b8611003213dcb5287430b8218640dd8e1d01320ebc0fe929323cd0246318863d04f9019675f8e211cce04c47434013803a0194361810103b603440198091122a57fc89c80d303d63ffc3668319123e0d541af945f0c6e0db41b8872b0e0a4a441b080132d1e11e412686771daa3b1c7388e7f1a76195c4d340e7976e36645dd4091806e00cc20640658066019401b840c80cb0f64019801d0d86076c06880b5006e18443a180e9005a00dc36181db01a20074019874303d60c640748e1d207e240a016c3df01e626fc1ea837b038a458c42888530f0a5c9c03790ad173a2e4a009d68f002611e4016972500c900ce0488395003a1b0c25680e71ce20c8c0bf803281cf00dc36180e70d9905fe3ce87a10f7a1d441e98eb7066e3a12019c213042a00cc712413195020c0a073c1eb0e85019622e85a100ca1a32048c725012207441db83d90d86076c308855d102200740688101006e0b6405a83191dfe0f7c07989bf16062e5c20881c32959024636181db01a200dc144809101ce04c4379801d1dfe0f7c1bd80f3137e) (q (ReplayFast.packedGroup 6 0x924028414389e2009475c883103ca1734330814283cb003c01284f100a3105425d4025804a014489c873318f620e2012cd7d004a5d4a0a1c17f0ef501461a08025801e13c401282490975009628684f105b2084401286b500a20a843d5882b0dbd01462788d31004a0144124800f09e212ec0f2830f0266050a0f2c66d005a09ec09985450ef6382a028cd31004a19b4028800f021a021c10c81e50976089c01685450ef639e41678f3c844f003c2614219804a13c4399826a804b34c4028800f03ca13c475b84bb0986009413d802d0a7e1b347d14025805a09ec08581330a7e274432787c10eba08640128df68433193c3e0875d2d7d079612484f080a308ec278400f861e003c2788051008a04e4032903300060794332946903cf13344ae41e59d6e5664418882f0da60f8a028c06503ce003c27886b10e4a01440258673049207945d495992e22111a028c1db0efa01420f3c66f001e13c40f387e3009609243838ef1252220dc2a295b70d9a56620f3c00f0681014675b8dc905363c22007c4f500a2061c0078733061e411c8128064801f014400784f1086a05fc12481e68407082409f800301ea06ea0f3d58d00590146007866b09e2506421a84cb09a21ccc9ea85571072184c41c86f703763392007c66b001e41142248443000e008e43b817e801f13d4335800f09a2120451994a523ea008c73284f1283233b415d84610caa079c6b8830f021604cc209872f00a20ea41a5821883cf33b423084f106620a040f3872f1e7d079e14096e90f3e1d6cb5f8dfb026609ea007c35f001e13d427884db0e5a089c1018ff7099653140f3872d041a1a9c60d878d09f244e48d8400f801e17a42f7835f09b608ae39686bb108205fa101d3d502fd003e335835f09b61cb421b84f5001e08aa046c01b10925e02007c4f104920b7411d82090e5e0d9c27d8203011a11343788727120a003c00d81cd035e4c0c117430f84f613c2007c72f06ce003c22b830f0a7609ea27dc72f0bd217bc278884f1afa41ccba644f98b1e156c193849486bf13d433584f10ef65bb4a0c94a523ea1a949d092a50e5e107430c8e3506be01541ef44f5808a1374335844b10d6037405180a710c60bcc07240e9829e0c3a03bc73301d201dc0a284d910ca03743968b410971107620e84110a260dc61b880ed15d90d66975817e861f1cbc0468359061e4fd2277c2f309dd13ce6c98c1a89e30b7c74a44ef8c221cd21cec77907390bd617a822a89c71cbc17a44df8e66042226bc6110e521cd2261cd311d6a11a475841439c1211a4703410f8286043c043413d827a4b8c04344299f521b5c7b3419d83160f0a041c18b146101760ce80c7026e00e42148517010601740fb94b3037512fe11a80dd07d31ccca0386c507d112f6a6782932ee512ee2488781005912e60ce86f486b70e7c28c835b0a3a00b47ff8328896f00b409a82f1049a1a544844003a066000a255c5ed03b1124e234802c82130adca028109107112262ab93c6883f09cc0ed417b88a600b2043c08702f50fde8df871484eb1a3c34a96a90059021e07680650c160e4404382752b2a0fdc28696fb0466562a1d5c5bf00590e9e20f83ab0a6a0e9a1bbc37701da2a421b2ca1101da0d92192cfad067a0c9419d8fc11f1e424472d447f820204d40ed442f872a249a073d56922ba10bc1b281630635000600080e684eb000413a44798002235206ac00101a9034e00080d285fb000417e43ad80020eb2237c00108fd07f600081fc88c70004afd445f800213ea22dc00108b51176000846e84d30004134435b80020d6a204c00108110dee000837a82f700040bd406d800201b221ec0010e7110ee00088e887bf00041ef4433800212aa218c0010bbd0f0e00083c2884b000479b441f8002234220ec00111950f5600083d4849f0004127441b8002232220ac00111591046000842482cf00040b3440f800210ca206c0011c5d05960008164881700046ed4407800238ea201c0011b2110060008a7687ef000474e43ed800222fa0c4c00103110fae00087668657000419541df8002077a1f2c00109dd0f86000894c87bb000447243cf8002226a1dac00117d90ec60008b94875f00045dc43ab80022fc21d3c00113cd0e7e0008ad6872f00045f9438780022e5a1c0c00114d10dde0008b2c86e700045dd437180022fd21b2c00114cd0d760008a4c86ab0004563435180022eaa1a4c00117990cfe0008a58866f0004497432980022b6a18ec00115750c6e0008ad486330004506431180022e6a181c001147d0b6e000840c85ab000454542d380022c42146c00116390a1e0008b0284fb0004510425b8002103a114c55d002e0aa2105c20b0412094a0f5c52703d5053e0a787f2844f07fc89c905684075c9483f41ff8aae009c82241f980022b340768bce813714e404d802c83db026401640f187ca03c428e925f03da1e5ca8a85810ba628ba026cfff005900ee01d804c83eb114c29e85bf1fe23fcc85585eb094a1b24341867b03fe447c01d928283e3127c952802c83230f24079418b8002212a098c695005901f611382be805b000401680ed00fa1fec74b8131031609f203ec001005a01f40768ac91caa513442b838d217a0f7c1c88a0f03162d9474b418b8002065c05e81f90c1656542e0802d01da01f456488bb0652) (ReplayFast.packedGroup 6 0x489c01b806302fe12b4018841509a2151c9f680f90cb628c422f8aef15b203c45754051806e01440314025805a004434a8024802f00dc031817f048e003c97c87e30f1e06443c980bb0e5e4d7400b40af9d160a146c1406380c6092405d80350f0e218c33682f3011a1dec01b84510e5e0b42046c043227221ba031c0370022018c3c8891c80c7061c01bc01104f600dc09c92eb119e00dc3d8863325d609ec3e393a90086257403240378176018c13580bb115e018c046800f0d4e00dc6208841187e0a5c654408d84f6091c04b84b680c709ec00880630276091c1b54063817622bc39a8037001e049c3a7823b00c644e400780bb0f8e037c922808d053a34e47128eab1cfa0cbc0b5408d801e071c6c34063806a0b5a01bc011017620c43be86ad27be1c94420827b006a00dc1b582d70276003a01bc27b27be02ec3be87250d5a210401a876d016202bcb1b80310d9609bc17b800710620044a0c82c7005a4a3409d800f0d2a06c414b8c36806309ec018854100c900c613d8031006e0044031812f27aa0e74007836b13de092414c829d1d95018e3e386f6806f1f1c095813906c500c613d8615002202ec018812b0272219c031801d093e033c0bf8559006e0bec01a822507fe0d9c39782b880c709ec018813910ce04ac30a80bb001221ac03180350086006c826886f28261c8c05b4063806209ec09c8011123900c60188249030d00c613d80310a7e00b434a8450806309ec30a801103424e8410482470cda018c22991ff092209fc2c682710e5e58840188ff7118a0bd2031c131004b3e946eb82851e95005e714865b07b5004613d8017002200b4292851902da008ca29819c8047108c1da40178022143400b8251011a038c26b876d0046018c016850d026a04ac067800f2ca600940dd866f03cd008e286801704a2038c26b80110176008c27282910f61038e046850d002e0044016817f04be1434060c00300c90236286801704a200442798051849205fa00bc72d0e5e005a011d0450e0e1f8a00bc0170022143489c802303762d4c24f85850b2616442c780c10a09008e05d8017227200442868489011a09840288023006a2d4a046d5eb21010146008802d0a321a5435a850d05b202ec130802301f20ddc2e78de4802f02ec2f785e9002e091c1154017802e008c00b85f30022143405d805125f208ec1b388b310ce0c2488e81ba80a317cc008850d19ea1f8c02583670405005e2f485ef017614340548fcb027d004628680bb00a209ec04b9139002e00440189025011900c60bf82490922137413f80bb0e5a00c2046c27b012e1434028801702fe0924248801109961f8c13f801d011a3fdcb10911909c5023613d80970a1a014400b817f0492124400884cb0fc609fc01a800f003a10fc0e194490ac6074422b90410302062c397841b228253c2008c051002e05fc13d80970a1a092424887e3001e007405d82510022340cadb8ba9171e128439a851b069e11541dc931303850046028801702fe09ec04b850d049212443f1827f0476003c00e80bb025640947fb808d0386004418681dc802f014413d80972272007428680bb0f8e038c21b80170b0a164c2c8858f058e13e406082430d4e0944463401780a202ec3e3827b2272007400b883901be1884a24902503160ddc28e84248387093c28e81f9078e0efc1cf405180a207040288334836f148429681e501da0ed2028c0bb204a0142031c0632eed014605d81b7083a48f42f985f10bd6114c30a850d012e04fc3f48051238a123a0dbc41d01f6014205dc6110176182c0b681b70c2202ec30585dd083a446402841b78e66183c30881b723ea02ec286860b010e5cfc0e1802d0082091c1248490838714c429384108383021c1d3852d01da0bbc20841b7836e1ccc0af41b78e6602ec30586110bba09ec286841d02da4a9491e94a302560f2a0b6c02d0382149420840bb817602d439983410e6205b4124816d0e6602ec1238939001d05b605d80b5054102ee399861101760a3c399861102da0a7c0b680dba752057a05dc0db05b202ec305860f0c2206dc56c831b06524ae435b9356836f08bc305860f0c22103c35b8a790c1e18442fc85a505361ccc3988159036e47d41a040db8176182c30786110e660afc39891f501b60a4c16f8db9081e1adc0e183c3063629e42b093e28537023c95c92af2006202c1e185d30fae1302149cdb31baa0a4c6e040bb8c2202ecb9f829b05431ccc020429b817609ea14ccdd31a42375c140c491092502ee30880bb050204e4399828f919e4ea415c428181761ccc0af86110d0102ee3078611017629e435b822f8e66361a05dc60f0c2202ec399873106825d248fa81b727321db46c440bb83520ba4076860f0c2235f46c18d7b0e661cc41e4813b0682361c1ef8d1b23ea08ec35b81b71b0235dc1a680bb2ec23612116c967010d089e29e802c843311e416d822c8423170c01641e58a5a148457241438c26181c49d4137950e03b4169405d857e04dc0a18ecd057e057c068936106f201741084143857e057c0689361026e040405280cd06f2050c1088ecb1bda3a6c36a8ec9048a0792108c2bf02be034402841e5859239ea0a1c517051e1b3a028c18b08dd0096012846b08ca350414c8d56804b009414c8f12804b356c2338fb6801f003c27880250286))) (q (ReplayFast.packedGroup 6 0x49ac2004015801e00540da402787f602b40724015a3ea411c2dd88d30029009669d81191b11005610491f502f2404c02586731de2411c2dd800f0012403c2cc8015004a1cd4158813d015221d2012cb5b201e21144348209001217c42fa87230e4a1c84179832708c611e48f4802526260192012c0871a660a8c11d8879016500568fa90470b76003c422900f041205e402586731de24b748098009055e0ad40639363014e0a547f787230e42118c23c8327082e095ca90832b1bd5003e00780150132411a00fc1ab1c660ce47264015801e00fc00a8099243d00560078015228a23fc032860b2b29005600a95fd2eaa120c00bd03300c9005600a800f007e120c47f84470c1e18d47f7892907be03cc0fe83ad07aa0c448e88286802b003c00a92370c1e16f400f40158132003e01f806b085a00240078017004e005441b844511fe18c431a866f03060094018808702520b6471a83df06f603cc1ed83b10b5614b4abd4031830611fca5182650e8e230c1ef80f313f20f6c1d8838702ca144c72c4025812e021c99581db004a38d41ef80f303820102012c7dd0c26182c3588fef095500563078557004e006400b800f007e00c401a8483090e022400a80370e4a3fbc1f8893b202617dc0ed80b10036009402183130801010e0438e1d07be03cc020d1d7076100de00b803f001e00c43078035090600540448487004e00dc0ed893b1b6e1cac9a740378c1e00542ab8019006e010400d81d9039611e416d80251d79010630780150aae1cac1f740378c1e155c3ee911518b2076201ac017001e00fc223921f2e5233ac3198fef083d00c600b93af0012025c1788333206605b44794027802e003c01f80092272009c223921f246e18e41fa87dd0aae183c392803108fe0bc444f8081014a127402e4031ae5233ac0ec81da804f003c01f80270c1e3bc438287e706ad009e2438483003f189c0324017abfa5d542dd80170e0e34fc89c847b0906155c01f80090d823bc435e800f275e4f5c00f836f059a052c01290250061009631381c0803f025c3968d3f004a0c8400f90330381007e383815b20b244e42ab808903c60fc42fb84a70d9a007a012d1390b7624ec043870702b641642ab863d0dda41ac02c81a703c607341f780fd203606dc00fcfb90e263ef200bd75508f6120c01f80090d823bc4afe872f080216ec88a801700320024215861f0d7a1cb489c8976802f0064004842b002a41ac79d8426802b184c2f285e70bd218543d4401187665892007d3cf01810026008801700820054052800f0012227200ad139001e005c00881010496243c00480bb002a1cac7e5889c802f009c3c680170022007c00780bb0e4a00943369139006a00dc04f91b121625bb201bc1d3227219b411e825d0d4e02ac05885f70b22122c032866d031e1dea01ac877004f004400f81a4804b004400f84de802f004400f800f0176005a00fd2eb001e00240438011017600d400e817f09b213742679139003e092c2c7802718e25724282802d004a0b9c13c826919c500962f785ed198a331c23288ec801f00940078009006e0d64b9f4037801e00440af4025804a003e01b8011001e069201bc00f002201040078011006d00e669683d7023635ea01bc8010279003e004973f001e00240438011006e44e401c84d9003e009c1858533005900e6004808705d600dc0088f28806f002460b403580125cfa00bc24b021100260088009002e0a7a018c16d2946107200bc0090062005c00880da802f002401880110192057c00b80f9006a135c3a781b5008612f40d640358012004414f40178012004401880c906f2154c14f801102be44e405d8228801300c400480c910ee002401886bf0192005c01b817f25f244e42a9855d0e5e0d9c18040098062005c01c80dd046a00d433680970022092c9e891390126028c0538865001220fc01b80bb0e5a1cbc7e580e50b261fcc25c8121010500d600883e8802f00c401b8017006900de00e886a806b00d4016803702fe062c01880cf0176136489c80110d7e1da435a872d0e5e01dc028890500c256544478425146217ec16f944a80c3051400780430722062c16a83c7031223c443380610d9a1102028c18b250a5bc451882bd008710cc076840a806f00dc018801101ba010cb6c40378062004400380c9097e00c406488630022028c0538035005a003c05d92f90cda44e4b3a82f30d4631c413c86951b2623b201ac03109ea00c400b872d00a219840188011017600d4104804325f2009c01b869722720324840843f079a403c03b80e880a302ec00780310022082c248930f025a136443192eb00a200dcb6c4051802217d439282f303ee19b410c4037804e023201ac0112db100c60088041002202ec89c81a5032a20e2012c01103f5005e0528876802309ec00b803700220ae400b803702725d2200bc03700c605fc124801700c609ec01b817f048e00442a2849109ba02bc007401784f600dc031817f002e088c11d8051005a44e4123800f006a007401882d901761cb439780b7120a037c01284d10266151c26380f906ce01fc00d83f101aa538c98181af07460a146e78dcd08d2347a06ac24f0d524e6406a946103161a545488ba303a901fe424807e81bf44e401a84dd21020d9c2ac830900ff01fc3549396816f1cbc028802d0022) (q (ReplayFast.packedGroup 6 0x2c076804f072e0194304803b00021bcc03185432b2a0e04039943280c71bcc001800b01da013c1cb803b000200b42d3806300e71fd48718071a2e2085c0fc40638c06002c032800301da50cc2b38e4f0701013e001800b00ca00ec0008709037e07e4ae080870e0e444c1f980478b8e00b2005c03b00ca000400580470e0e57fc0be81750346056c31781f6808f0194023803b00023ffca298009042e1b0c10e87bf1792034c31980cb04e5011e00080650076002c023806f28a6021c07682e5042e2dbc038802c808f514c0d185c10f1242fc4d892a303ee21ec0bb932b01fe18bc0f4820902b61cbc0ed400b80ca514c043803b0002073c03b802d0016170485f91e3254621ec0ac806b01da01bc86584730691002e03280770bea00ec027806300fe0194039804f029e072c0c080470016514c0e781cd00760004a6c82b704f60d0a03fc07f00ca17bc00081a30c4a4c8203fc0730396013c0c08047029e073c0e685f30bde00040d1807f0c76116499082730a0a140c0ed81f31a8a13aa03fc0730396013c0c0800b00ca01dc2fa803b00020024926808b00c7018c037404f80ca01dc2fa803b0b7221ec00483f5009d01ce032807300ef1784a2b4073805a0194a29808705ca073c2fa803b01da0024aff806f00c61b0c038c5c707e610248da834880c7180c016869501da1ac437987050f7e039a01dc06500c6514c04382e500e600ec84786f316de00b49dc805d905a327a01dc001034601940318073290a16e42ab860b00ba006430b807108a614f4a5a843900761c3401082f32d5e539a038c001034601940318073290a16e42ab805d28a6021c30580090032185c076802d276e498c34a8077287a028425287230d7a17dc8f381cf2d5e48249ad88050b8e3574038840880ef32b462c800900322bec02496af00ee1ac418b808a80ef155c30580190e4a1cb417981d92b2619cc99881da80e7019402e806328a6021c305800900de060c0b28073005a14cc34a80770a72127c36184e10782395a03bc02d0a6601bc0b283bb00ed01cea298087003216fc229853d1ffe07d4b738077017214b46b9406381da000c1c3805d071e0e02030d0d50001017604780030002435402e82fd00a90176032801928a6021c5b7802d0a3e0f642e3400380060192020c02d0a92021a001c0030a26182c24d8041005a40941164041889e1a542d9852324e648943f2871707ed000e27686cd00c2000c08580eb020a37c2001c0870082151c004831f00060172030c0410c120004030808721aa151c07c817f00121b0c83888aa80c30104170804c8083010411983c2808303b4305800907da0004020821706920fcc8b1885310aa1f943b787ad0ade01841b285c10f1235ac2b6959480c300040d1860b001213b42db821d0f92021c81290e905e200b434a80630e2a1ad437986ae8083186400080ed00aa0ec41e290d5069100d6049808680030004032804100c20e1430c8009006a21cc04a4061800201040328061005a096c07683f90c1601ca030c08700c2000201ac0ed2ed247ac01a407781da101c1b2407396de4094366810506563832020c001071601940008041010e01cc2df8077032e02640de40779fda21542b7876f0fde182c04382e501da0f3c03b807f07023ffc1b281f50a5a3f7203fc2e5238225ec1b2407781da150c29e83650cfa0e02039c02d00c30fe42e3404180ca476c01680010d2a16cca79883b2ac20194a298061005a03b400094f31052018c35a86950b660e141c587d902b601cc22785192386568c236806b05b20b7c2168d5108420102039d453070e0e042e081e080c71a5436d90f50a4a008a030c6130c123ffc2a395c1223a00b403786950b0a163407c8009063e1b0c30190e9002603442168b8f2ad222c40ec405d80121b0c17880d1057d016615282af02fd00d61c5827c8003000401a40518b9e0312000c0010c1640940008fff010e000407683af12ce2dbc1b9403581da103421d8583026d00060008137006a000409b83fd005a010e2e38086800300b4076843b0086021c17285330002014434a91a707b20fcc859835080a3021c01680ed06ba026c64f83af106602e43b88f1680030b94000404381da10ec016800928a60dcc2d986950a46113c28c87e50f96394c38a846d00d61bcc2168d510d720106a1e8885080100de2a1802c806b03b408583e480635c24016402780120bcc0134025804a3a82013c08b0e6900560398eb6802300d400780310022411c39780652e224eaa008c2090ce6012c7788031002a003c00880270e6a0bcc3448256804f0824004842b043a1002008c00f009647d482386731de20054b1280110e5a44e401380090b76082483f861b069a4d42013d1f5009619cc77896250412411c23b906b029a00dc02f8027003500de00482b50062003c09e401184121cd42f382f308aa41ac2dd8009043a004201ac783018100c600482b1002a47d4823804b0ce63bc40ff8209001e0874124803520261cd417980652e2200c201ac00905e2092410e82a3055e0ac4104962500ca521cb8880350b3a100493584270346028408284a8806b0194b8891390e5616ec01a8401240a028485886b30be6035c0ab83b720ee0dba01ad4870c3200d41ef80f307aa0ec40c68386806b0e3c22d838d00aa0f1419f403188aa) (ReplayFast.packedGroup 6 0x5ec023409d80c239ac7598347068a3b3c8098e2280c30024030824700c20abc6c18d37013a37b406280c31d9a1b34280809f00210316124806081873b2469b82811d85018674d80090186035415a8ecb007a3a2c062823f00c103160698e9a81873a6c01e8e8b047a01861608e7a807b00f406188e300c20a9c74d8e6b021e22941ca8d83018a1e743de8eb30672106400083d0818b00bc759833904250276070810d01890186061803d1d96238c7358d831d66264c3ce83390f7a3b34030803d0139030e01e800905460aac74d80d51d96092c06940a580020c6a01ec009055a3b2c1548e6b007a3acc02d82150f3a1ef47668061a7ca0e541e9405b86723aca01eceb3007a002415490d8807b02946f6820d25d63b2c0618e9b00c2002416482cb007a0aa473d8ecd1d7a39ac02d82450ec603bc343821500363aa41ca836102921e62061c8311d9902766f6810f013a0024151409d9b0602740008e6b11c600bc1538ecb05fe1964086821b1a6e1e7c3b280c3095a003c66f40d780020f7a06ac3d7010d034e36b881881a33a2c1cd8ea88183346c6968087023a34da01cc039010d023e05293e680c312d406040558002059a023c083001e00b2006c00106aa0e4402a80d100c2011c218800d1ad65dfc0f6404780c2034c4868047011e0d541c6914507a9034e023808f06aa4fbc7ea4047808e24dc006405580aa0e2406840b1817644d2006c0d501ae05dc0b8800106aa0e2402a80350012003405b877f043a08c405880d281af00d40da40d587aa00041c6835481a700d400488a5027902c6058801a81a300041aa40cf8cde0222066c17b0a11032603780770ae1020601694690101024e0858092818f042c0814087828e021a062c13f010d03060a28086817f034404340bb8a8e021a05cc541010d02de1788086816703ec04340b1818e021a057c0cd010d02b61968f608157025427740a9812a4e92053c00904ed028e00488f4813f0254681408b8012022a04dc00905110266004871a812f002435e409580121b0a049c4610aa10236230844281131184224402d892a00b2041c48d00590206247802c80ff1204016407b890600b203bc435005901ce21b802c80e31a5c016406f8b7600b2036c4550059018619f80ed1415015645a8350808f3ab41464043870203b4509401386e603b4560400d85060cda005c0091109000e28c837480030194005800301da0034009800106ee43341c04001801a0e5400582db07e607140048047107a15040008f9319ba010c1e1871d22e218144288785095e175a021c043008f00341f9808700772dbc02340018a82002441e800b002600340e2800101da00ec02183dd04fa0f0c38e917110a212c403787072bfe50f40be817505e21e9c00780f50281010e2a08009107a002c009800d072a0b6c1f981c50e3a45c4b8588072d165224428857f01c220a41b286050bae55ac24c802d0dee1494345952e807700341e28013001603b41bd90cd050d004e0058003002601541bb40138026003403081c504ea00ec8a2804300de166c2aa86030e3a45c442888550bae15bc24c85030a1a150440e8086807700341e2800b01da0a1c036803a808700040cd80710b8247dc016800d07e6572c0214071802600341ca800b05b60fcc67d40138002066c006839500160b6c1f986cd04ea004c2c88cf706fe19ec11f824301b21b22009c6cd20be5bcc00680610c160f141e385c10002066c07693210d92191c013801300da398a009c6130c161b340cd85c126421b2435590a52b962f5c10e80132e062012030c00d00160fcc1ca82db1d5d013e41a86e0801b0034bb3804e80ab2494027403b8076013e5128086807703b403785cf124a1fd4a3291a10605003630c800b000603b41bb828d009e0154143800d00c201cc01d40618016000ca9c8376801b03b4005828700060ddc39283dd0012000404383eb00c209f42e080710a7a01cc9c180bf02860fd40f783c31b6a022c00681db04925aa2039ca3102d2180c37c827522b901c6076800b07d6021c0168c9f0b661a5441687e5092d0186076800b0805013e005800306ee03b41ee860b0002013c043807104fa515c04d802d078601840f58a3080e30004004830700f64934005800306ee03b41ee860b03361704a3b88890c7e4514440823700360f6451897150e7a171c30185a90bde214401693212016505c01383531801013e005800306ee182c0768541009e565413e404f8016000407683dd0012000c1bb883d009e0186392860b0012184caff8707287a0fd42e29014809f002c004800306ee20f41e18605000228c40b188830de61c14300915d2a9e00b201dc38f04f9002e0018001001600ec86a81f88077000c076800b00c20e040e2804f076a00ec032800107e61c748b1955b10a2087425883972bfe1c1c0be943d10fe003c0d19033226a095412c836d04625502031c02d204a021a030c03b000603b400583e100ca1704027860b0a565652027c00b00ca000c076804f072e018c038802d00c207e41f991712ab621443c2900b00e60e049e5804280e716ac21681c52e4e02d43ef40718006002c076804f072e0194304803b0002150caca838100e2214480585ab085a01cc0fc8405060e2382039d00b0b5610b43c286030aaa071438e97270bae02d42cf40638006)))) (q (q (ReplayFast.packedGroup 6 0xc600080950036009404f803d0146007c01083df00623c6403b80a90d2a14cc7868fa5068a395a018c001003600940518095013e00f433784a100420f7c48c80310a660e4c10340318002025400d8025013e00f425080190142028c337891907be38748348183029a00c200fc00100420f7c00d8611012a006401980250492028c04f8b8f02fe19942f585e50942128c01e8273003e01c403b80731232165c70e86e9016a423200fc5330726007a019c00100420b941ef801b012a00e401980710cf614cc42c807c806700041ef803500420b9401c8c2d0012088400d80951216006405580331dfa30cc22e4039801200d411080210036006401c853300e202ac019902c8073000401a802105ca0f7c00d80191ec2116c22e833d1eea40b40488032806b000404a80091216008417283df0036184415f8035019614cc3578cc7015a33247b08eef0cc61bac04b83451dba1c2c33f856b1c7d00d600080090196184404a86af0cc60e6448583df0036006403891390066398c38589190dd200d484680b51c3900d6270849f006900ce30880950142041c927402580120162010c021000200941ef40218036002405f8021010d006e000801b07be00cc0328539006b1b3477d401b803602ec032402b8002116a012c03508b5006e0008075004a025401c80090552184401584e9093e17cc2f292b1043e19c41ef803308b60064042801b28e605cc78c870b08fa1ba40d940258072002415482a3004900ae000803907be00cc040800100120aa4151802508b6000411e802b08b9020603a8393013901d600080990e2e019405d80370a7201d41ef40398002027401c80c107be019404c87170a7201d61c680698002044c1cf4039800205fc3388075013a00cc04a8009043e02247318f19007214e476e86c707be1a54040806927550206308809509d217ccb8a8324807300040bf809d0ce201d4004821f011202041ef803908b502060608611012a020201cc17f0ce201d478c870b0dd20e6401c8069000200240bf821f0032184417984f707be030403a809d0066025489c8edd01262c6426a848511b50206274849f012501d60008081000202740bf80950116026cbc784d300ea092403285390d9a0f7c34a8324811700043088557013a05fc00480190ce2022c1ef80c30196134c2b88179033203340628edd227219fa066c001003205e41ef823108b90316000817f0116002400c861107be030c065806909a615c40bc808504ad030e0bf809500ea091c00081bd03361172060c095001202fc05b8074816b05340c2409d806e019204bc01902a6109c9e2408b8002116c1ef408187be16f422d403380ca184404a80330136189400083df070606e422d40338c26184404a80810066064c81f941102aa131439596368067000404085b90aae1bcc29c80bb0c26184439291b1011650440a896db21aa025c01983a50d9a21f40b393e91c19025e00c935b09660df2045c0370d2a184c2868611012a134c2629691248a20b403a82d90dc1020637580810cde1c2a040d02d0c26184400480330102128439182670409020600080330dd614e401b809500123c641b486c701022e7c34a828b074a436c0b38fb48103184c30880950012132415280f7248a1cac136903e80fb10a475b406f815e01f2030c3ab02f6020202dc6270bba02cc282859d1c2d014e03b943c809f189c00b8533075500f62ee927e805f143429980cd000200bc030816f055e00f402d824d0486349c7058df91bea014c19c93ff0722072201ec02f00c205bc152803d022a013c0378d5f0da63572037c2431a920b3c6a1406185ca018408a804f1a9901861728e0280b700bc70986d90da6380c01e8e14809f00bc08b804f1d4205bc120803d054a016c3698f1f059e3d4202dcf21059e3d4a027c24d022e3a8201ec16f056500be01e802f009e044408b8dbb02de09041268d9d1bbe1b4c1678de1054e36b2027c001007a00bc2968d69023a380c0b78247049a37d470986d30caa38543fe82a71bfd00f62868d04805f348c0888d26805b01b40164025805e009201cc62500c900be01784fd027900be00b80c10072047c043402980020ca2010c009016d005e00b803d00c2247474580211d3602dc76680291cf60b3c6f6817f005e030c347867b0dc2201441980b50ee2048a017c06b26c204940ed87730d6a20d436f4029802e090412180c280430b8c030803d1cd6005c761891d04021e743de8e8b1d66016c00082c505860b041e88ded1d7a3b3473d928b01a1005e030803d002e008408084dd056d008601e8061002e12b4010868f123a39ac7458eb305b202dc12682431a6e39ec0148339059e084c3cf876500021f440918773009d005e030803d005e008433281db008a005c41b402f804200f4030891d005e0acc766867b100900be01093af1a6e0274332803d00c224747358eb3056e1a7c022844b0f3a24b42af87bd104a01c439783d31d9e034432e86fb041e1b94045402180c23b2401e8eb30d2a03140ed8d830cd6034c04e802125fa388c0eb815d07bd008601e8eb300c224740ed8d831cd63b2432a802f04361e743de83d301a2083c412806f0abe01847358ec90caa025c39780471d9e01b437d86e50041034e030803d02fd031601e806102fe3b2476696f3008a1a5441b806f0d9a) (q (ReplayFast.packedGroup 5 0x4429980130d2a001401f8dd71ab204340638e0e8023025401b8611001e00948fe802100be005404a80370c22003c01284e7007a0074250851b00da028c039866f094647f40108019005a1b3402b81ed005e384402c926b1aa9003e0048037012a0054191802105ca003c008863b0cf601f410e842f07a61eec3cd80710a663dc410a8eee8023003c0048037012a00440658611003a009c35786670155009e01b8021004e003c0228edd03e2013402f4027803a00540048026801f025400e8015001200dc17c800f004f009c28d821d01b1003e04a803705f20024008802105ca032c00a88a322720074341868500ca1b347b790210756003c01695c90b41017e02f801680a74fa4029805504b61b34706404b872a012a01cc39500710036859800c8093073c00640458e0a005201bc065006e008429c977f00ed008604a8009016e002405f82bf043a0082008c4e500220afa003c00700ca01240208227006e019c052803500b219f4af78033008a0152033c39100870d9402180eb07ce57ba024c065000e00dc03f807b00220954131819b033208e431881b520264bf4ad88e7303f9011686a803880374354006400f8a2e006a003c0650022001c328800f008a021415f8101017202bc0588078808b004400386510cd624b4046804500920c1484740078a1a0b6400386b50cd60254496808d0092423c3798080802719bc067892d0e0e0052003c00705b2143421680b700ce14e464f85b30d2a20a441987eb0fc2020c236807507220e24227806b008635ac0094067925a44d4b79977c800f02dc02482d9000e005434a8c9f105a5a443798886800f004402281db000e182c03386330cde3fbc139406780920234aff80d700ce00aa042c2bf02020114047405780ae031a041c1610069020634a93b90dc501e6129920b275501de17080348023087400a801080eb11c42bc847480bf14d42908370800300041ad4059800210f2029c00110f9012e0008078807300040ef403580020e7a019c001063900c60008318803f000416a401b80be245a00cc3ab0b72022200ac00100360f7c01082e5003e00c47b780150066006200ac001012a005404d8315001a019437c83bd00a62b62019c0950036007c01882f90d0a00841728f6f0c223c6403b80c90ad6020a00cc0950036007c01882f9003200cc013c611014e5bcc01340338036008400f82e500623dbc3088095003200cc0508077249d00ce04a801b003e00c417c8e630d9100c6000801f00420f7c00d809500320094051809f094600f43378031009608ec019870b205a1ba42ec845c8067028c03b80a90d2a14cc7d2833b1cad) (ReplayFast.packedGroup 4 0x5c82000c011002e000402a801f0352002430585b70e7a207c429885500c602dc3f287ef0ade474c34a9661006a1c5401586b501721bcc06b806f2066002a00bc001003e59e401440018022000401485290b624dac40490e3001f3fb48b8801b08750006000800f003202cc00b401987e600ea00bc01d0be602e4b0b805a801f0044000871d006a003c01981a30072004c00b80e103ee17842878062802f15cc008400f86c206a400740018092006c0198019003a000401a801107f249ec0208016803b02e405991c500b5006600d803305ca0fe400ac013002214b42e391a70d1e008a009c011006a0164af74011802602f4002801d00220e4400c40118c1656542e080630172000c00a4005833e0014032914500425dfc0f680111aa200940294021800a57140cf4011844e0082002c39100221a3c0328695000a008e1d582270045004600882ed07ce469a012c2110049008e0bd8022804b07b49514005800a010a011c005008d00860028060803b00142084019800a0d9200ac0050045004e00280a480230014296850d0a6a1044305804e801b0f640068054801f3554018838b0065001601b8021002a00743088095001e0b6401284e7094200f428d86f3000a1a3c038969100b9001604a80370c22003c01284e7007a128c8fe80a30042))) (q (ReplayFast.packedGroup 2 0x4a003c011001a1fd43ec883b0012000401885c10c16189c0038275044e16cc38a83a10de619e46a7400d909a002e008800b00520034028801e801b004400580290a5217f494c800e8017182c0058003800200c42e080630c4e000c05c803480170004018800d05ca0052000c011002e000428685250756) (q (ReplayFast.packedGroup 1 0x2001c00300090006b7d8000800f149400840058c16018a001c005000300440058001189600a2000c60b00060004018800b0e3a001c03480250096) (ReplayFast.packedGroup 0 0x328003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37087 : (runProg 6 (evenMask 217) (s37087,get4 s37087 0) p37087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h56 h60 h63 h64 h78 h80 h84 h87 h94 h120 h124 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s37087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4889,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1601,Z5802,Z1601,Z1601⟩,⟨(R u45 Z2334 45),(R Z7109 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u84 Z173 84),(R Z4050 u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1101,Z5042,Z1101,Z1101⟩,⟨Z1875,(R (R Z6266 u16 16) u80 80),Z1875,Z1875⟩,⟨(R u113 Z2605 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4344,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1276,Z5236,Z1276,Z1276⟩,⟨Z2038,(R Z6642 u55 55),Z2038,Z2038⟩,⟨Z2982,(R Z7454 u94 94),Z2982,Z2982⟩⟩,⟨⟨(R Z507 u78 78),(R Z4751 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1412,Z5591,Z1412,Z1412⟩,⟨(R u43 Z2223 43),(R (R Z6925 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3437,(R Z7685 u55 55),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z922 84),Z4927,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1678,(R (R Z6040 u16 16) u80 80),Z1678,Z1678⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7180 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z4102,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1121,(R Z5094 u78 78),Z1121,Z1121⟩,⟨(R u109 Z1924 109),Z6330,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),(R (R (R Z7340 u16 16) u55 55) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4452,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1306,Z5260,Z1306,Z1306⟩,⟨(R u56 Z2059 56),Z6725,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7561 u55 55),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4775,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1490,Z5620,Z1490,Z1490⟩,⟨(R u107 Z2241 107),Z6960,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3496,(R Z7778 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1021 84),Z4982,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1777,(R Z6092 u55 55),Z1777,Z1777⟩,⟨(R u113 Z2514 113),Z7234,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z270,(R Z4160 u78 78),Z270,Z270⟩,⟨(R u23 Z1149 23),(R Z5131 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1967,(R Z6460 u94 94),Z1967,Z1967⟩,⟨(R u126 Z2778 126),(R (R (R Z7374 u16 16) u55 55) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z402,Z4532,Z402,Z402⟩,⟨(R u28 Z1322 28),Z5298,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2084,Z6786,Z2084,Z2084⟩,⟨(R u128 (R u126 Z3306 126) 128),Z7605,(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨Z618,Z4829,Z618,Z618⟩,⟨Z1522,Z5675,Z1522,Z1522⟩,⟨(R u107 Z2275 107),(R Z7002 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3613,(R Z7846 u55 55),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3984,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1057 23),Z5006,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1837,Z6210,Z1837,Z1837⟩,⟨(R u113 Z2549 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z4211,Z300,Z300⟩,⟨(R u23 Z1209 23),(R Z5159 u78 78),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1990,(R Z6574 u94 94),Z1990,Z1990⟩,⟨(R (R u56 (R Z2865 u55 55) 56) u64 64),Z7415,(R (R u56 (R Z2865 u55 55) 56) u64 64),(R (R u56 (R Z2865 u55 55) 56) u64 64)⟩⟩,⟨⟨Z471,Z4652,Z471,Z471⟩,⟨Z1360,Z5459,Z1360,Z1360⟩,⟨Z2175,(R (R Z6885 u16 16) u80 80),Z2175,Z2175⟩,⟨Z3375,(R Z7654 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z696,Z4853,Z696,Z696⟩,⟨Z1578,Z5733,Z1578,Z1578⟩,⟨(R u109 Z2317 109),(R Z7031 u55 55),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4909 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1620 u87 87) u127 127),Z5954,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 Z2357 109),(R Z7140 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u84 Z177 84),Z4070,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1105,(R Z5062 u78 78),Z1105,Z1105⟩,⟨Z1879,(R (R Z6278 u16 16) u80 80),Z1879,Z1879⟩,⟨(R u113 Z2616 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4422,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1283,Z5240,Z1283,Z1283⟩,⟨Z2047,(R Z6662 u55 55),Z2047,Z2047⟩,⟨Z2992,(R (R Z7458 u55 55) u94 94),Z2992,Z2992⟩⟩,⟨⟨Z512,(R Z4757 u78 78),Z512,Z512⟩,⟨(R u60 (R u28 Z1420 28) 60),Z5599,(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R u107 Z2228 107),(R (R (R Z6929 u16 16) u55 55) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3455,(R (R Z7702 u55 55) u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,Z4953,Z927,Z927⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6052,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z7186 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4131 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1127,(R Z5115 u78 78),Z1127,Z1127⟩,⟨(R u109 Z1936 109),(R Z6338 u55 55),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2718 113),(R (R Z7347 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z380,Z4484,Z380,Z380⟩,⟨(R u28 Z1310 28),Z5268,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u56 Z2063 56),(R Z6755 u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u109 Z3151 109),Z7572,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z565,Z4779,Z565,Z565⟩,⟨Z1505,Z5638,Z1505,Z1505⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6966,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3517,(R (R Z7784 u55 55) u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1028 84),Z4986,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1781,(R (R Z6108 u16 16) u80 80),Z1781,Z1781⟩,⟨(R u113 Z2518 113),(R Z7257 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z277,(R Z4172 u78 78),Z277,Z277⟩,⟨(R u23 Z1154 23),(R Z5139 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1973,Z6472,Z1973,Z1973⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R Z7383 u16 16) u80 80),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z406,Z4558,Z406,Z406⟩,⟨Z1326,Z5435,Z1326,Z1326⟩,⟨Z2093,(R Z6815 u55 55),Z2093,Z2093⟩,⟨Z3321,(R Z7609 u55 55),Z3321,Z3321⟩⟩,⟨⟨(R u45 Z634 45),Z4833,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1530,Z5693,Z1530,Z1530⟩,⟨(R u45 Z2300 45),(R (R Z7006 u55 55) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3619⟩⟩,⟨⟨⟨Z139,Z4002,Z139,Z139⟩,⟨Z1088,Z5014,Z1088,Z1088⟩,⟨Z1853,Z6226,Z1853,Z1853⟩,⟨(R u113 Z2553 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z309,Z4218,Z309,Z309⟩,⟨(R u56 Z1216 56),(R Z5167 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1994,(R Z6586 u94 94),Z1994,Z1994⟩,⟨(R u113 Z2921 113),(R Z7420 u55 55),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z478,(R Z4733 u78 78),Z478,Z478⟩,⟨(R u28 Z1365 28),Z5467,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2196,(R Z6898 u55 55),Z2196,Z2196⟩,⟨Z3392,(R Z7658 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4861,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u63 Z1582 63),Z5755,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2321 109),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,(R Z4913 u78 78),Z883,Z883⟩,⟨(R (R Z1624 u87 87) u127 127),Z5982,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7160 u55 55),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z182,Z4076,Z182,Z182⟩,⟨Z1109,(R Z5066 u78 78),Z1109,Z1109⟩,⟨Z1886,(R (R (R Z6284 u16 16) u55 55) u80 80),Z1886,Z1886⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R (R Z7329 u16 16) u55 55) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z357,Z4426,Z357,Z357⟩,⟨Z1290,Z5248,Z1290,Z1290⟩,⟨Z2051,(R Z6677 u55 55),Z2051,Z2051⟩,⟨(R (R Z3047 u124 124) u127 127),Z7479,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4761 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u60 (R u28 Z1432 28) 60),Z5603,(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u107 Z2233 107),Z6935,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3463,(R Z7727 u55 55),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z970 84),Z4957,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1754,(R Z6066 u94 94),Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R Z7193 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4144 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1134,(R Z5119 u78 78),Z1134,Z1134⟩,⟨Z1950,Z6382,Z1950,Z1950⟩,⟨(R u113 Z2726 113),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z386,Z4516,Z386,Z386⟩,⟨Z1314,Z5272,Z1314,Z1314⟩,⟨Z2067,(R (R (R Z6770 u16 16) u80 80) u94 94),Z2067,Z2067⟩,⟨(R u128 (R u126 Z3196 126) 128),(R Z7579 u94 94),(R u128 (R u126 Z3196 126) 128),(R u128 (R u126 Z3196 126) 128)⟩⟩,⟨⟨Z593,Z4803,Z593,Z593⟩,⟨(R Z1513 u94 94),Z5656,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2249 43),(R Z6973 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3555,(R Z7792 u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4994,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u43 Z1792 43),(R Z6134 u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2523 49),(R Z7261 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z289,Z4202,Z289,Z289⟩,⟨(R u23 Z1165 23),(R Z5143 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1981,Z6480,Z1981,Z1981⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7388 u16 16) u80 80),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4568,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z5445,Z1343,Z1343⟩,⟨(R Z2100 u120 120),(R Z6850 u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3328,(R Z7624 u55 55),Z3328,Z3328⟩⟩,⟨⟨(R u109 Z663 109),Z4841,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1540,Z5711,Z1540,Z1540⟩,⟨(R u45 Z2309 45),Z7012,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3635⟩⟩,⟨⟨⟨Z159,Z4010,Z159,Z159⟩,⟨Z1093,Z5022,Z1093,Z1093⟩,⟨Z1860,(R (R Z6242 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u113 Z2557 113),(R (R (R Z7304 u16 16) u55 55) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u23 Z320 23),Z4231,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u84 Z1239 84),Z5209,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R Z2018 u47 47),(R (R Z6592 u55 55) u94 94),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2942,Z7429,Z2942,Z2942⟩⟩,⟨⟨Z488,Z4739,Z488,Z488⟩,⟨Z1399,Z5476,Z1399,Z1399⟩,⟨Z2203,(R Z6908 u94 94),Z2203,Z2203⟩,⟨Z3397,Z7674,Z3397,Z3397⟩⟩,⟨⟨Z761,Z4869,Z761,Z761⟩,⟨(R u23 Z1586 23),Z5763,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2325 109),(R (R (R Z7065 u16 16) u55 55) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3769,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z907 u20 20),Z4922,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u28 Z1636 28),Z6014,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨Z2435,(R (R Z7175 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u84 Z187 84),Z4080,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1113,(R Z5090 u78 78),Z1113,Z1113⟩,⟨Z1890,(R Z6314 u94 94),Z1890,Z1890⟩,⟨(R u84 Z2670 84),(R (R Z7336 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z365,Z4440,Z365,Z365⟩,⟨Z1301,Z5252,Z1301,Z1301⟩,⟨(R u56 Z2055 56),Z6694,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u63 (R u45 Z3117 45) 63),(R Z7503 u94 94),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R u107 Z547 107),Z4771,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1468,Z5611,Z1468,Z1468⟩,⟨(R u107 Z2237 107),Z6942,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3488,(R (R Z7773 u55 55) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z988 u87 87),Z4961,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1771,Z6086,Z1771,Z1771⟩,⟨(R u113 Z2510 113),(R Z7218 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z262,(R Z4152 u78 78),Z262,Z262⟩,⟨(R Z1143 u94 94),(R Z5127 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1962,(R Z6416 u94 94),Z1962,Z1962⟩,⟨(R Z2759 u62 62),(R (R (R (R Z7367 u16 16) u55 55) u80 80) u94 94),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z395,Z4528,Z395,Z395⟩,⟨(R u28 Z1318 28),Z5280,(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨Z2077,(R (R Z6775 u16 16) u80 80),Z2077,Z2077⟩,⟨(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R Z7600 u94 94),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4808,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1517 u94 94),Z5664,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2269 107),Z6978,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3598,(R Z7834 u55 55),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u84 Z1041 84) u92 92),Z5002,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u107 Z1827 107),Z6178,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),(R Z7280 u55 55),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z296,Z4206,Z296,Z296⟩,⟨Z1201,(R Z5151 u78 78),Z1201,Z1201⟩,⟨Z1985,Z6518,Z1985,Z1985⟩,⟨(R u56 Z2859 56),(R (R (R Z7395 u16 16) u55 55) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z459,Z4604,Z459,Z459⟩,⟨(R (R Z1356 u92 92) u94 94),Z5449,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6869,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3353,Z7637,Z3353,Z3353⟩⟩,⟨⟨(R Z692 u16 16),Z4849,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1572,Z5720,Z1572,Z1572⟩,⟨(R u109 Z2313 109),Z7023,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3652⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4026,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1097,Z5030,Z1097,Z1097⟩,⟨Z1866,(R (R Z6250 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u49 Z2579 49),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z333,Z4317,Z333,Z333⟩,⟨Z1254,Z5213,Z1254,Z1254⟩,⟨Z2026,Z6614,Z2026,Z2026⟩,⟨(R u60 Z2962 60),Z7438,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z500,Z4743,Z500,Z500⟩,⟨(R Z1408 u92 92),Z5587,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2212 43),(R (R Z6919 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3432,(R Z7679 u55 55),Z3432,Z3432⟩⟩,⟨⟨(R Z773 u80 80),Z4877,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u23 Z1590 23) 63),Z5789,(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨Z2329,(R Z7092 u55 55),Z2329,Z2329⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3724,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4904 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1604,Z5818,Z1604,Z1604⟩,⟨(R u45 Z2336 45),(R Z7115 u55 55),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z174,(R Z4052 u78 78),Z174,Z174⟩,⟨Z1102,(R Z5058 u78 78),Z1102,Z1102⟩,⟨Z1876,(R (R Z6270 u16 16) u80 80),Z1876,Z1876⟩,⟨(R u113 Z2612 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4350,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1278,Z5237,Z1278,Z1278⟩,⟨Z2043,Z6646,Z2043,Z2043⟩,⟨(R u126 Z2989 126),(R Z7455 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4753 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u28 Z1416 28),Z5592,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R Z6926 u16 16) u80 80),(R (R (R u43 Z2225 43) u47 47) u59 59),(R (R (R u43 Z2225 43) u47 47) u59 59)⟩,⟨Z3451,(R Z7697 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3816,Z35,Z35⟩,⟨(R u84 Z923 84),Z4929,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6042,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z7182 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z225 65),Z4104,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1122,(R Z5095 u78 78),Z1122,Z1122⟩,⟨(R u109 Z1925 109),Z6332,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2712 113),(R (R Z7341 u16 16) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4472,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1307,Z5261,Z1307,Z1307⟩,⟨Z2060,(R Z6728 u55 55),Z2060,Z2060⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7569 u94 94),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u107 Z557 107),Z4776,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1492,Z5625,Z1492,Z1492⟩,⟨Z2242,(R Z6962 u94 94),Z2242,Z2242⟩,⟨Z3498,(R (R Z7779 u55 55) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1022 84),Z4983,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1778,Z6094,Z1778,Z1778⟩,⟨(R u113 Z2515 113),(R Z7235 u55 55),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z272,(R Z4164 u78 78),Z272,Z272⟩,⟨(R u23 Z1150 23),(R Z5132 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1969,Z6462,Z1969,Z1969⟩,⟨(R u126 Z2780 126),(R (R Z7377 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z403 u80 80),Z4536,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u28 Z1323 28),Z5431,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2086,(R Z6803 u55 55),Z2086,Z2086⟩,⟨(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),Z7606,(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128),(R u128 (R (R (R Z3315 u120 120) u124 124) u127 127) 128)⟩⟩,⟨⟨(R u45 Z622 45),Z4830,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1524,Z5681,Z1524,Z1524⟩,⟨(R u107 Z2277 107),(R Z7003 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3992,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1067,Z5007,Z1067,Z1067⟩,⟨Z1841,Z6214,Z1841,Z1841⟩,⟨(R u113 Z2550 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u23 Z303 23),Z4212,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z5160 u78 78),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1991,(R Z6578 u94 94),Z1991,Z1991⟩,⟨(R (R u56 Z2866 56) u64 64),Z7417,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z472,Z4656,Z472,Z472⟩,⟨(R u28 Z1361 28),Z5464,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2176,Z6886,Z2176,Z2176⟩,⟨Z3376,(R Z7655 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R Z697 u16 16),Z4854,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u63 Z1579 63),Z5738,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2318 109),Z7032,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4910 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1621 u127 127),Z5956,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7142 u55 55) u94 94),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z178,Z4073,Z178,Z178⟩,⟨Z1106,(R Z5063 u78 78),Z1106,Z1106⟩,⟨Z1882,(R (R Z6280 u16 16) u80 80),Z1882,Z1882⟩,⟨(R u113 Z2617 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z353,Z4423,Z353,Z353⟩,⟨Z1284,Z5241,Z1284,Z1284⟩,⟨Z2048,(R Z6664 u55 55),Z2048,Z2048⟩,⟨(R Z2996 u124 124),(R Z7459 u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4758 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 (R u28 Z1423 28) 60),Z5600,(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u107 Z2229 107),(R (R Z6930 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3458,Z7708,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z934,Z4954,Z934,Z934⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6054,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2495 49),Z7189,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4132 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1128,(R Z5116 u78 78),Z1128,Z1128⟩,⟨Z1939,(R Z6340 u55 55),Z1939,Z1939⟩,⟨(R u113 Z2719 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z382,Z4488,Z382,Z382⟩,⟨(R u28 Z1311 28),Z5269,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2064,(R (R Z6766 u16 16) u80 80),Z2064,Z2064⟩,⟨(R u128 (R u126 Z3185 126) 128),Z7573,(R u128 (R u126 Z3185 126) 128),(R u128 (R u126 Z3185 126) 128)⟩⟩,⟨⟨(R u28 Z573 28),Z4800,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1506,Z5653,Z1506,Z1506⟩,⟨(R u43 Z2246 43),Z6967,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3528,(R Z7787 u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1031 84),Z4991,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1782,Z6114,Z1782,Z1782⟩,⟨(R u113 Z2519 113),(R Z7258 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z283,Z4193,Z283,Z283⟩,⟨(R u23 Z1156 23),(R Z5140 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1975,Z6474,Z1975,Z1975⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7384 u16 16) u80 80),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4560,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1327,Z5438,Z1327,Z1327⟩,⟨(R Z2096 u120 120),(R Z6820 u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3322,Z7618,Z3322,Z3322⟩⟩,⟨⟨(R u109 Z657 109),Z4838,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1531,Z5708,Z1531,Z1531⟩,⟨(R u45 Z2301 45),(R Z7007 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3620⟩⟩,⟨⟨⟨Z141,Z4004,Z141,Z141⟩,⟨(R Z1089 u87 87),Z5015,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1856,(R (R Z6234 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u113 Z2554 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u23 Z310 23),Z4220,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u56 Z1217 56),(R Z5172 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1995,(R Z6588 u94 94),Z1995,Z1995⟩,⟨(R u113 Z2928 113),(R Z7425 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z480,Z4734,Z480,Z480⟩,⟨(R Z1386 u59 59),Z5468,(R Z1386 u59 59),(R Z1386 u59 59)⟩,⟨Z2197,(R (R Z6901 u16 16) u80 80),Z2197,Z2197⟩,⟨Z3393,(R Z7664 u55 55),Z3393,Z3393⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4862,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u23 Z1583 23),Z5756,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2322 109),(R (R Z7060 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z904 u20 20),(R Z4914 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1625,(R Z5994 u94 94),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7164 u55 55),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u84 Z184 84),Z4077,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1110,(R Z5067 u78 78),Z1110,Z1110⟩,⟨Z1887,(R (R Z6286 u16 16) u80 80),Z1887,Z1887⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z7330 u16 16) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z359,Z4427,Z359,Z359⟩,⟨Z1292,Z5249,Z1292,Z1292⟩,⟨(R u56 Z2052 56),(R Z6678 u55 55),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u60 (R u28 Z3067 28) 60),(R Z7480 u55 55),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4762 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 (R Z1434 u20 20) 28),Z5608,(R u28 (R Z1434 u20 20) 28),(R u28 (R Z1434 u20 20) 28)⟩,⟨(R u107 Z2234 107),(R Z6937 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3464,(R Z7770 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z971 84),Z4958,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1755,(R Z6068 u94 94),Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z7196,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z244,(R Z4146 u78 78),Z244,Z244⟩,⟨Z1137,(R Z5120 u78 78),Z1137,Z1137⟩,⟨Z1955,Z6386,Z1955,Z1955⟩,⟨Z2731,(R (R (R Z7364 u16 16) u80 80) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z389,Z4518,Z389,Z389⟩,⟨Z1315,Z5277,Z1315,Z1315⟩,⟨(R u56 Z2068 56),(R (R Z6771 u16 16) u80 80),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u128 (R u126 Z3198 126) 128),Z7584,(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩,⟨⟨Z606,Z4804,Z606,Z606⟩,⟨(R Z1514 u94 94),Z5657,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6975,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3575,(R Z7805 u55 55),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1038 84),Z4995,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u107 Z1815 107),Z6138,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),(R (R Z7262 u55 55) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z292,Z4203,Z292,Z292⟩,⟨(R (R u23 Z1170 23) u55 55),(R Z5148 u78 78),(R (R u23 Z1170 23) u55 55),(R (R u23 Z1170 23) u55 55)⟩,⟨Z1982,(R Z6482 u55 55),Z1982,Z1982⟩,⟨(R u56 Z2852 56),(R (R (R Z7389 u16 16) u55 55) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4572,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,Z5446,Z1353,Z1353⟩,⟨(R Z2101 u120 120),(R Z6851 u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3337,(R Z7627 u55 55),Z3337,Z3337⟩⟩,⟨⟨(R u109 Z664 109),Z4842,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1541 u62 62),Z5712,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u45 Z2310 45),Z7016,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3637⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4012,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1094 u87 87),Z5023,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1862,(R (R Z6244 u16 16) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2558 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z328,Z4232,Z328,Z328⟩,⟨Z1241,Z5210,Z1241,Z1241⟩,⟨(R (R Z2020 u47 47) u55 55),(R Z6594 u94 94),(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,⟨Z2946,Z7430,Z2946,Z2946⟩⟩,⟨⟨Z489,Z4740,Z489,Z489⟩,⟨Z1400,Z5483,Z1400,Z1400⟩,⟨Z2204,Z6911,Z2204,Z2204⟩,⟨Z3399,(R Z7675 u55 55),Z3399,Z3399⟩⟩,⟨⟨Z764,Z4870,Z764,Z764⟩,⟨(R u63 (R u23 Z1587 23) 63),Z5768,(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R u109 Z2326 109),(R Z7073 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3773,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,Z4924,Z908,Z908⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6018 u55 55),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z7176 u16 16) u80 80),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨Z189,Z4082,Z189,Z189⟩,⟨Z1114,(R Z5091 u78 78),Z1114,Z1114⟩,⟨(R u45 Z1892 45),(R Z6316 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7337 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z366,Z4444,Z366,Z366⟩,⟨Z1302,Z5253,Z1302,Z1302⟩,⟨Z2056,(R (R Z6715 u16 16) u80 80),Z2056,Z2056⟩,⟨(R u63 (R u45 Z3119 45) 63),(R (R Z7536 u55 55) u94 94),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R u107 Z548 107),Z4772,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1471,Z5612,Z1471,Z1471⟩,⟨(R u107 Z2238 107),(R Z6943 u55 55),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3491,(R Z7774 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1016 84),Z4979,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1772,Z6088,Z1772,Z1772⟩,⟨(R u113 Z2511 113),Z7227,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z263,(R Z4154 u78 78),Z263,Z263⟩,⟨(R Z1145 u94 94),(R Z5128 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1964,Z6428,Z1964,Z1964⟩,⟨(R u126 Z2768 126),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z398,Z4529,Z398,Z398⟩,⟨(R u28 Z1319 28),Z5286,(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨Z2079,(R (R (R Z6776 u16 16) u55 55) u80 80),Z2079,Z2079⟩,⟨(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R Z7601 u94 94),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u55 55) 63) u64 64)⟩⟩,⟨⟨(R Z615 u92 92),Z4826,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1518,Z5665,Z1518,Z1518⟩,⟨(R u107 Z2270 107),(R Z6979 u55 55),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3601,(R Z7837 u55 55),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3922,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,Z5003,Z1042,Z1042⟩,⟨(R u107 Z1828 107),Z6186,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),(R Z7284 u55 55),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z297 u78 78),Z4208,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1203 23),(R Z5152 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1986,(R Z6522 u55 55),Z1986,Z1986⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),Z7411,(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨Z460,Z4624,Z460,Z460⟩,⟨(R Z1357 u92 92),Z5454,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6874,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3357,(R Z7640 u55 55),Z3357,Z3357⟩⟩,⟨⟨(R Z693 u16 16),Z4850,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u23 Z1574 23),Z5726,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2314 109),(R Z7024 u55 55),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3653⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4028,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1098,Z5031,Z1098,Z1098⟩,⟨Z1867,(R (R (R Z6258 u16 16) u80 80) u94 94),Z1867,Z1867⟩,⟨(R u113 Z2602 113),(R (R Z7314 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z335,Z4328,Z335,Z335⟩,⟨Z1255,Z5215,Z1255,Z1255⟩,⟨Z2028,(R Z6618 u55 55),Z2028,Z2028⟩,⟨(R Z2971 u62 62),(R Z7441 u55 55),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z501,Z4744,Z501,Z501⟩,⟨(R Z1409 u92 92),Z5588,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2214 43),(R (R Z6920 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3433,Z7680,Z3433,Z3433⟩⟩,⟨⟨(R Z774 u80 80),Z4878,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 Z1591 63),Z5790,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u45 Z2330 45),(R Z7098 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4906 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1610,Z5823,Z1610,Z1610⟩,⟨(R u45 Z2338 45),(R Z7125 u55 55),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u84 Z175 84),Z4054,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1103,(R Z5060 u78 78),Z1103,Z1103⟩,⟨Z1877,(R (R Z6272 u16 16) u80 80),Z1877,Z1877⟩,⟨(R u113 Z2613 113),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4352,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1279,Z5238,Z1279,Z1279⟩,⟨Z2044,Z6654,Z2044,Z2044⟩,⟨(R u126 Z2990 126),(R Z7456 u94 94),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4755 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 (R u28 Z1417 28) 60),Z5593,(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u107 Z2226 107),(R (R Z6927 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3452,(R Z7699 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z924 84),Z4931,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6044,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u128 Z2478 128),(R (R Z7184 u16 16) u80 80),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4124 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1124,(R Z5096 u78 78),Z1124,Z1124⟩,⟨(R u109 Z1930 109),Z6334,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2713 113),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4474,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u28 Z1308 28),Z5262,(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨(R u56 Z2061 56),(R (R Z6732 u16 16) u80 80),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7570,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4777,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1503,Z5627,Z1503,Z1503⟩,⟨(R u43 Z2243 43),Z6964,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3500,(R Z7782 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1025 84),Z4984,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1779,Z6102,Z1779,Z1779⟩,⟨(R u113 Z2516 113),Z7242,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z273,(R Z4166 u78 78),Z273,Z273⟩,⟨(R u23 Z1151 23),(R Z5133 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1970,Z6466,Z1970,Z1970⟩,⟨(R Z2783 u120 120),(R (R Z7379 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z404 u80 80),Z4554,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1324,Z5432,Z1324,Z1324⟩,⟨Z2088,(R Z6809 u94 94),Z2088,Z2088⟩,⟨Z3317,Z7607,Z3317,Z3317⟩⟩,⟨⟨(R u45 Z628 45),Z4831,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1525,Z5682,Z1525,Z1525⟩,⟨(R Z2294 u124 124),(R Z7004 u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1076,Z5012,Z1076,Z1076⟩,⟨Z1849,Z6218,Z1849,Z1849⟩,⟨(R u113 Z2551 113),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u23 Z306 23),Z4214,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z5165 u78 78),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z1992,(R Z6580 u94 94),Z1992,Z1992⟩,⟨Z2893,Z7418,Z2893,Z2893⟩⟩,⟨⟨Z475,Z4674,Z475,Z475⟩,⟨(R u28 Z1362 28),Z5465,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2177,Z6888,Z2177,Z2177⟩,⟨Z3378,(R Z7656 u94 94),Z3378,Z3378⟩⟩,⟨⟨Z724,Z4859,Z724,Z724⟩,⟨(R u23 Z1580 23),Z5753,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2319 109),(R (R Z7055 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4911 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z5966 u16 16) u80 80),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u109 Z2360 109),(R Z7149 u55 55),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u84 Z179 84),Z4074,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1107,(R Z5064 u78 78),Z1107,Z1107⟩,⟨Z1884,(R (R (R Z6281 u16 16) u55 55) u80 80),Z1884,Z1884⟩,⟨Z2626,(R (R Z7327 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z354,Z4424,Z354,Z354⟩,⟨Z1286,Z5242,Z1286,Z1286⟩,⟨Z2049,Z6666,Z2049,Z2049⟩,⟨(R u107 Z3041 107),Z7474,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4759 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u60 (R u28 Z1426 28) 60),Z5601,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u107 Z2230 107),Z6933,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3460,(R Z7709 u55 55),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,Z4955,Z936,Z936⟩,⟨Z1731,Z6056,Z1731,Z1731⟩,⟨(R u49 Z2496 49),Z7190,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4138 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1131,(R Z5117 u78 78),Z1131,Z1131⟩,⟨Z1943,Z6354,Z1943,Z1943⟩,⟨(R u113 Z2720 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z383,Z4496,Z383,Z383⟩,⟨Z1312,Z5270,Z1312,Z1312⟩,⟨(R u56 Z2065 56),(R (R Z6767 u16 16) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u128 (R u126 Z3186 126) 128),Z7574,(R u128 (R u126 Z3186 126) 128),(R u128 (R u126 Z3186 126) 128)⟩⟩,⟨⟨(R u28 Z579 28),Z4801,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1509,Z5654,Z1509,Z1509⟩,⟨(R u43 Z2247 43),(R Z6968 u55 55),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3540,(R (R Z7788 u55 55) u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,⟨(R u84 Z1034 84),Z4992,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1784,Z6122,Z1784,Z1784⟩,⟨(R u113 Z2521 113),(R Z7259 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z285,Z4195,Z285,Z285⟩,⟨(R u23 Z1159 23),(R Z5141 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1976,Z6476,Z1976,Z1976⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z7385 u16 16) u55 55) u80 80),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4562,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z5443,Z1341,Z1341⟩,⟨(R Z2098 u120 120),(R Z6826 u55 55),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3325,Z7619,Z3325,Z3325⟩⟩,⟨⟨(R u109 Z659 109),Z4839,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1533,Z5709,Z1533,Z1533⟩,⟨(R u45 Z2306 45),Z7009,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3632⟩⟩,⟨⟨⟨Z146,Z4006,Z146,Z146⟩,⟨(R Z1090 u87 87),Z5016,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1858,(R (R Z6236 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u23 Z314 23),Z4228,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u56 Z1221 56),(R Z5173 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1996,(R (R Z6589 u55 55) u94 94),Z1996,Z1996⟩,⟨(R u113 Z2934 113),Z7426,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z483,Z4736,Z483,Z483⟩,⟨Z1397,Z5473,Z1397,Z1397⟩,⟨Z2201,Z6904,Z2201,Z2201⟩,⟨Z3394,Z7669,Z3394,Z3394⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4863,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1584,Z5761,Z1584,Z1584⟩,⟨(R u109 Z2323 109),(R (R Z7062 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z905 u20 20),(R Z4915 u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u28 Z1626 28),Z6002,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7167 u55 55),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z185,Z4078,Z185,Z185⟩,⟨Z1111,(R Z5068 u78 78),Z1111,Z1111⟩,⟨Z1888,Z6302,Z1888,Z1888⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z360,Z4430,Z360,Z360⟩,⟨Z1293,Z5250,Z1293,Z1293⟩,⟨Z2053,(R Z6690 u55 55),Z2053,Z2053⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7483 u55 55),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4763 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1466,Z5609,Z1466,Z1466⟩,⟨(R u107 Z2235 107),Z6940,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3465,(R Z7771 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z972 84),Z4959,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1768,Z6074,Z1768,Z1768⟩,⟨(R u113 Z2508 113),Z7200,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z247,(R Z4148 u78 78),Z247,Z247⟩,⟨Z1140,(R Z5121 u78 78),Z1140,Z1140⟩,⟨Z1956,(R Z6390 u55 55),Z1956,Z1956⟩,⟨Z2734,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z391,Z4520,Z391,Z391⟩,⟨Z1316,Z5278,Z1316,Z1316⟩,⟨(R u56 Z2069 56),(R (R Z6772 u16 16) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R Z7598 u94 94),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4806,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1515 u94 94),Z5658,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2251 43),Z6976,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3581,(R Z7809 u55 55),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3884,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4996,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u107 Z1818 107),(R (R Z6170 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),(R Z7263 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z294 u78 78),Z4204,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R u23 Z1172 23) u55 55),(R Z5149 u78 78),(R (R u23 Z1172 23) u55 55),(R (R u23 Z1172 23) u55 55)⟩,⟨Z1983,Z6486,Z1983,Z1983⟩,⟨(R u56 Z2853 56),(R (R (R Z7392 u16 16) u55 55) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4592,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5447,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6852 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3351,Z7628,Z3351,Z3351⟩⟩,⟨⟨(R Z665 u78 78),Z4843,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1544 u62 62),Z5718,(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u45 Z2311 45),Z7018,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3639⟩⟩,⟨⟨⟨Z163,Z4020,Z163,Z163⟩,⟨Z1095,Z5024,Z1095,Z1095⟩,⟨Z1863,(R (R Z6246 u16 16) u80 80),Z1863,Z1863⟩,⟨Z2574,(R (R Z7307 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z330,Z4234,Z330,Z330⟩,⟨(R u84 Z1244 84),Z5211,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R (R Z2021 u47 47) u55 55),Z6606,(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,⟨(R u60 Z2949 60),Z7432,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z495,Z4741,Z495,Z495⟩,⟨Z1401,Z5489,Z1401,Z1401⟩,⟨Z2205,(R (R Z6917 u16 16) u80 80),Z2205,Z2205⟩,⟨Z3412,Z7676,Z3412,Z3412⟩⟩,⟨⟨Z767,Z4871,Z767,Z767⟩,⟨(R u63 Z1588 63),Z5769,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u109 Z2327 109),(R Z7079 u55 55),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3774,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z920 84),Z4925,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u128 Z1660 128),Z6034,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7177 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R u1 Z195 1),Z4084,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1115,(R Z5092 u78 78),Z1115,Z1115⟩,⟨Z1913,Z6318,Z1913,Z1913⟩,⟨Z2681,(R (R Z7338 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z369,Z4449,Z369,Z369⟩,⟨Z1304,Z5258,Z1304,Z1304⟩,⟨(R u56 Z2057 56),(R Z6722 u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u63 (R u45 Z3121 45) 63),(R Z7543 u55 55),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R u107 Z551 107),Z4773,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1477,Z5617,Z1477,Z1477⟩,⟨(R u107 Z2239 107),(R Z6956 u55 55),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3493,(R Z7776 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1018 84),Z4980,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1774,(R Z6089 u55 55),Z1774,Z1774⟩,⟨(R u113 Z2512 113),(R Z7229 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z267,(R Z4156 u78 78),Z267,Z267⟩,⟨(R Z1146 u94 94),(R Z5129 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1965,Z6450,Z1965,Z1965⟩,⟨(R u126 Z2769 126),(R (R Z7371 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z400 u80 80),Z4530,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u28 Z1320 28),Z5287,(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨Z2080,(R (R Z6777 u16 16) u80 80),Z2080,Z2080⟩,⟨(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64),(R (R Z7602 u55 55) u94 94),(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64),(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4827,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1520,Z5666,Z1520,Z1520⟩,⟨(R u107 Z2272 107),Z6980,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3602,(R Z7840 u55 55),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3978 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1044 23),Z5004,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u107 Z1830 107),(R Z6198 u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2531 49),(R Z7287 u55 55),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z298 u78 78),Z4209,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1204 23),(R Z5157 u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1988,(R Z6569 u94 94),Z1988,Z1988⟩,⟨(R (R u56 (R Z2862 u55 55) 56) u64 64),Z7412,(R (R u56 (R Z2862 u55 55) 56) u64 64),(R (R u56 (R Z2862 u55 55) 56) u64 64)⟩⟩,⟨⟨Z463,Z4628,Z463,Z463⟩,⟨(R Z1358 u94 94),Z5455,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6875 u55 55),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3359,(R Z7652 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R Z694 u16 16),Z4851,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1575,Z5727,Z1575,Z1575⟩,⟨(R u109 Z2315 109),Z7027,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3654⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4030,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1099,Z5036,Z1099,Z1099⟩,⟨Z1870,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1870,Z1870⟩,⟨(R u113 Z2603 113),(R (R Z7316 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z341,Z4330,Z341,Z341⟩,⟨Z1267,Z5217,Z1267,Z1267⟩,⟨Z2032,Z6630,Z2032,Z2032⟩,⟨(R u126 Z2978 126),Z7442,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z505,Z4745,Z505,Z505⟩,⟨(R Z1410 u92 92),Z5589,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2216 43),(R (R (R Z6923 u16 16) u80 80) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3434,(R Z7682 u55 55),Z3434,Z3434⟩⟩,⟨⟨(R Z775 u80 80),Z4883,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u63 (R u23 Z1592 23) 63),Z5791,(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨(R u45 Z2331 45),Z7099,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4908 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1619 u87 87),Z5838,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2356 109),(R Z7138 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z176,Z4056,Z176,Z176⟩,⟨Z1104,(R Z5061 u78 78),Z1104,Z1104⟩,⟨Z1878,(R (R Z6274 u16 16) u80 80),Z1878,Z1878⟩,⟨(R u113 Z2614 113),(R (R Z7324 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4421,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1281,Z5239,Z1281,Z1281⟩,⟨Z2046,Z6658,Z2046,Z2046⟩,⟨(R u126 Z2991 126),(R Z7457 u94 94),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4756 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u28 Z1419 28),Z5598,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2227 107),(R (R Z6928 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3454,(R Z7701 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,Z4932,Z926,Z926⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6046,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2483 u80 80),(R (R (R Z7185 u16 16) u55 55) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4130 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1125,(R Z5097 u78 78),Z1125,Z1125⟩,⟨(R u109 Z1931 109),Z6336,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R (R Z7345 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4476,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u28 Z1309 28),Z5263,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2062,(R Z6745 u55 55),Z2062,Z2062⟩,⟨(R u109 Z3150 109),Z7571,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z559,Z4778,Z559,Z559⟩,⟨Z1504,Z5633,Z1504,Z1504⟩,⟨(R u43 Z2244 43),Z6965,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3501,(R Z7783 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1027 84),Z4985,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1780,(R (R Z6106 u16 16) u80 80),Z1780,Z1780⟩,⟨(R u113 Z2517 113),Z7246,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z276,(R Z4168 u78 78),Z276,Z276⟩,⟨(R u23 Z1153 23),(R Z5138 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1972,Z6470,Z1972,Z1972⟩,⟨(R (R Z2834 u120 120) u127 127),(R (R (R Z7380 u16 16) u55 55) u80 80),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R Z405 u80 80),Z4556,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1325,Z5433,Z1325,Z1325⟩,⟨Z2090,Z6810,Z2090,Z2090⟩,⟨Z3319,Z7608,Z3319,Z3319⟩⟩,⟨⟨(R u45 Z633 45),Z4832,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1527,Z5687,Z1527,Z1527⟩,⟨(R u45 Z2299 45),(R Z7005 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1077,Z5013,Z1077,Z1077⟩,⟨Z1850,(R Z6222 u55 55),Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u23 Z308 23),Z4216,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1215,(R Z5166 u78 78),Z1215,Z1215⟩,⟨Z1993,(R Z6582 u94 94),Z1993,Z1993⟩,⟨(R u49 Z2902 49),Z7419,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z477,Z4676,Z477,Z477⟩,⟨(R u28 Z1363 28),Z5466,(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨Z2178,(R Z6892 u94 94),Z2178,Z2178⟩,⟨Z3380,(R (R Z7657 u55 55) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4860,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u63 (R u23 Z1581 23) 63),Z5754,(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R u109 Z2320 109),(R (R Z7056 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4912 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5974,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7158,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u84 Z181 84),Z4075,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1108,(R Z5065 u78 78),Z1108,Z1108⟩,⟨Z1885,(R (R (R Z6282 u16 16) u55 55) u80 80),Z1885,Z1885⟩,⟨Z2628,(R (R Z7328 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z356,Z4425,Z356,Z356⟩,⟨Z1287,Z5247,Z1287,Z1287⟩,⟨Z2050,Z6674,Z2050,Z2050⟩,⟨(R u107 Z3045 107),Z7475,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4760 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u60 (R u28 Z1429 28) 60),Z5602,(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u107 Z2232 107),Z6934,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3462,(R Z7724 u55 55),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z960 u20 20),Z4956,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1742,Z6058,Z1742,Z1742⟩,⟨(R u49 Z2505 49),Z7191,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4140 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1133,(R Z5118 u78 78),Z1133,Z1133⟩,⟨Z1947,(R Z6366 u94 94),Z1947,Z1947⟩,⟨(R u113 Z2725 113),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z385,Z4514,Z385,Z385⟩,⟨Z1313,Z5271,Z1313,Z1313⟩,⟨(R u56 Z2066 56),(R (R Z6768 u16 16) u80 80),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u128 (R u126 Z3195 126) 128),Z7576,(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4802,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1510,Z5655,Z1510,Z1510⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6969,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3553,(R (R Z7791 u55 55) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨(R (R u84 Z1036 84) u92 92),Z4993,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u43 Z1789 43),Z6126,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,(R Z7260 u94 94),Z2522,Z2522⟩⟩,⟨⟨Z286,Z4201,Z286,Z286⟩,⟨(R u23 Z1160 23),(R Z5142 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1979,Z6478,Z1979,Z1979⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R Z7386 u16 16) u80 80),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4564,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1342,Z5444,Z1342,Z1342⟩,⟨(R Z2099 u120 120),(R Z6849 u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3327,Z7623,Z3327,Z3327⟩⟩,⟨⟨(R u109 Z660 109),Z4840,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1536,Z5710,Z1536,Z1536⟩,⟨(R u45 Z2307 45),Z7011,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3633⟩⟩,⟨⟨⟨Z152,Z4008,Z152,Z152⟩,⟨(R Z1091 u87 87),Z5021,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1859,(R (R Z6238 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2556 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u23 Z317 23),Z4229,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u84 Z1238 84),(R Z5178 u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2017 u47 47) u55 55),(R (R Z6590 u55 55) u94 94),(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,⟨(R u113 Z2937 113),Z7428,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z485,Z4738,Z485,Z485⟩,⟨Z1398,Z5474,Z1398,Z1398⟩,⟨Z2202,Z6905,Z2202,Z2202⟩,⟨Z3395,Z7673,Z3395,Z3395⟩⟩,⟨⟨(R Z750 u47 47),Z4868,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u63 Z1585 63),Z5762,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 Z2324 109),(R (R Z7064 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z906 u20 20),(R Z4916 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u28 Z1630 28),Z6006,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7173 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u84 Z186 84),Z4079,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1112,(R Z5089 u78 78),Z1112,Z1112⟩,⟨Z1889,Z6304,Z1889,Z1889⟩,⟨(R u84 Z2664 84),(R (R Z7335 u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z363,Z4432,Z363,Z363⟩,⟨Z1296,Z5251,Z1296,Z1296⟩,⟨Z2054,(R Z6692 u55 55),Z2054,Z2054⟩,⟨Z3105,(R Z7492 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z545 107),Z4769,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1467,Z5610,Z1467,Z1467⟩,⟨(R u107 Z2236 107),Z6941,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3467,(R Z7772 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,Z4960,Z982,Z982⟩,⟨Z1770,Z6082,Z1770,Z1770⟩,⟨(R u113 Z2509 113),Z7215,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z261,(R Z4150 u78 78),Z261,Z261⟩,⟨(R Z1142 u94 94),(R Z5122 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1959,Z6404,Z1959,Z1959⟩,⟨(R u56 Z2750 56),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z392,Z4524,Z392,Z392⟩,⟨Z1317,Z5279,Z1317,Z1317⟩,⟨Z2076,(R (R Z6773 u16 16) u80 80),Z2076,Z2076⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64),(R Z7599 u94 94),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4807,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1516 u94 94),Z5663,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6977,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3591,Z7823,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4997,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u107 Z1819 107),Z6174,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),Z7278,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z295 u78 78),Z4205,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R u23 Z1173 23) u55 55),(R Z5150 u78 78),(R (R u23 Z1173 23) u55 55),(R (R u23 Z1173 23) u55 55)⟩,⟨Z1984,(R Z6498 u94 94),Z1984,Z1984⟩,⟨(R u56 Z2856 56),(R (R Z7393 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z455,Z4596,Z455,Z455⟩,⟨(R (R Z1355 u92 92) u94 94),Z5448,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6865,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3352,(R Z7634 u94 94),Z3352,Z3352⟩⟩,⟨⟨Z688,Z4844,Z688,Z688⟩,⟨(R Z1545 u62 62),Z5719,(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R (R u45 Z2312 45) u47 47),Z7022,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3641⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4024,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1096,Z5029,Z1096,Z1096⟩,⟨Z1864,(R (R Z6248 u16 16) u80 80),Z1864,Z1864⟩,⟨Z2575,(R (R Z7308 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z331,Z4236,Z331,Z331⟩,⟨(R (R Z1251 u87 87) u120 120),Z5212,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R (R Z2022 u47 47) u55 55),Z6610,(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,⟨(R u60 Z2960 60),(R Z7435 u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z499,Z4742,Z499,Z499⟩,⟨(R Z1407 u92 92),Z5494,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2206,(R (R Z6918 u16 16) u80 80),Z2206,Z2206⟩,⟨Z3417,Z7678,Z3417,Z3417⟩⟩,⟨⟨(R Z772 u80 80),Z4876,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u23 Z1589 23),Z5774,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2328 109),(R Z7086 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z921 84),Z4926,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R Z6038 u16 16) u80 80),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z7179 u16 16) u80 80) u94 94),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z4096,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1116,(R Z5093 u78 78),Z1116,Z1116⟩,⟨(R u109 Z1918 109),Z6326,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2688 49),(R (R Z7339 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z372,Z4450,Z372,Z372⟩,⟨Z1305,Z5259,Z1305,Z1305⟩,⟨Z2058,Z6723,Z2058,Z2058⟩,⟨(R u45 Z3125 45),(R Z7558 u55 55),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u107 Z554 107),Z4774,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1489,Z5618,Z1489,Z1489⟩,⟨(R u107 Z2240 107),Z6959,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3495,(R Z7777 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1019 84),Z4981,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1775,(R Z6090 u55 55),Z1775,Z1775⟩,⟨(R u113 Z2513 113),Z7232,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z268,(R Z4158 u78 78),Z268,Z268⟩,⟨(R Z1147 u94 94),(R Z5130 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1966,(R Z6458 u94 94),Z1966,Z1966⟩,⟨(R u126 Z2777 126),(R (R Z7373 u16 16) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z401 u80 80),Z4531,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u28 Z1321 28),Z5292,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2082,(R Z6784 u94 94),Z2082,Z2082⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u59 59) 63),(R Z7603 u94 94),(R u63 (R (R (R Z3237 u47 47) u55 55) u59 59) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u59 59) 63)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4828,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1521,Z5667,Z1521,Z1521⟩,⟨(R u107 Z2273 107),(R Z6983 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3603,(R Z7843 u55 55),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3980 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1056 23),Z5005,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1833,Z6206,Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z299 u78 78),Z4210,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z5158 u78 78),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1989,(R Z6570 u94 94),Z1989,Z1989⟩,⟨(R (R u56 (R Z2864 u55 55) 56) u64 64),(R Z7414 u94 94),(R (R u56 (R Z2864 u55 55) 56) u64 64),(R (R u56 (R Z2864 u55 55) 56) u64 64)⟩⟩,⟨⟨Z466,Z4632,Z466,Z466⟩,⟨(R (R Z1359 u92 92) u94 94),Z5458,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2155,(R Z6878 u55 55),Z2155,Z2155⟩,⟨Z3373,(R Z7653 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R Z695 u16 16),Z4852,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u63 Z1576 63),Z5732,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 Z2316 109),(R Z7028 u55 55),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3656⟩⟩,⟨⟨⟨Z172,Z4032,Z172,Z172⟩,⟨Z1100,Z5037,Z1100,Z1100⟩,⟨Z1874,(R (R Z6262 u16 16) u80 80),Z1874,Z1874⟩,⟨(R u113 Z2604 113),(R (R (R Z7317 u16 16) u55 55) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z344,Z4332,Z344,Z344⟩,⟨Z1275,Z5235,Z1275,Z1275⟩,⟨Z2035,Z6638,Z2035,Z2035⟩,⟨(R u126 Z2979 126),(R Z7453 u94 94),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z506 u78 78),Z4746,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1411 u92 92),Z5590,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2218 43),(R (R Z6924 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3436,Z7683,Z3436,Z3436⟩⟩,⟨⟨Z776,Z4884,Z776,Z776⟩,⟨Z1599,Z5797,Z1599,Z1599⟩,⟨(R u45 Z2333 45),(R Z7104 u55 55),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37087 ok37087)
