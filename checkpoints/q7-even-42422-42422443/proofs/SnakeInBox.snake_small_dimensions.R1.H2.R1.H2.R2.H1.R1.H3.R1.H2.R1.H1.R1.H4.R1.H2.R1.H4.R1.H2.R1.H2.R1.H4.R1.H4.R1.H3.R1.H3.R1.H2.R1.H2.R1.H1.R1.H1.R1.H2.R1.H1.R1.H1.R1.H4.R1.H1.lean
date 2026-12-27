import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s37945 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457315) (lf 1153012774138593302) (lf 90117)) (node (lf 1351717) (lf 1144016568860000314) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 1135007169977434164) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454227529) (lf 124809066414092) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2885804043) (lf 3391829) (lf 1153049058693939232) (lf 2885804043)) (node (lf 1417261) (lf 1080983766396960858) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 918834385313693750) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906480301) (lf 1022424878693253158) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 3416479) (lf 855787295105073200) (lf 10403111059)) (node (lf 3959857203) (lf 1144014371514466358) (lf 3959857203) (lf 3959857203)) (node (lf 1080978823360118928) (lf 981886979388653626) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023635) (lf 1044959921408114758) (lf 2023635) (lf 2023635))) (node (node (lf 10805797013) (lf 1144008871808172039) (lf 1153049060304551992) (lf 10805797013)) (node (lf 94905178124557991190806554) (lf 7527091331768779194412) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364418639) (lf 9298140911126400680014) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445872513899808129212) (lf 7674593210272011567118) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335435) (lf 3457327) (lf 1153025968278323222) (lf 1335435)) (node (lf 1026915284316102788) (lf 1144026464598868044) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4899528773) (lf 1026932871938015284) (lf 4899528773) (lf 4899528773)) (node (lf 1049465172316979368) (lf 1022424877485293588) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887797121270128132100) (lf 3318163) (lf 7674701308757696561188) (lf 9887797121270128132100)) (node (lf 103915728511117) (lf 1080990363466727526) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 1026920777310175286) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 124809066709040) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777044238889312262) (lf 10604290100) (lf 8191246178216592326704) (lf 10256777044238889312262)) (node (lf 64324987297813) (lf 1080976071359070284) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308434414017740820) (lf 9371981919621785370682) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566517) (lf 17181638755) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832279693) (lf 125351036878853) (lf 120960776126526) (lf 14832279693)) (node (lf 8523341883) (lf 8486340038001930223660) (lf 8523341883) (lf 8523341883)) (node (lf 1859683) (lf 1144039658134208596) (lf 1859683) (lf 1859683)) (node (lf 9445881521099734106302) (lf 8191183109130111352846) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 122887) (lf 3506491) (lf 120960775831578) (lf 122887)) (node (lf 3825541159) (lf 1135020364855738446) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 126450682986548) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 124809066528794) (lf 1941707) (lf 1941707))) (node (node (lf 927828394321764486) (lf 3457383) (lf 7010591501604692099110) (lf 927828394321764486)) (node (lf 3288653839) (lf 837764099294576684) (lf 3288653839) (lf 3288653839)) (node (lf 122609573945487) (lf 8486529194683838267446) (lf 122609573945487) (lf 122609573945487)) (node (lf 132507057856689) (lf 124809066774584) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3825475609) (lf 125354929856612) (lf 882808893406216248) (lf 3825475609)) (node (lf 101717107957911) (lf 138549069316180) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909905947) (lf 1144026463994544204) (lf 52232909905947) (lf 52232909905947)) (node (lf 7986667575) (lf 7674512144379207122956) (lf 7986667575) (lf 7986667575))) (node (node (lf 122608365609119) (lf 927841587856785462) (lf 120960776192070) (lf 122608365609119)) (node (lf 4228325425) (lf 1026915279752036396) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076771388835266596) (lf 1135033558256894038) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 1044953870336065550) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646727) (lf 3260743) (lf 855787294031331360) (lf 1646727)) (node (lf 15637815465) (lf 119855827861590) (lf 15637815465) (lf 15637815465)) (node (lf 14698504331) (lf 1080990361923141684) (lf 14698504331) (lf 14698504331)) (node (lf 7584194605) (lf 1022413883442593828) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456909) (lf 3391859) (lf 8191291208715307974694) (lf 11879456909)) (node (lf 7583703085) (lf 119857371365428) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 8855355991966666555450) (lf 7583965263) (lf 7583965263)) (node (lf 958547) (lf 124809469460574) (lf 958547) (lf 958547))) (node (node (lf 1270064574753816586) (lf 837764097616855084) (lf 972886383511781432) (lf 1270064574753816586)) (node (lf 3825655861) (lf 1144040759793533030) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956382669815962) (lf 9298239989218691383372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056411) (lf 140750105968652) (lf 2056411) (lf 2056411))) (node (node (lf 8191210140077751713934) (lf 918836587625283642) (lf 1153043564356943952) (lf 8191210140077751713934)) (node (lf 14161633475) (lf 8855464070661142249516) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 9298240003512342544486) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244303) (lf 7231952420594004721684) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286739) (lf 3309861) (lf 990888685111476246) (lf 286739)) (node (lf 55528894308389) (lf 927853682484691020) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687948871) (lf 102260219002932) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584161833) (lf 1022405085873045518) (lf 7584161833) (lf 7584161833))) (node (node (lf 11476770955) (lf 3539285) (lf 846773497975144484) (lf 11476770955)) (node (lf 90673421184014633310388236) (lf 1035953267547095140) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724033677) (lf 8855355989767643299894) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211023) (lf 124809066627110) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 3539325) (lf 120958896963632) (lf 14161240211)) (node (lf 3691405347) (lf 102265185288250) (lf 3691405347) (lf 3691405347)) (node (lf 5839167571) (lf 1144016568389910586) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 124809335406672) (lf 2056371) (lf 2056371))) (node (node (lf 12684845205) (lf 102263507337268) (lf 120959568150598) (lf 12684845205)) (node (lf 9224227824150620029082) (lf 8043600165833586163756) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699514015) (lf 9298194954321929224270) (lf 140202699514015) (lf 140202699514015)) (node (lf 14093884496544902529086) (lf 846773496498749454) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597603) (lf 3473717) (lf 120960775798806) (lf 1597603)) (node (lf 100616656707747) (lf 113255469662215) (lf 100616656707747) (lf 100616656707747)) (node (lf 7047028805) (lf 1144026463994478644) (lf 7047028805) (lf 7047028805)) (node (lf 893027) (lf 140752723279892) (lf 893027) (lf 893027))) (node (node (lf 112711552835723) (lf 3473761) (lf 1153035864822644772) (lf 112711552835723)) (node (lf 130304812884133) (lf 1144040758115811430) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232238784527) (lf 1144014369366638646) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992464) (lf 1044959919931719728) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 100615985488019) (lf 102265185673274) (lf 8191291214212866113584) (lf 100615985488019)) (node (lf 1499191) (lf 113260301566030) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 927853679062138956) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549861) (lf 127558584336488) (lf 16980549861) (lf 16980549861))) (node (node (lf 990879889287708812) (lf 126452897726516) (lf 999920076306759742) (lf 990879889287708812)) (node (lf 4228341815) (lf 918828887621337132) (lf 4228341815) (lf 4228341815)) (node (lf 811043) (lf 1135039055815114836) (lf 811043) (lf 811043)) (node (lf 141304359002353) (lf 7674701296663068655630) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1171591) (lf 3408193) (lf 6789140497428692369440) (lf 1171591)) (node (lf 7046766629) (lf 9060401236) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 119852807929908) (lf 6107553867) (lf 6107553867)) (node (lf 1958091) (lf 124807187529760) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 3391851) (lf 990893084231794726) (lf 3288473615)) (node (lf 2886000655) (lf 94568603893804) (lf 2886000655) (lf 2886000655)) (node (lf 122609439662223) (lf 8855473083357955145782) (lf 122609439662223) (lf 122609439662223)) (node (lf 141303419314385) (lf 120958628094008) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14563877015) (lf 131951999451143) (lf 999902483718062136) (lf 14563877015)) (node (lf 101717107859607) (lf 131951999451222) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696389844702937114) (lf 1135019264605601868) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 7986815033) (lf 7674593209172499939340) (lf 7986815033) (lf 7986815033))) (node (node (lf 105014032031887) (lf 981884783385329718) (lf 999920076843630662) (lf 105014032031887)) (node (lf 175926021652528) (lf 1144008871808499756) (lf 175926021652528) (lf 175926021652528)) (node (lf 9003074085041039229124) (lf 1144052852273938518) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227913) (lf 8560289127390813863950) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646725) (lf 3457357) (lf 1044938478381236256) (lf 1646725)) (node (lf 368683) (lf 131950321729622) (lf 368683) (lf 368683)) (node (lf 44535388921869) (lf 1144052852273938484) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501005) (lf 936838889090973732) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027202705) (lf 3252619) (lf 140751985229862) (lf 14027202705)) (node (lf 3288703017) (lf 138549069316148) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 8043708259921224646714) (lf 7583965201) (lf 7583965201)) (node (lf 974899) (lf 936853182742134846) (lf 974899) (lf 974899))) (node (node (lf 14698143899) (lf 94566926172204) (lf 990906279579484216) (lf 14698143899)) (node (lf 466985) (lf 819749693805723692) (lf 466985) (lf 466985)) (node (lf 16980353229) (lf 981897974504915022) (lf 16980353229) (lf 16980353229)) (node (lf 1711436586065756268) (lf 972891878117212172) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805829785) (lf 102260219002887) (lf 17181671640) (lf 10805829785)) (node (lf 55531042021443) (lf 9298239971626505338924) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266394310) (lf 124807724097604) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277077) (lf 140750106034196) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 972878684648570902) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 112159246434380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486189767) (lf 1035930175722176564) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608659625) (lf 1022424877082640398) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13624270987) (lf 3473751) (lf 990888686051000356) (lf 13624270987)) (node (lf 103915728511147) (lf 1080989263955099748) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793800333) (lf 927841584568451126) (lf 121509793800333) (lf 121509793800333)) (node (lf 909415) (lf 103365904982064) (lf 909415) (lf 909415))) (node (node (lf 46732801155093) (lf 3441023) (lf 7674701315354766327856) (lf 46732801155093)) (node (lf 12282388643) (lf 1080966175754420282) (lf 12282388643) (lf 12282388643)) (node (lf 6107586579) (lf 9298140900131284402234) (lf 6107586579) (lf 6107586579)) (node (lf 9224480056518695862450) (lf 140751447810128) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832607387) (lf 113258623778868) (lf 17181638844) (lf 14832607387)) (node (lf 12685107373) (lf 9297978762848117375020) (lf 12685107373) (lf 12685107373)) (node (lf 1144036915530023070) (lf 131948912230484) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 141304358953199) (lf 8191147080333092323342) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 172037) (lf 3424567) (lf 140752253534230) (lf 172037)) (node (lf 819747502366670982) (lf 981897977524863054) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14564270279) (lf 1026933971449659444) (lf 14564270279) (lf 14564270279)) (node (lf 909387) (lf 1022408384944848918) (lf 909387) (lf 909387))) (node (node (lf 7527046280383705464964) (lf 3391845) (lf 140752253648932) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 1135039056553410672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364581849158054887438) (lf 1080963973643943990) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312604388730732592) (lf 103366441852984) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 819742003801809030) (lf 112160790339660) (lf 1044953872617766960) (lf 819742003801809030)) (node (lf 34638441930775) (lf 1080977170870698062) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038389123694614) (lf 8855365009061525962828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974951) (lf 140753059471464) (lf 974951) (lf 974951))) (node (node (lf 990895282853150860) (lf 138547525812276) (lf 972891881875308612) (lf 990895282853150860)) (node (lf 105015911309471) (lf 9371864818334892130348) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859747) (lf 1035947767908483158) (lf 1859747) (lf 1859747)) (node (lf 17249059056) (lf 990900779202691086) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 204817) (lf 3547567) (lf 846773497706709024) (lf 204817)) (node (lf 11342766245) (lf 126452897726548) (lf 11342766245) (lf 11342766245)) (node (lf 13893214411) (lf 1026940568519524404) (lf 13893214411) (lf 13893214411)) (node (lf 2056395) (lf 1022431475360464928) (lf 2056395) (lf 2056395))) (node (node (lf 5435957261) (lf 3375473) (lf 855787294433984550) (lf 5435957261)) (node (lf 7449600015) (lf 1135001674701570092) (lf 7449600015) (lf 7449600015)) (node (lf 8781587041621250719886) (lf 9372026953419035902006) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445818464107210014928) (lf 140752723574840) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12416458905) (lf 138549069406332) (lf 7674701319752812838968) (lf 12416458905)) (node (lf 7010591510958326464662) (lf 1080983767940464730) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350219) (lf 9298140910026889052236) (lf 122610379350219) (lf 122610379350219)) (node (lf 206716105719864) (lf 972874285930905612) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 122606218043535) (lf 1035927978779656246) (lf 1153049061244076102) (lf 122606218043535)) (node (lf 175925618933792) (lf 1080958476085805100) (lf 175925618933792) (lf 175925618933792)) (node (lf 9003074083391570215076) (lf 9298194960918998990938) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178765) (lf 1153003977911222292) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384601) (lf 3440975) (lf 972885282389524512) (lf 1384601)) (node (lf 352267) (lf 138546787303431) (lf 352267) (lf 352267)) (node (lf 59928820162573) (lf 8043618185729653817398) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980517101) (lf 124809335046180) (lf 16980517101) (lf 16980517101))) (node (node (lf 3422724115) (lf 3449251) (lf 1153049059096592422) (lf 3422724115)) (node (lf 97318323159184) (lf 927841589400289334) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858316945) (lf 9371873833230728282170) (lf 114912858316945) (lf 114912858316945)) (node (lf 679987) (lf 124809066872900) (lf 679987) (lf 679987))) (node (node (lf 14698111115) (lf 1035922481221517356) (lf 999917876880851000) (lf 14698111115)) (node (lf 12416630936) (lf 94563637559340) (lf 12416630936) (lf 12416630936)) (node (lf 6376087631) (lf 1144027563506171982) (lf 6376087631) (lf 6376087631)) (node (lf 141304224719069) (lf 140751985016844) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 87650737709102135901454371) (lf 981886982408585274) (lf 140753059414120) (lf 87650737709102135901454371)) (node (lf 97926090784102505085681668) (lf 918834384642424884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 1022405085738827788) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227927) (lf 140751985082388) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204359) (lf 3522861) (lf 855787293360242710) (lf 1204359)) (node (lf 774711505958748292) (lf 1080976069815566412) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1035937878814244998) (lf 927853678659469364) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789388457) (lf 124809334865934) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1155085) (lf 3440987) (lf 8560118002699601379364) (lf 1155085)) (node (lf 103915460059277) (lf 1144039658604183652) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 9298086854736732602422) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194343) (lf 1022424879364341808) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 8925904903) (lf 7674728336952530599984) (lf 1237015)) (node (lf 837769598262853778) (lf 112160789921868) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1531287650685304900) (lf 9298185936127558189114) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 958549) (lf 15235514584) (lf 958549) (lf 958549))) (node (node (lf 12684894349) (lf 9060384820) (lf 1153030369009254462) (lf 12684894349)) (node (lf 138551150198956) (lf 837764094328520748) (lf 138551150198956) (lf 138551150198956)) (node (lf 23623090208) (lf 1035947767908483156) (lf 23623090208) (lf 23623090208)) (node (lf 141304358887615) (lf 7305739393590442262542) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1220741) (lf 3359035) (lf 1153018271965249562) (lf 1220741)) (node (lf 1035927981061849222) (lf 1080977169327194190) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638012101) (lf 1144027563506122804) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 124809066496022) (lf 614443) (lf 614443))) (node (node (lf 113810124955787) (lf 3539301) (lf 990888686185218086) (lf 113810124955787)) (node (lf 3288686631) (lf 1144052852273938439) (lf 3288686631) (lf 3288686631)) (node (lf 114912858300559) (lf 8486484158687564480566) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419363505) (lf 1022424879901212728) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 2214797335) (lf 10604290134) (lf 140752253747248) (lf 2214797335)) (node (lf 65424633159703) (lf 119857371365460) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564262040) (lf 1026932871938080844) (lf 14564262040) (lf 14564262040)) (node (lf 8523800663) (lf 7674485122781442850828) (lf 8523800663) (lf 8523800663))) (node (node (lf 105014166282391) (lf 139647037456436) (lf 990906280519008326) (lf 105014166282391)) (node (lf 105015844192414) (lf 9298086849239174463532) (lf 105015844192414) (lf 105015844192414)) (node (lf 57731139018789) (lf 1035953265466703958) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227907) (lf 8560226076996030562318) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605869320014184452) (lf 3342661) (lf 7231952427191074488352) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 139646433132549) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 1144034160575987764) (lf 13893198019) (lf 13893198019)) (node (lf 1941613) (lf 1044959918857977888) (lf 1941613) (lf 1941613))) (node (node (lf 9731956877) (lf 3482023) (lf 990896382766727206) (lf 9731956877)) (node (lf 11142328850567661961230) (lf 112160789856308) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1712209) (lf 918836584336949306) (lf 1712209) (lf 1712209)) (node (lf 9445818464106941382832) (lf 124808529936464) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1269787) (lf 94566925893676) (lf 1153025970560024632) (lf 1269787)) (node (lf 9076653869361651826838) (lf 1080989265498603620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 9298185946023162839116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007707) (lf 7674674273965792755724) (lf 1007707) (lf 1007707))) (node (node (lf 8191075032088930599054) (lf 1135007170581987382) (lf 140751985573968) (lf 8191075032088930599054)) (node (lf 13624713411) (lf 8855419034664868462636) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 9372081016405773746266) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293453) (lf 846773496901402644) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1138699) (lf 3244369) (lf 120960775880736) (lf 1138699)) (node (lf 11611234443) (lf 139647037456470) (lf 11611234443) (lf 11611234443)) (node (lf 12249124496039062568972) (lf 9297996782744185028662) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676941) (lf 1022418281623388198) (lf 15906676941) (lf 15906676941))) (node (node (lf 3422773267) (lf 3187075) (lf 972878686393401392) (lf 3422773267)) (node (lf 131953274978448) (lf 1026920781202620470) (lf 131953274978448) (lf 131953274978448)) (node (lf 132505178579089) (lf 1035930175722389562) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007267) (lf 140752723673156) (lf 2007267) (lf 2007267))) (node (node (lf 102815008776331) (lf 1080958477629521964) (lf 1044956072177893432) (lf 102815008776331)) (node (lf 11585104751532957909034) (lf 1080958476085526572) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8523604047) (lf 1144027563506188366) (lf 8523604047) (lf 8523604047)) (node (lf 141304224522429) (lf 6493974567954688507918) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11476983971) (lf 1135009369000722437) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 981884780365135924) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584161895) (lf 1022421578413490188) (lf 7584161895) (lf 7584161895)) (node (lf 3195163) (lf 6789149499130388987926) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 846773497035620374) (lf 155653)) (node (lf 55528357404707) (lf 1144016568994218042) (lf 55528357404707) (lf 55528357404707)) (node (lf 1026932878649892996) (lf 1144014369366392884) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047258185) (lf 124809334849548) (lf 7047258185) (lf 7047258185))) (node (node (lf 5033287691) (lf 3424597) (lf 7674593222366639472676) (lf 5033287691)) (node (lf 26941055082509) (lf 1135026961925505114) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 8043699250522946633782) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 1022425978204897318) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 3441021) (lf 882808892869345328) (lf 12013723795)) (node (lf 3557187619) (lf 918836589168787514) (lf 3557187619) (lf 3557187619)) (node (lf 1080978823360086160) (lf 1035930175722405946) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023603) (lf 140752723689542) (lf 2023603) (lf 2023603))) (node (node (lf 10805797005) (lf 1144008872412823596) (lf 936853188714823742) (lf 10805797005)) (node (lf 105016045559963) (lf 7600878308063751618604) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612367) (lf 9371927887421373104206) (lf 140202699612367) (lf 140202699612367)) (node (lf 9335178535360133824700) (lf 990883187016384526) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597579) (lf 3375413) (lf 1153030366324899862) (lf 1597579)) (node (lf 1368103) (lf 113255335444485) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 1035940071326974004) (lf 5436416071) (lf 5436416071)) (node (lf 1080992019110232232) (lf 936830092997951508) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9887797121270329483268) (lf 3375457) (lf 1153025969217847332) (lf 9887797121270329483268)) (node (lf 130304812916909) (lf 1135033558861054054) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535523139599) (lf 1035927976699134006) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718415) (lf 120958091026480) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256777044238822162438) (lf 10603626503) (lf 1153030368069730352) (lf 10256777044238822162438)) (node (lf 11363716797751741530148) (lf 1135019266887614540) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1531287650685190164) (lf 9298239979323086733370) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 7852564565) (lf 17181728984) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832607381) (lf 125353251864628) (lf 999917877283504190) (lf 14832607381)) (node (lf 516151) (lf 8855274919476792344620) (lf 516151) (lf 516151)) (node (lf 827491) (lf 1080990361923141716) (lf 827491) (lf 827491)) (node (lf 9445881521099733975230) (lf 1153022669206519822) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 188423) (lf 3522875) (lf 999917874867585050) (lf 188423)) (node (lf 7046766631) (lf 1144027563976278094) (lf 7046766631) (lf 7046766631)) (node (lf 5302231115) (lf 131948912214068) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 1022407286104293408) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 3539303) (lf 7305739406784581795878) (lf 1187857)) (node (lf 7449485351) (lf 918828892587393068) (lf 7449485351) (lf 7449485351)) (node (lf 131405666967695) (lf 8855464076158700388406) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419347153) (lf 118759604838456) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268893333) (lf 126454441500774) (lf 936852088934760504) (lf 10268893333)) (node (lf 105015777091751) (lf 139648580960340) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 981896874993303628) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114783975) (lf 6493974566855176880140) (lf 17114783975) (lf 17114783975))) (node (node (lf 87421577519247) (lf 100064484294710) (lf 999917877820375110) (lf 87421577519247)) (node (lf 4228325409) (lf 1035922479140995116) (lf 4228325409) (lf 4228325409)) (node (lf 134705812644005) (lf 1144040757645852758) (lf 134705812644005) (lf 134705812644005)) (node (lf 3383707) (lf 140751985033230) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187973) (lf 3342663) (lf 936852087324147744) (lf 1187973)) (node (lf 15637881001) (lf 125353251864662) (lf 15637881001) (lf 15637881001)) (node (lf 8043708269824413548682) (lf 1144040757645852724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389501029) (lf 1022418281489170468) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940557) (lf 3424627) (lf 1153035864956862502) (lf 14026940557)) (node (lf 401449) (lf 125354929586228) (lf 401449) (lf 401449)) (node (lf 7583965261) (lf 9298077849736501100602) (lf 7583965261) (lf 7583965261)) (node (lf 958515) (lf 127558584074344) (lf 958515) (lf 958515))) (node (node (lf 10671579283) (lf 918828890909671468) (lf 8191246182614638837816) (lf 10671579283)) (node (lf 466999) (lf 1135039058096914544) (lf 466999) (lf 466999)) (node (lf 139103053766861) (lf 9372026965513663807564) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056379) (lf 7674701295563557027852) (lf 2056379) (lf 2056379))) (node (node (lf 1318945) (lf 927843786880041018) (lf 1153049061915164752) (lf 1318945)) (node (lf 8338874188302428700867) (lf 9298185928430976794668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 9372026979807314968678) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260687) (lf 972878684514353172) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548899) (lf 3211559) (lf 1153018271696814102) (lf 548899)) (node (lf 55528894341157) (lf 112159112200268) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 102260353220660) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807456308923179341512744) (lf 1022418280012775438) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624254603) (lf 3359063) (lf 7010555471708161441828) (lf 13624254603)) (node (lf 11068532859376786292748) (lf 1035953267681312868) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130306960662733) (lf 9298077847537477845046) (lf 130306960662733) (lf 130306960662733)) (node (lf 925807) (lf 1044959919260631078) (lf 925807) (lf 925807))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 999902483181191216) (lf 7748434236364146507923)) (node (lf 3959840803) (lf 981886983952089146) (lf 3959840803) (lf 3959840803)) (node (lf 6107603027) (lf 8412697184591615311930) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 999913473130086480) (lf 1859795) (lf 1859795))) (node (node (lf 14832328853) (lf 102263641554996) (lf 118761215983696) (lf 14832328853)) (node (lf 9224227824150619963546) (lf 8412535047308448284716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139652943790286) (lf 9298239990318203011150) (lf 139652943790286) (lf 139652943790286)) (node (lf 14093884496544902398014) (lf 7010555459613533536270) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 999917874599149590) (lf 7158066364012550996100)) (node (lf 127004935774371) (lf 113258758062158) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047094345) (lf 113255335444532) (lf 7047094345) (lf 7047094345)) (node (lf 893003) (lf 1022401787874983958) (lf 893003) (lf 893003))) (node (node (lf 11611021453) (lf 3490145) (lf 120960775913508) (lf 11611021453)) (node (lf 130303739076749) (lf 1144040757645852679) (lf 130303739076749) (lf 130303739076749)) (node (lf 43435743043599) (lf 981884780365398070) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577312605488510992432) (lf 140749300326448) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 6715326495144419672198) (lf 102265185689658) (lf 1153035865627951152) (lf 6715326495144419672198)) (node (lf 34638441930803) (lf 981897979068366926) (lf 34638441930803) (lf 34638441930803)) (node (lf 12618104422856248672326) (lf 927853679196356684) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16913440996) (lf 17181925596) (lf 16913440996) (lf 16913440996))) (node (node (lf 990895282853200020) (lf 131950321729588) (lf 140752253861950) (lf 990895282853200020)) (node (lf 69823216705591) (lf 918828887755554860) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876195) (lf 1144046255204073556) (lf 1876195) (lf 1876195)) (node (lf 141304291885296) (lf 990896381156114446) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1237127) (lf 3440961) (lf 1153011675298037792) (lf 1237127)) (node (lf 3825606697) (lf 119855827861588) (lf 3825606697) (lf 3825606697)) (node (lf 5302214667) (lf 131948912230452) (lf 5302214667) (lf 5302214667)) (node (lf 1958059) (lf 1022421579755667488) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 3457387) (lf 8191183122324250886182) (lf 5435957263)) (node (lf 4228210703) (lf 981879287370694700) (lf 4228210703) (lf 4228210703)) (node (lf 131405532684431) (lf 9298194941127789690934) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419314353) (lf 1022439173552586808) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10805780629) (lf 131951999639664) (lf 1044938479991849016) (lf 10805780629)) (node (lf 135802102669463) (lf 138549069316182) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696388194831515674) (lf 1144026463994560588) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 206716105818216) (lf 846773496364531724) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 122606218076303) (lf 1026920777309929477) (lf 140752253927494) (lf 122606218076303)) (node (lf 175926021652512) (lf 981879282807259180) (lf 175926021652512) (lf 175926021652512)) (node (lf 9003074085041039229092) (lf 8855464095949909688410) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260681) (lf 1153043559927758862) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253521) (lf 3490125) (lf 140750106132512) (lf 1253521)) (node (lf 3959791659) (lf 131950455947350) (lf 3959791659) (lf 3959791659)) (node (lf 42336231399437) (lf 7527109351664846848054) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389500973) (lf 1022431475628900388) (lf 8389500973) (lf 8389500973))) (node (node (lf 1204243) (lf 3375481) (lf 999920074696146982) (lf 1204243)) (node (lf 7583703085) (lf 139648580960308) (lf 7583703085) (lf 7583703085)) (node (lf 101553901283135817486237712) (lf 8486430117691059191866) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1007667) (lf 124809066823742) (lf 1007667) (lf 1007667))) (node (node (lf 12550627475) (lf 94567060389932) (lf 8191291218610912624696) (lf 12550627475)) (node (lf 466969) (lf 837764092583641132) (lf 466969) (lf 466969)) (node (lf 138553297944780) (lf 1035941170838667342) (lf 138553297944780) (lf 138553297944780)) (node (lf 208915598884980) (lf 1153035863212032012) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 10805829777) (lf 102263641767994) (lf 140752388292702) (lf 10805829777)) (node (lf 46734412161093) (lf 9372026947921477763116) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266394278) (lf 1022395190134030348) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293461) (lf 990896381558767636) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 990893083158052886) (lf 1335429)) (node (lf 95119098552483) (lf 981896878013235276) (lf 95119098552483) (lf 95119098552483)) (node (lf 127007486173379) (lf 1080966172666970164) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789404873) (lf 936826794463068174) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476885643) (lf 3490135) (lf 8560081973902582349860) (lf 11476885643)) (node (lf 97318390292621) (lf 1135032459349426276) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 8043708257722201391158) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735119) (lf 124807187660848) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182836929063844724740) (lf 3473791) (lf 972881984928333872) (lf 10182836929063844724740)) (node (lf 12282388627) (lf 1135009371282964538) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 9371927876426256826426) (lf 14698569923) (lf 14698569923)) (node (lf 2007157) (lf 140752723771472) (lf 2007157) (lf 2007157))) (node (node (lf 10805747853) (lf 113254932578311) (lf 1153029269497610302) (lf 10805747853)) (node (lf 139100906021037) (lf 9371765739143089799212) (lf 139100906021037) (lf 139100906021037)) (node (lf 139652943691934) (lf 138546787303508) (lf 139652943691934) (lf 139652943691934)) (node (lf 141304358953183) (lf 1153018271159943182) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 303109) (lf 3473719) (lf 1153049058022850582) (lf 303109)) (node (lf 1035920284480454790) (lf 1026933973798649934) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012103) (lf 1035941170838618164) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 1022424877619511318) (lf 909355) (lf 909355))) (node (node (lf 1171471) (lf 3424613) (lf 1153049058962374692) (lf 1171471)) (node (lf 8707709976289488486540) (lf 1144046255673950320) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465358) (lf 1135007169977696310) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192074449) (lf 124807187726392) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 819742003734659206) (lf 113260301951054) (lf 140751985311792) (lf 819742003734659206)) (node (lf 31339772698647) (lf 1135020366399242318) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777864) (lf 9298086866831360507980) (lf 1777864) (lf 1777864)) (node (lf 974935) (lf 5903597691702104670220) (lf 974935) (lf 974935))) (node (node (lf 88521357615247) (lf 139646432870405) (lf 120960776175684) (lf 88521357615247)) (node (lf 140200551866551) (lf 8043708252224643252268) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876069) (lf 1080983764853276758) (lf 1876069) (lf 1876069)) (node (lf 17249042672) (lf 1153030365788028942) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 598033) (lf 3359043) (lf 972874287273082912) (lf 598033)) (node (lf 11879653543) (lf 131950321729620) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 1035947767908483124) (lf 13758980291) (lf 13758980291)) (node (lf 2056363) (lf 124809066577952) (lf 2056363) (lf 2056363))) (node (node (lf 3288604689) (lf 3408241) (lf 118759873626150) (lf 3288604689)) (node (lf 11142112670088564097038) (lf 1144008873956327468) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 8781650092566125297806) (lf 9372080996614564446262) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464107210014896) (lf 124807321976894) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14563942553) (lf 139648581017726) (lf 972881985465204792) (lf 14563942553)) (node (lf 9076653869361651925158) (lf 1135026963469008986) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350171) (lf 9371927886321861476428) (lf 122610379350171) (lf 122610379350171)) (node (lf 206715971502136) (lf 990888684440387596) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 122608365592727) (lf 1035927978913873974) (lf 120960776274000) (lf 122608365592727)) (node (lf 4765294659) (lf 1135001672419557420) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 9371981937213971415130) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 972865490374623252) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646745) (lf 3457359) (lf 1153029267484344352) (lf 1646745)) (node (lf 3959775243) (lf 138547525812310) (lf 3959775243) (lf 3959775243)) (node (lf 59928551661581) (lf 8412553067204515938358) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177933) (lf 1044959919126413348) (lf 16175177933) (lf 16175177933))) (node (node (lf 5570207763) (lf 3473785) (lf 846777896827027504) (lf 5570207763)) (node (lf 131953275011240) (lf 100066162016310) (lf 131953275011240) (lf 131953275011240)) (node (lf 132505178595529) (lf 102260353433658) (lf 132505178595529) (lf 132505178595529)) (node (lf 111830139851395718072385586) (lf 124809335308356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14698373275) (lf 1035922481355735084) (lf 1044953873154637880) (lf 14698373275)) (node (lf 101717040758936) (lf 94563771777068) (lf 101717040758936) (lf 101717040758936)) (node (lf 8523604059) (lf 981897974504931406) (lf 8523604059) (lf 8523604059)) (node (lf 141304224719037) (lf 140752253452300) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11208532131) (lf 1026922978548154426) (lf 1153049062854688862) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 927841584031383604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1022407284762116108) (lf 1908841) (lf 1908841)) (node (lf 3277079) (lf 140752253517844) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 118759873495062) (lf 1335431)) (node (lf 8412490009117514285188) (lf 1144026463994478597) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035941177416278150) (lf 112155823800372) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1080992019110461640) (lf 140752723230734) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9887652990688889487364) (lf 3473755) (lf 1153022670682914852) (lf 9887652990688889487364)) (node (lf 103915728511141) (lf 1144039658134208519) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 9371873831031705026614) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114734831) (lf 936845486160740400) (lf 17114734831) (lf 17114734831))) (node (node (lf 47832446984211) (lf 125353386082309) (lf 990899681972748336) (lf 47832446984211)) (node (lf 31339638579221) (lf 112160789938252) (lf 31339638579221) (lf 31339638579221)) (node (lf 1531270608053633044) (lf 9371972912422530613306) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 958517) (lf 122060287008862) (lf 958517) (lf 958517))) (node (node (lf 14832377997) (lf 8926183476) (lf 972891881472655422) (lf 14832377997)) (node (lf 1564735) (lf 837764094462738476) (lf 1564735) (lf 1564735)) (node (lf 193520355377184) (lf 1080983764853276756) (lf 193520355377184) (lf 193520355377184)) (node (lf 141304358756543) (lf 7674674275065304383502) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1351813) (lf 3391803) (lf 972878684917006362) (lf 1351813)) (node (lf 1384489) (lf 1135020364117164037) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 5772050484) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 1022418280818081818) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 711647915559436422) (lf 3359079) (lf 8560081975002093977638) (lf 711647915559436422)) (node (lf 4228259883) (lf 1144052852877934716) (lf 4228259883) (lf 4228259883)) (node (lf 122609573945543) (lf 8855419040162426601526) (lf 122609573945543) (lf 122609573945543)) (node (lf 132507191877809) (lf 936849884207251512) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825410071) (lf 10604306518) (lf 1153043562209460272) (lf 3825410071)) (node (lf 93696104730989123407855654) (lf 125354929586260) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564262040) (lf 1035940071327039564) (lf 14564262040) (lf 14564262040)) (node (lf 8523800631) (lf 972855594232954892) (lf 8523800631) (lf 8523800631))) (node (node (lf 122606352326807) (lf 837769595174993974) (lf 8191291226307494019142) (lf 122606352326807)) (node (lf 139650796044470) (lf 9371873825534146887724) (lf 139650796044470) (lf 139650796044470)) (node (lf 59930162274341) (lf 1080989262411497558) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260675) (lf 1153035863346249742) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1187975) (lf 3162439) (lf 972878685319659552) (lf 1187975)) (node (lf 12416524453) (lf 139646903238740) (lf 12416524453) (lf 12416524453)) (node (lf 14698537163) (lf 1035953265466703924) (lf 14698537163) (lf 14698537163)) (node (lf 7584194661) (lf 140752723378208) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715087) (lf 3506545) (lf 1153025969352065062) (lf 10805715087)) (node (lf 11142328850567661928462) (lf 113260301500468) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 5436465229) (lf 8043699252721969889338) (lf 5436465229) (lf 5436465229)) (node (lf 9445818463007429755056) (lf 14497054819) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 50031738707987) (lf 94567060111404) (lf 990899682509619256) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 1135032461027147876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 9371972922318135263308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007675) (lf 972878683977482252) (lf 1007675) (lf 1007675))) (node (node (lf 8191210140627843104918) (lf 1135007170716205110) (lf 999920077514719312) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 9298140892434703007788) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 9371981942711529554020) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326221) (lf 7010555462912068419604) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006739467) (lf 3260753) (lf 140751985180704) (lf 1006739467)) (node (lf 12550758563) (lf 1026940570734198874) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082885) (lf 9371783759039157452854) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 828753599156125734) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 3219847) (lf 990893084902883376) (lf 10134659219)) (node (lf 1080961228892078224) (lf 1035927980457377846) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1080978823360118984) (lf 1080966172667183162) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2007251) (lf 1022431477910601798) (lf 2007251) (lf 2007251))) (node (node (lf 120407194820747) (lf 1135001673023848492) (lf 140752253812792) (lf 120407194820747)) (node (lf 11585104751532957909018) (lf 1135001672419278892) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52232909938767) (lf 8412697195586731589710) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445872513900345131228) (lf 972865489971970062) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013854883) (lf 1135009369605242938) (lf 12013854883) (lf 12013854883)) (node (lf 918844288368394372) (lf 1026920777309929524) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274569) (lf 1022424876948422668) (lf 7047274569) (lf 7047274569)) (node (lf 3244315) (lf 846767999477399574) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 7010555464011580047382) (lf 155655)) (node (lf 55528894275619) (lf 927853678659469317) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 918836583665713204) (lf 1630279) (lf 1630279)) (node (lf 7047258153) (lf 1022439170599796748) (lf 7047258153) (lf 7047258153))) (node (node (lf 5033385995) (lf 3473749) (lf 1153012775078117412) (lf 5033385995)) (node (lf 11068262641749675245580) (lf 1144034161046044762) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510062301381) (lf 8412634131997808754742) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584211047) (lf 936839988602601510) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 3473789) (lf 936852088397889584) (lf 14161207443)) (node (lf 3557187603) (lf 927843788423544890) (lf 3557187603) (lf 3557187603)) (node (lf 1080978823225868432) (lf 1080966172667199546) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056419) (lf 118761215254608) (lf 2056419) (lf 2056419))) (node (node (lf 12684894363) (lf 100064484048948) (lf 118760008024126) (lf 12684894363)) (node (lf 105015911276699) (lf 819749695819005996) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245034143) (lf 8855464089352839921742) (lf 122610245034143) (lf 122610245034143)) (node (lf 2089087) (lf 8191102044336818536462) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3391797) (lf 972891878788300822) (lf 1335443)) (node (lf 6912663591) (lf 113258623828046) (lf 6912663591) (lf 6912663591)) (node (lf 7047028807) (lf 1080976068271767604) (lf 7047028807) (lf 7047028807)) (node (lf 1080992018976014504) (lf 124809066479636) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11610988683) (lf 3408225) (lf 1153030367264423972) (lf 11610988683)) (node (lf 130304007577741) (lf 1135033558995271782) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232238784583) (lf 1080963973643927606) (lf 52232238784583) (lf 52232238784583)) (node (lf 1974385) (lf 124809335144496) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834835) (lf 10604306484) (lf 972891880533131312) (lf 100615582834835)) (node (lf 11363716797751741530132) (lf 1144026466142371916) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 47834326425623) (lf 9372026955618059157562) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852564533) (lf 17181638779) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832607373) (lf 125353386082356) (lf 1044953873557291070) (lf 14832607373)) (node (lf 8523341879) (lf 9297996777246626889772) (lf 8523341879) (lf 8523341879)) (node (lf 843875) (lf 1135033558256894036) (lf 843875) (lf 843875)) (node (lf 9445881521099197104318) (lf 118759873429518) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 319495) (lf 3350935) (lf 140751985131546) (lf 319495)) (node (lf 3288670245) (lf 1144027564110495822) (lf 3288670245) (lf 3288670245)) (node (lf 6107537483) (lf 138546787287092) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 1022408385615937568) (lf 1958115) (lf 1958115))) (node (node (lf 1140973581) (lf 3178857) (lf 7674674288259443916838) (lf 1140973581)) (node (lf 4228259855) (lf 927836091842150444) (lf 4228259855) (lf 4228259855)) (node (lf 122609439695047) (lf 9298185933928534933558) (lf 122609439695047) (lf 122609439695047)) (node (lf 141303419347121) (lf 120958627897400) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805780631) (lf 131951999451141) (lf 118759873773624) (lf 10805780631)) (node (lf 105015777091735) (lf 119857371365462) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696389844703002698) (lf 1026932871938097228) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17114783927) (lf 1153009474932572172) (lf 17114783927) (lf 17114783927))) (node (node (lf 105014032031895) (lf 100064618512438) (lf 1044953874094161990) (lf 105014032031895)) (node (lf 4228259873) (lf 1080958476085788716) (lf 4228259873) (lf 4228259873)) (node (lf 128108474179749) (lf 1135039055815114838) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178761) (lf 999920073085534222) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253509) (lf 3391821) (lf 118759873576992) (lf 1253509)) (node (lf 8560118009301034123428) (lf 125353386082390) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 1135039055815114804) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 124807187562532) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 3506547) (lf 120960775929894) (lf 11879587985)) (node (lf 401425) (lf 126454441230388) (lf 401425) (lf 401425)) (node (lf 5436448785) (lf 9371864826031473524794) (lf 5436448785) (lf 5436448785)) (node (lf 974947) (lf 17181728956) (lf 974947) (lf 974947))) (node (node (lf 10671579275) (lf 927836090298646572) (lf 1153030368606601272) (lf 10671579275)) (node (lf 3825639449) (lf 1144046257351671920) (lf 3825639449) (lf 3825639449)) (node (lf 14832853197) (lf 9372081008709192351820) (lf 14832853197) (lf 14832853197)) (node (lf 2072701) (lf 990896381021896716) (lf 2072701) (lf 2072701))) (node (node (lf 270361) (lf 102260219002885) (lf 122060556402782) (lf 270361)) (node (lf 1613893) (lf 9371972904725949218860) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 9372081023002843512934) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178773) (lf 8191183112428646236180) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 846777895082197014) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 112159246417996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 981886979388424244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404901) (lf 124807187382286) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403045515) (lf 3408215) (lf 7674638258362913259556) (lf 10403045515)) (node (lf 11068532859376786243596) (lf 1080989263820882020) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510062301325) (lf 9371864823832450269238) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735143) (lf 140752723427366) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 3383707) (lf 1044938479454978096) (lf 1220629)) (node (lf 3959840787) (lf 1026922980225876026) (lf 3959840787) (lf 3959840787)) (node (lf 6107619411) (lf 8486484160886587736122) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 1022439175163199568) (lf 1859763) (lf 1859763))) (node (node (lf 12684845197) (lf 112159112134708) (lf 14765719740) (lf 12684845197)) (node (lf 9224218816401005428890) (lf 8486322023603420708908) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610177917086) (lf 9372081009808703979598) (lf 122610177917086) (lf 122610177917086)) (node (lf 14093884496544365527102) (lf 7674638246268285353998) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1089541) (lf 3359031) (lf 1044953870872936470) (lf 1089541)) (node (lf 127005875314855) (lf 981897974504865797) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512069) (lf 113255469662260) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 1022405086409916438) (lf 892971) (lf 892971))) (node (node (lf 13758505101) (lf 3514795) (lf 140751985213476) (lf 13758505101)) (node (lf 6936768500368374268044) (lf 1144040758250029158) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232104501263) (lf 1026920777310191670) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510795824) (lf 140752723509296) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 711652314142883974) (lf 112160789856261) (lf 120960776011824) (lf 711652314142883974)) (node (lf 31339772796951) (lf 1026933975342153806) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104422856248672278) (lf 8043708269816829296716) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023543) (lf 140752723886174) (lf 2023543) (lf 2023543))) (node (node (lf 990895282853200012) (lf 131950455947316) (lf 1153043563148984382) (lf 990895282853200012)) (node (lf 8523341883) (lf 8043699245025388494892) (lf 8523341883) (lf 8523341883)) (node (lf 1892579) (lf 1144052852273938516) (lf 1892579) (lf 1892579)) (node (lf 17249059068) (lf 1153025967741452302) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1368199) (lf 3473729) (lf 972868789714862112) (lf 1368199)) (node (lf 7046832169) (lf 125353251864660) (lf 7046832169) (lf 7046832169)) (node (lf 6107521091) (lf 138546787303476) (lf 6107521091) (lf 6107521091)) (node (lf 1859787) (lf 1022424878290599968) (lf 1859787) (lf 1859787))) (node (node (lf 2214731789) (lf 3506539) (lf 8560118003799113007142) (lf 2214731789)) (node (lf 4228177935) (lf 1026915283644481580) (lf 4228177935) (lf 4228177935)) (node (lf 8781650092566125297862) (lf 9371981917422762115126) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132506789224625) (lf 1044959920468590648) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12416393365) (lf 138549069389948) (lf 140750106329144) (lf 12416393365)) (node (lf 105015642841255) (lf 139648580960342) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825607806998102042) (lf 8412697194487219961932) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1693418338862825528) (lf 7010555458514021908492) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 122608365592731) (lf 1026920779524898870) (lf 8560289158177139441734) (lf 122608365592731)) (node (lf 175926021586976) (lf 1026915279752052780) (lf 175926021586976) (lf 175926021586976)) (node (lf 8707908163813707907236) (lf 9298185953719744233562) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293449) (lf 1153049057485979662) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384593) (lf 3359055) (lf 972881983854592032) (lf 1384593)) (node (lf 352291) (lf 138546787303429) (lf 352291) (lf 352291)) (node (lf 59928820162629) (lf 837769591886659638) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 936838890701586468) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 3408249) (lf 140752253665318) (lf 1543675923)) (node (lf 132503030833321) (lf 837769596852715574) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858317001) (lf 8855364999165921312826) (lf 114912858317001) (lf 114912858317001)) (node (lf 811091) (lf 1022425980218163268) (lf 811091) (lf 811091))) (node (node (lf 14698111123) (lf 1026915281966759980) (lf 1153035866164822072) (lf 14698111123)) (node (lf 101717040758936) (lf 918828887084269612) (lf 101717040758936) (lf 101717040758936)) (node (lf 1826911) (lf 1080977167783460942) (lf 1826911) (lf 1826911)) (node (lf 208915598884972) (lf 120960775716876) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 88521290481808) (lf 102263507566650) (lf 140753059381352) (lf 88521290481808)) (node (lf 55531042054213) (lf 9372080991117006307372) (lf 55531042054213) (lf 55531042054213)) (node (lf 8781695141208057757862) (lf 1022398488668962828) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162391) (lf 1153025968144105492) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1597573) (lf 3440941) (lf 8191183113528157863958) (lf 1597573)) (node (lf 125905692565667) (lf 1026932874152804428) (lf 125905692565667) (lf 125905692565667)) (node (lf 927851487757353094) (lf 1135009369000722484) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 132506789404841) (lf 1022431474152505358) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624369291) (lf 3359067) (lf 1153018272636338212) (lf 13624369291)) (node (lf 103915460059301) (lf 1135032459483644004) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132676) (lf 8412643139197063512118) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1040495) (lf 138001327194160) (lf 1040495) (lf 1040495))) (node (node (lf 10182981044251920580612) (lf 3506559) (lf 990896383437815856) (lf 10182981044251920580612)) (node (lf 12550824099) (lf 1144016570537721914) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 8486529196882861523002) (lf 14698569875) (lf 14698569875)) (node (lf 1024117) (lf 140754334384208) (lf 1024117) (lf 1024117))) (node (node (lf 12684894357) (lf 113258757996596) (lf 972886383914434622) (lf 12684894357)) (node (lf 16980091067) (lf 7527109346167288709164) (lf 16980091067) (lf 16980091067)) (node (lf 6376005665) (lf 139646433149012) (lf 6376005665) (lf 6376005665)) (node (lf 141304358953151) (lf 7010591488410552565774) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 565253) (lf 3506487) (lf 972865490777276442) (lf 565253)) (node (lf 8486322021408760414342) (lf 1035941173053407310) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399365) (lf 1080977167783411764) (lf 14027399365) (lf 14027399365)) (node (lf 811083) (lf 1022425977131155478) (lf 811083) (lf 811083))) (node (node (lf 9961593089371192508422) (lf 3457381) (lf 6789194543922755797030) (lf 9961593089371192508422)) (node (lf 8707709974640019669132) (lf 1144046255808168048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858300615) (lf 1144014369366655030) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192074417) (lf 103366442049592) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1253401) (lf 113260301967438) (lf 999920075367235632) (lf 1253401)) (node (lf 34638307680279) (lf 1144027565653999694) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564262040) (lf 112155958083660) (lf 14564262040) (lf 14564262040)) (node (lf 974903) (lf 6493893502061884063756) (lf 974903) (lf 974903))) (node (node (lf 105014166282395) (lf 139646903238708) (lf 999917877686157380) (lf 105014166282395)) (node (lf 140200551866527) (lf 8412643133699505373228) (lf 140200551866527) (lf 140200551866527)) (node (lf 59930430971973) (lf 1135026961187029078) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162371) (lf 990906276760911886) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598041) (lf 3195205) (lf 1153018272367902752) (lf 598041)) (node (lf 12416524455) (lf 131950455947348) (lf 12416524455) (lf 12416524455)) (node (lf 14698520779) (lf 1080983764853276724) (lf 14698520779) (lf 14698520779)) (node (lf 1663147) (lf 124809335013408) (lf 1663147) (lf 1663147))) (node (node (lf 5436088337) (lf 3441009) (lf 120958896881702) (lf 5436088337)) (node (lf 11142328850567661961254) (lf 100066161770548) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 8781650092566125265038) (lf 7600977394952135344186) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8892402629997261095088) (lf 124807724630084) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14564139161) (lf 139648581034110) (lf 990896383974686776) (lf 14564139161)) (node (lf 9076653869361651925142) (lf 1144034162723766362) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 8486529206778466173004) (lf 121510733373595) (lf 121510733373595)) (node (lf 1024123) (lf 1153018271025725452) (lf 1024123) (lf 1024123))) (node (node (lf 122608365592719) (lf 1080963975053443126) (lf 999917878491463760) (lf 122608365592719)) (node (lf 97322144410151951708749891) (lf 1144008871808516140) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 65428391796839) (lf 9298239996915272777818) (lf 65428391796839) (lf 65428391796839)) (node (lf 3244301) (lf 1153009475469443092) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646761) (lf 3178833) (lf 972891879459389472) (lf 1646761)) (node (lf 11611234467) (lf 139646903238742) (lf 11611234467) (lf 11611234467)) (node (lf 12249124497688531386436) (lf 8486340043499488362550) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175177901) (lf 140752723410980) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812127763) (lf 3506553) (lf 7010591507102250238000) (lf 1812127763)) (node (lf 1080961228892078224) (lf 100066162032694) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595473) (lf 981886979388637242) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023669) (lf 1022439174357893188) (lf 2023669) (lf 2023669))) (node (node (lf 102815008776339) (lf 1080958477495304236) (lf 140751985377336) (lf 102815008776339)) (node (lf 12416516248) (lf 981879282806980652) (lf 12416516248) (lf 12416516248)) (node (lf 6376054863) (lf 1080977167783477326) (lf 6376054863) (lf 6376054863)) (node (lf 141304224653533) (lf 7674512145478718750734) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11476967587) (lf 1080966174076698682) (lf 11476967587) (lf 11476967587)) (node (lf 112713432342723) (lf 100061195714612) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454243941) (lf 1022418279878557708) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326231) (lf 972865490508840982) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597575) (lf 3408175) (lf 7674701301061115166742) (lf 1597575)) (node (lf 1026913085091496068) (lf 1144026464464650316) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1035941177349128326) (lf 112155958018100) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080992019110461608) (lf 1022418280415428628) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9887797105876965343236) (lf 3490139) (lf 118759873609764) (lf 9887797105876965343236)) (node (lf 97318390243469) (lf 1144039658738401380) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 100061330178102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194319) (lf 1022431476434206768) (lf 16175194319) (lf 16175194319))) (node (node (lf 10256632912558071889926) (lf 94568604295212) (lf 1153029268558086192) (lf 10256632912558071889926)) (node (lf 29140480991253) (lf 981896879556739148) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531287650685304852) (lf 8855473085556978401338) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8389566565) (lf 124809469689950) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832607393) (lf 119855693643828) (lf 990906279982137406) (lf 14832607393)) (node (lf 4228341815) (lf 8043618180232095678508) (lf 4228341815) (lf 4228341815)) (node (lf 193520355377184) (lf 1135026961187029076) (lf 193520355377184) (lf 193520355377184)) (node (lf 140204310257855) (lf 972878684111699982) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1613957) (lf 3440955) (lf 990896381961420826) (lf 1613957)) (node (lf 2751782949) (lf 1135020364721520718) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 119852807913524) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 1022421579353014298) (lf 1958125) (lf 1958125))) (node (node (lf 7600770206283894702214) (lf 3408231) (lf 1153018272770555942) (lf 7600770206283894702214)) (node (lf 3288686607) (lf 94568603615276) (lf 3288686607) (lf 3288686607)) (node (lf 114912858267791) (lf 9298140897932261146678) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419347177) (lf 1022431476971077688) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2214797333) (lf 119857371717722) (lf 1153049059767681072) (lf 2214797333)) (node (lf 93696104730989123407855638) (lf 126454441230420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564262040) (lf 1080976068271833164) (lf 14564262040) (lf 14564262040)) (node (lf 7986798679) (lf 1152999579327774732) (lf 7986798679) (lf 7986798679))) (node (node (lf 105014166282383) (lf 837769595309211702) (lf 8560226107782356140102) (lf 105014166282383)) (node (lf 139650796044446) (lf 94563772039212) (lf 139650796044446) (lf 139650796044446)) (node (lf 107598678076773038304280644) (lf 1135032458745249878) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3416479) (lf 120960775733262) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253511) (lf 3211591) (lf 8560118000500578123808) (lf 1253511)) (node (lf 15637749925) (lf 139646433132551) (lf 15637749925) (lf 15637749925)) (node (lf 13893197963) (lf 1080989262411497524) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 140754333990944) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456911) (lf 3539313) (lf 1153030367398641702) (lf 11879456911)) (node (lf 1450033) (lf 10603888692) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 8412634134196832010298) (lf 62127843434573) (lf 62127843434573)) (node (lf 974965) (lf 15235481788) (lf 974965) (lf 974965))) (node (node (lf 50031738707979) (lf 819749699107340332) (lf 1153029269094957112) (lf 50031738707979)) (node (lf 1515577) (lf 1144039660281905252) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 9298194953222417596492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072827) (lf 1153022669072302092) (lf 2072827) (lf 2072827))) (node (node (lf 8191210140627843104910) (lf 1144014369836744758) (lf 140752254009424) (lf 8191210140627843104910)) (node (lf 13624729795) (lf 9371927868729675431980) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 9372026978707803340900) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162383) (lf 7674638249566820237332) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1812045835) (lf 3342673) (lf 140752253616160) (lf 1812045835)) (node (lf 12550758539) (lf 1026940570868416602) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301387) (lf 7600977392753112088630) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484301) (lf 124807187578918) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013707411) (lf 3375485) (lf 8560118009296671146032) (lf 12013707411)) (node (lf 1466419) (lf 1080963976731164726) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 1135009369000935482) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007219) (lf 124809066889286) (lf 2007219) (lf 2007219))) (node (node (lf 120409073901723) (lf 1144008871808172037) (lf 8560289150480558047288) (lf 120409073901723)) (node (lf 11585104751532957843482) (lf 1144008871808237612) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364451415) (lf 8486484171881704013902) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445872513900345131196) (lf 1153009475066789902) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013887651) (lf 1135009369000722439) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 1035927976698888244) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274537) (lf 1022425976460066828) (lf 7047274537) (lf 7047274537)) (node (lf 3277083) (lf 7674593214670058078230) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 155659) (lf 3260709) (lf 972874286601994262) (lf 155659)) (node (lf 29140078370853) (lf 927853678659469319) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630151028807) (lf 927843783054671924) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584161865) (lf 140752723214348) (lf 7584161865) (lf 7584161865))) (node (node (lf 9597722763) (lf 3490133) (lf 6789194542823244169252) (lf 9597722763)) (node (lf 11068532859376786292772) (lf 1144034161180262490) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323589) (lf 8486421108292781178934) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523751535) (lf 1022431475763118118) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013756563) (lf 3506557) (lf 118759873708080) (lf 12013756563)) (node (lf 3959873587) (lf 102265185271866) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1135009369000951866) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 124809066971216) (lf 2056403) (lf 2056403))) (node (node (lf 14832378011) (lf 100064618266676) (lf 118760544895046) (lf 14832378011)) (node (lf 9224227824150620029098) (lf 819749695953223724) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699612319) (lf 9371972923417646891086) (lf 140202699612319) (lf 140202699612319)) (node (lf 14093884496544902529118) (lf 1153012773601722382) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597587) (lf 3424565) (lf 1153035863883120662) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 113258758045774) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416069) (lf 1135019264605519924) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 1044959918052671508) (lf 909421) (lf 909421))) (node (node (lf 13758472331) (lf 3440993) (lf 972891879727824932) (lf 13758472331)) (node (lf 103915460010125) (lf 1144040757645852677) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 1135007169977679926) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 138003474677808) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100615985504407) (lf 100066162434102) (lf 990906279042613296) (lf 100615985504407)) (node (lf 11363716796102272647188) (lf 113260301549646) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 65427317907527) (lf 9372080998813587701818) (lf 65427317907527) (lf 65427317907527)) (node (lf 7852433461) (lf 17181925592) (lf 7852433461) (lf 7852433461))) (node (node (lf 846764701211852940) (lf 126452763508788) (lf 140751985426494) (lf 846764701211852940)) (node (lf 1040447) (lf 9371783753541599313964) (lf 1040447) (lf 1040447)) (node (lf 811075) (lf 1144040757645852756) (lf 811075) (lf 811075)) (node (lf 9408965512754617893054) (lf 140750105985038) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 581639) (lf 3375425) (lf 140752253567002) (lf 581639)) (node (lf 3825541157) (lf 8926183508) (lf 3825541157) (lf 3825541157)) (node (lf 5302214723) (lf 139646433132596) (lf 5302214723) (lf 5302214723)) (node (lf 2056431) (lf 1022413883174158368) (lf 2056431) (lf 2056431))) (node (node (lf 2214731791) (lf 3359083) (lf 972878685722312742) (lf 2214731791)) (node (lf 4228210727) (lf 94568603877420) (lf 4228210727) (lf 4228210727)) (node (lf 113813078204559) (lf 9371972910223507357750) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057660081) (lf 124809335210040) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416393367) (lf 131951999623280) (lf 120958897029176) (lf 12416393367)) (node (lf 135802505339063) (lf 125354929586262) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765696389844703002650) (lf 1080976068271849548) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16577781943) (lf 7674584201973245181964) (lf 16577781943) (lf 16577781943))) (node (node (lf 122606218076311) (lf 100064618528822) (lf 140751985492038) (lf 122606218076311)) (node (lf 3825606689) (lf 1135001672419541036) (lf 3825606689) (lf 3825606689)) (node (lf 130307497435301) (lf 1144046255204073558) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211529) (lf 140752253468686) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384581) (lf 3440973) (lf 999902482107449376) (lf 1384581)) (node (lf 1400875) (lf 126452897726550) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1144046255204073524) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693613) (lf 1022424878559035428) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027071633) (lf 3539315) (lf 999917875672891430) (lf 14027071633)) (node (lf 925745) (lf 131951999451188) (lf 925745) (lf 925745)) (node (lf 7583965257) (lf 927843783591706682) (lf 7583965257) (lf 7583965257)) (node (lf 974931) (lf 1022424880303865918) (lf 974931) (lf 974931))) (node (node (lf 12550660251) (lf 94567060373548) (lf 972891881070002232) (lf 12550660251)) (node (lf 466997) (lf 1144052854421438588) (lf 466997) (lf 466997)) (node (lf 16980353243) (lf 113255469711438) (lf 16980353243) (lf 16980353243)) (node (lf 1711436586065756268) (lf 1153030365653811212) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 270353) (lf 102263507550266) (lf 127558114541672) (lf 270353)) (node (lf 55530505150531) (lf 9371981911925203976236) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 9372081028500401651824) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195157) (lf 118759873478676) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 7674674279463350894614) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 112159112216652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848774) (lf 1026922976333217844) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608659657) (lf 1022421578547707918) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11476787339) (lf 3424599) (lf 972874287541518372) (lf 11476787339)) (node (lf 97318390292645) (lf 1080989262411497479) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 927841584434233398) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927759) (lf 1022418282294476848) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801122323) (lf 3408255) (lf 140750106263600) (lf 46732801122323)) (node (lf 12550856883) (lf 1035930179480633402) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 8855419042361449857082) (lf 6107586627) (lf 6107586627)) (node (lf 1728691) (lf 1044959922079203408) (lf 1728691) (lf 1728691))) (node (node (lf 14832328845) (lf 112159246352436) (lf 122060287737950) (lf 14832328845)) (node (lf 9224227823600260169882) (lf 8855256905078282829868) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139652943790238) (lf 119852807929940) (lf 139652943790238) (lf 139652943790238)) (node (lf 115457101795695841518534718) (lf 990888684574605326) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 106501) (lf 3408183) (lf 140751985098774) (lf 106501)) (node (lf 127005875298467) (lf 981897974504865799) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399367) (lf 981897974504865844) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 1022407285433204758) (lf 909411) (lf 909411))) (node (node (lf 13758734477) (lf 3375461) (lf 999920074561929252) (lf 13758734477)) (node (lf 8707709976289488486564) (lf 1135039056419192944) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929465414) (lf 1035927976699150390) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488242360368) (lf 140754334122032) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 819738705199775878) (lf 112160790323276) (lf 999917876343980080) (lf 819738705199775878)) (node (lf 34638441930791) (lf 1035941174596911182) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419007622332438) (lf 8412643151291691417676) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1040503) (lf 140754334498910) (lf 1040503) (lf 1040503))) (node (node (lf 990895282450497676) (lf 138547391594548) (lf 1153049060707205182) (lf 990895282450497676)) (node (lf 8523341879) (lf 9298077842039919706156) (lf 8523341879) (lf 8523341879)) (node (lf 1859779) (lf 1026940568519524438) (lf 1859779) (lf 1859779)) (node (lf 141304291885296) (lf 7674728318260832927758) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1630343) (lf 3522881) (lf 1153012774809681952) (lf 1630343)) (node (lf 7046897705) (lf 126452763508820) (lf 7046897705) (lf 7046897705)) (node (lf 6107521035) (lf 139646433148980) (lf 6107521035) (lf 6107521035)) (node (lf 1859755) (lf 1022425977802244128) (lf 1859755) (lf 1859755))) (node (node (lf 3288473613) (lf 3285391) (lf 1153022670817132582) (lf 3288473613)) (node (lf 7449600039) (lf 1080958479173025836) (lf 7449600039) (lf 7449600039)) (node (lf 8191291231262545068174) (lf 9298239977124063477814) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419117745) (lf 140749837197368) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14563877013) (lf 138549069316103) (lf 7305766438277950718008) (lf 14563877013)) (node (lf 105015642742935) (lf 1026940572411920474) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350227) (lf 8855419052257054507084) (lf 122610379350227) (lf 122610379350227)) (node (lf 206716105818168) (lf 7674638245168773726220) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 105014031999119) (lf 1026920777309929479) (lf 1153043563685855302) (lf 105014031999119)) (node (lf 1441185969377509408) (lf 1035922479141011500) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9003056068993060733092) (lf 9371972930014716657754) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326217) (lf 972859992816402452) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646737) (lf 3408207) (lf 990896382364074016) (lf 1646737)) (node (lf 483371) (lf 138547391594582) (lf 483371) (lf 483371)) (node (lf 44535388872717) (lf 837769592020877366) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 124809066610724) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 3424633) (lf 1153043561538371622) (lf 1812111379)) (node (lf 132503030833297) (lf 918834390145531958) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595533) (lf 9298086856935755857978) (lf 132505178595533) (lf 132505178595533)) (node (lf 811059) (lf 1022431477776384068) (lf 811059) (lf 811059))) (node (node (lf 12550627467) (lf 1026915282100977708) (lf 120960776077368) (lf 12550627467)) (node (lf 12416630952) (lf 927836086473228332) (lf 12416630952) (lf 12416630952)) (node (lf 6376087639) (lf 1135020364117213262) (lf 6376087639) (lf 6376087639)) (node (lf 1711436586065756268) (lf 999917873928060940) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2617548835) (lf 102263641784378) (lf 140752388325470) (lf 2617548835)) (node (lf 55531042086981) (lf 837769590141796404) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076843046387410583718) (lf 1022399588180606988) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211543) (lf 120960775782420) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 1153022669743390742) (lf 1138823)) (node (lf 125905692598437) (lf 1080976069681348684) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 1144016568389681204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 124809066430478) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 972878685588095012) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 1144039658134208517) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 8855364996966898057270) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909391) (lf 1022421580829409328) (lf 909391) (lf 909391))) (node (node (lf 83572884127876) (lf 3539327) (lf 1153025970023153712) (lf 83572884127876)) (node (lf 12550824083) (lf 927853684028194892) (lf 12550824083) (lf 12550824083)) (node (lf 119860928987282) (lf 8855464078357723643962) (lf 119860928987282) (lf 119860928987282)) (node (lf 958565) (lf 14765719651) (lf 958565) (lf 958565))) (node (node (lf 14832378005) (lf 8926167092) (lf 990900782423916606) (lf 14832378005)) (node (lf 16980091053) (lf 7600896322462261133356) (lf 16980091053) (lf 16980091053)) (node (lf 23623090256) (lf 1026940568519524436) (lf 23623090256) (lf 23623090256)) (node (lf 141304358887647) (lf 7231952417295469838350) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1155205) (lf 3522871) (lf 7010555466210603302938) (lf 1155205)) (node (lf 1035927981128999046) (lf 1080977169192976462) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14564270277) (lf 1135020364117164084) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 1022431474689376278) (lf 811051) (lf 811051))) (node (node (lf 113810124972175) (lf 3506533) (lf 7010555472807673069606) (lf 113810124972175)) (node (lf 8707709976289488437388) (lf 1144052852743716988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609573945547) (lf 8412697182392592056374) (lf 122609573945547) (lf 122609573945547)) (node (lf 141303419363537) (lf 1022421581366280248) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1677910037) (lf 10604306516) (lf 1044956071641022512) (lf 1677910037)) (node (lf 34638307581975) (lf 10603905108) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777816) (lf 981896874993287244) (lf 1777816) (lf 1777816)) (node (lf 8523800679) (lf 6789041407241773760524) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521357582479) (lf 139646432870407) (lf 140751985475652) (lf 88521357582479)) (node (lf 140200551833759) (lf 8855364991469339918380) (lf 140200551833759) (lf 140200551833759)) (node (lf 59930430971941) (lf 1144034160575987798) (lf 59930430971941) (lf 59930430971941)) (node (lf 3195139) (lf 8191291195521168441358) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598057) (lf 3260741) (lf 846777895753285664) (lf 598057)) (node (lf 15637749927) (lf 138547525812308) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 1135026961187029044) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 1022439171941974048) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5436219409) (lf 3457393) (lf 7674701309857208188966) (lf 5436219409)) (node (lf 11142328842870677880846) (lf 102265185058868) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 8781650092016033906830) (lf 918836584202731578) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9445818464107209818288) (lf 124807858847814) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7969822190145161576596) (lf 94561490010117) (lf 8191210153817619808312) (lf 7969822190145161576596)) (node (lf 9076626847213796245654) (lf 1035953269224816740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 8855464088253328293964) (lf 122610245066907) (lf 122610245066907)) (node (lf 1040507) (lf 7231952416195958210572) (lf 1040507) (lf 1040507))) (node (node (lf 7010483411371519295630) (lf 1080963975187660854) (lf 1044953874765250640) (lf 7010483411371519295630)) (node (lf 13356277955) (lf 8412697176895033917484) (lf 13356277955) (lf 13356277955)) (node (lf 65427989127239) (lf 9372026973210245202010) (lf 65427989127239) (lf 65427989127239)) (node (lf 3260685) (lf 7231862348601457147924) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7379454317793767374980) (lf 3211601) (lf 1153035864554209312) (lf 7379454317793767374980)) (node (lf 12550774955) (lf 139646433148935) (lf 12550774955) (lf 12550774955)) (node (lf 12249124497688531386380) (lf 8855274924974350483510) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484325) (lf 1022413883576811558) (lf 16980484325) (lf 16980484325))) (node (node (lf 3422740499) (lf 3539321) (lf 7674674293757002055728) (lf 3422740499)) (node (lf 131953275011216) (lf 981884784928833590) (lf 131953275011216) (lf 131953275011216)) (node (lf 132505178579145) (lf 1026922976333430842) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056437) (lf 1044959921273897028) (lf 2056437) (lf 2056437))) (node (node (lf 120407194820755) (lf 1080958476085460999) (lf 999920075904106552) (lf 120407194820755)) (node (lf 1531963) (lf 1026915279751774252) (lf 1531963) (lf 1531963)) (node (lf 8523604055) (lf 1135020364117229646) (lf 8523604055) (lf 8523604055)) (node (lf 141304224653501) (lf 6125039686479826386958) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12013838499) (lf 1080966174210916410) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 100061329932340) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047274597) (lf 124807187365900) (lf 7047274597) (lf 7047274597)) (node (lf 3162395) (lf 1153009475603660822) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204363) (lf 3440943) (lf 990896381692985366) (lf 1204363)) (node (lf 1026915284114751620) (lf 1144026463994478599) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 981896874993221684) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 124807187431444) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 81000834017446539126980612) (lf 3539291) (lf 140750106165284) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 1080990363332509798) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 981884780365381686) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 936845487771353136) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777027746147745798) (lf 10603626501) (lf 972886382974910512) (lf 10256777027746147745798)) (node (lf 31339638464533) (lf 1026932875830526028) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308434414017740820) (lf 9298194943326812946490) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566549) (lf 127558584303720) (lf 8389566549) (lf 8389566549))) (node (node (lf 12684796045) (lf 119855827861556) (lf 1153035866567475262) (lf 12684796045)) (node (lf 516155) (lf 8412553061706957799468) (lf 516155) (lf 516155)) (node (lf 23622975520) (lf 1144034160575987796) (lf 23622975520) (lf 23622975520)) (node (lf 9445881521099734106334) (lf 990893082621181966) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1105927) (lf 3473723) (lf 972891879056736282) (lf 1105927)) (node (lf 3288670247) (lf 1135020364117164039) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 125351037141044) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 1022424877887946778) (lf 1941731) (lf 1941731))) (node (node (lf 927820697673220230) (lf 3424615) (lf 846777896155938854) (lf 927820697673220230)) (node (lf 4228259879) (lf 819749700785061932) (lf 4228259879) (lf 4228259879)) (node (lf 131406606508239) (lf 9371927874227233570870) (lf 131406606508239) (lf 131406606508239)) (node (lf 132507057856721) (lf 118759604641848) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3825410069) (lf 119857371734106) (lf 855787295641944120) (lf 3825410069)) (node (lf 105015777091763) (lf 131951999451220) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 1135019264605585484) (lf 1794139) (lf 1794139)) (node (lf 7986798647) (lf 6789068428839538032652) (lf 7986798647) (lf 7986798647))) (node (node (lf 122606352326799) (lf 918834388602028086) (lf 1153035867104346182) (lf 122606352326799)) (node (lf 139650796011678) (lf 981879282807242796) (lf 139650796011678) (lf 139650796011678)) (node (lf 107598678076773038304280612) (lf 1144039658134208598) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3514795) (lf 999917874062278670) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384583) (lf 3227975) (lf 1153022670414479392) (lf 1384583)) (node (lf 12416589993) (lf 139647037456468) (lf 12416589993) (lf 12416589993)) (node (lf 14698504387) (lf 1144039658134208564) (lf 14698504387) (lf 14698504387)) (node (lf 7584194637) (lf 1022408385884373028) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940559) (lf 3359091) (lf 972891879862042662) (lf 14026940559)) (node (lf 401453) (lf 10603905076) (lf 401453) (lf 401453)) (node (lf 5436465225) (lf 8486421110491804434490) (lf 5436465225) (lf 5436465225)) (node (lf 958563) (lf 15235514556) (lf 958563) (lf 958563))) (node (node (lf 1270046982567772170) (lf 819749699241558060) (lf 7674737348549831868472) (lf 1270046982567772170)) (node (lf 3825655861) (lf 1135033560538775654) (lf 3825655861) (lf 3825655861)) (node (lf 9224362949183415074970) (lf 9371981929517390020684) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089211) (lf 118759873413132) (lf 2089211) (lf 2089211))) (node (node (lf 8191210140627843072142) (lf 1144014369970962486) (lf 8560289163674697580624) (lf 8191210140627843072142)) (node (lf 14161600707) (lf 8486529189186280128556) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 9372081021903331885156) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211535) (lf 972874286467776532) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1812062219) (lf 3375445) (lf 1153043561135718432) (lf 1812062219)) (node (lf 837764100167843978) (lf 1035947770123173978) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082829) (lf 918834385179476022) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484269) (lf 1022421580158320678) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 3391869) (lf 1153022671488221232) (lf 14161191059)) (node (lf 3691421747) (lf 1135007172259708982) (lf 3691421747) (lf 3691421747)) (node (lf 8855378520966094717072) (lf 1144016568389894202) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023651) (lf 1022439174492110918) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539877081226) (lf 1144008872278605868) (lf 1153043562746331192) (lf 8043618172539877081226)) (node (lf 11585104749883086422042) (lf 6863008545114027376684) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451407) (lf 8855419053356566134862) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445872513900345000124) (lf 7674584203072756809742) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8338730055520019054755) (lf 1135009369739460666) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026930679425286276) (lf 1080963973643681844) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584161893) (lf 1022431474018287628) (lf 7584161893) (lf 7584161893)) (node (lf 3359011) (lf 990883187553255446) (lf 3359011) (lf 3359011)))))))
set_option maxRecDepth 524288 in
private def p37945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35e26c1d3711b6e15d46c153718aee15e46b9536f829204aa9b6c41909ad20c64788830a6d71c94471c8f111c61bca412c90110491f7647c87dca69b4dac9a68db4a6d715f42c08d80a5371cf4295929b0bb51f4e47d87d2a6d3039403b536781ce01da9b2c0430fde047a9b1c5731b5d4d861f2851894fb29f453d8076a6bf0164107935d90061f1a3e5c7cb022a233c3f4535b8f9223a443c535985de01da9abc25f05e120164748804a6ab2a6454e8076a6a71d7c9a8c7630779481690283c8a69f055403b534d8afe35da9a5c26b06f94936904871f24994d261ad83530202051c09653478ec21a8c22d87a70e021562996c7610aba156c324932ca68b4c7c2af86570a2a144c13c934384ea00aa9a0c0e703da01cc281533f82ce485e1c89216a67b0c5c18a92c69087210c428889ea60f1d7c3a1869f0f4148f691e8894a56303940f648c7a60e1e82447c8f1111d18ee31d86a92562231a99dc85110854ce641988c191b2230299bc577266b14cc8f5533385be0b62485c90b10721e263ab87890dd20de2998c8a50b314cbe92088fca65b1c043d352918eb60e74948532b8a1a15bc2a2532981d21414993c07505f54c963b1877d0dfa0e1a991c90111494a762d2929ca6431cdc3468786a63f1934385855ea63b10242ed531b8c3a4c6612f8374a62f13bc268531585be0f32989c45109294c4621c8076a5971d8c8fe838d23fe0c5418b92ca8fef23e43fb527da4fa01628fec7630caa09ec13e91fca61f10fc03b530d8a1a14b2985c5e50c411f0e3e18810a61319cc36853078e060e1a982c6870f0d232e465863aa6071a6c3cf530188b64b82964c7630e1e0c5418b92c90ac11ef63de88fea5ff137435652fd82ce14da97cc68125f14bee13b839125f302bc15952f7921a22523c6c7570f194bd6349878ca46b1d8c91a52f38d361e92978c8ff12022122436d23d10d922ae39d878a8f7f1efc45552ef820204ca94ac763061e4a52976c569093514de3b1830f07620e22299c53300e614da975c763076a1e9a974d28310354b9e05b82f085ef098417842f385ee01b417952e5912a1f0c46886aca5c71a543ab873b075e1e22970c69d0cad4b7e22e845900551d9e3ab876725464b763ab87370d1a1e222efc5a50bbd4abe22892aea5b71ea43d052d984ae09442e552d78f86231c31d48c98c760b54464890110394b5631d88fd121a231a969c67524ca08ca968c5ad0b6208ca44ec7bf11394b3e2bf84490d261d5c36e86e10f0e14042a252cd9202225a965c4612593117c01552c788ae114c01552c58f0e14062808896a58702541f0810900554b061c9867f055d4afe17586aa917f22fc48852bd8b5e16c401552bb8e7216043c3486991b221a295cc6ab256f23fc48088d2a56b480c46852b390364ac648688d0a55f1a0492f52ad8d0e4aae3ab8788a5530bac35652a78b561ca433b85caa54b16ac33d925ea5474a0c48548bf91e222fa950c26f05a94a7e13482e105a90dc61b8863aa53b10242ef529b9182236444852998f1e4a0416a52978c76226c46c88caa52b0ec41c35293815e0ad2948c30706f14a3e31686390d5a0af4259528d84de0c1c1c0528b8cba23163aa87668f0f1d5c3c3485b90b62312944c4e10d594a1e13782e705a94a1644a9283921a23f2410c8d910414a0641088d9122549fe07d811684630134118527d919e1f2a93dc3130e2204141aa527987ae105a93bc03b04a207cc10e5275809a094c1185273868e0dca07ec0ff01fa1c42938c039029a01da2f3c5ad0bce195a937c1f3043149b60f9821aa4d7013c1ee8451082949a602682750465499e92f86570ec205fa932c25304a20aba931c1f904fd47e68fc92610836106425d83d709294986216842f092947e626291f8a4bf1d8c13b8656a4bb1a842288656a4b7115432b52598d92141292bc04f086601da92ac5ad0ebe1d0c388480391f6200a929c15103d949460268253046d216e47c885aa49f1f0c3b7c8fd0edd4936315876ea49709dc15a818f071949263ae86770e521df2923c43d00ed18a6314876f11fa1f0c41c88df06f218dc37946298c5218b43798379248b238c478883ca48701ac29a48cd90d618ec3df88cc82f71424295417782ee05ec0155241921a20e291fd22b0b2d48f648688a28a031ef448744fb89f601bc280523b89b6110c23b51fba3f6158291cc757075a1a54137878d244a0df2910c5a30e4a199c9105237912a142c1f787c310fe14622e4c5ab0b9148d61c4838b0dfa190c3c152338fe223a43f052318eae1a541d3878ca45f1d5c34984490f0e1b9c2a2522d8eba19f422a87830df6157a427c917079a1f063e0884ea457480c45152298eda18b41bc52278e4219ac3b4521d86f61b8c90e5225921e20ee480883aa4470c041bc52218416170290fc4db0b2d48761be862d0ed1486e21c8622a4331d5c44a88970f861ef447e890f0ece189c3c3521784ee0e2a90ac30f077d484e3ab869504d21e24908c63b121e0dc648088c886df0dc4038836ea41f1c543348768a41b1ccc905c71b06ce1d3a904c7590a161512903c2df0d2a0e9c1e48789240b211c901c90d12154806335876ca3ff157c387838ca3fb157c8fdc5130a2a00aa8fcc3dd083947de3a287a6a3eb15d42218409095d1876035807105f5186e30d80750c39) (ReplayFast.packedGroup 6 0x1d849a2528f8d2e4a3a946c7572531492e3b1924aa5071d5431452298eaa48a2937c04927b5493600b936ca45f169494d5223a77a4d2290ec7552499481e02692d2a3f71d848fd5201807649ba8ffc755243947e63ab9206a3eb1cf498e48c78ebe231a486c04f23f1242e3b191fe920315fc91748fb8d1e47d247cc5a527a523c63af928291df1d6c91148e980864dd2473c5a526fd239612f936891bf1d5c48548d98eb64d2a46bc7592655233e3aa920091971a2c94f48bb8d024a4a459c75f25b522c61d4928c91571d5c455437d8eb60df22dec5a30b79044e01881128bb716942ed420f8066083a108c03304210836019820c87e700d41f943f1806a0fc204fc02f013d028601780a0813700bc04d409d805e0272051c02f0145047e021811e8247010c09141218086048208ec043023902d602080b4844f0114113411580620452206c0470819102e023840a881f011c207478b8eae1e2a2eec5a50bb9204e480881290cb2404432488192022202456c90111611f3e48687ce87ab24341ea47cd921a1f32445c90d117521ee486888a905b2434416400d919e003242bc8cf10ad201e46788068faf233c3eb47e3919e1f8a430c8cf10f5217e46788608f7323a43dc480d91d220323f8c8e90fe12146474885e906f214441b482b90a220aa40cc8511031224e4568892910f22b4443486b915a21aa450c8d9119507c646c81f09107236446b487d91e223ba413c8f1104d218e478888290b323c44594845908a216242ac84510f9214e4228862901f22844074809914220223dbc8fb0f6d200647d88548ff323ec3fc47b591f21ed2379c8e70de51ffe47286f28f9f237c37943d590a60f520f8c80103e11f363ff81f080b31f3c02c47c78f9a01623e2c7c700b11eee3e28058801b1eec00647b98f7200323dbc7b70019225e1f786650e4611e404c82b5040217022a6c90f1202225c2a652f58eae4bd21bcc75b06f10e063ad838086f71d6c1bd437f8eb60dfa3b6c7550ed9483e3aa920e8f1f1d5c3c745498eb215222a6c7590a9915163ac85448a8f1d642a3454b8eb2152a2dfc5a30b7d17062d185c0a6df012c9b7538b8ebe4e2a82cc5ad20b14f0e27793c2a77719cc9dd52fb8d024bea90bc763242d4cfe3b1933ea5e71d7c97953038ebe4c0a9a3c583268d4f761288230a5b316ac96c527f807249fa93cc04f24f14b0613b92c0a5df012c97752bb8d264aea936c25124d908ce0268232846b013411a4239809a08e220cc04f08311076027841c882f013c20b4415809e105220dc04f08351e8e3af87a28f431d7c3d047a58ebe1e923cfc75f0f3d1e9e3af87a6a3ef1d7c8fb4237809a08da10dc03b043515763b0855c8ab71d842ad438f8ec60e3a2b0c7610ac115663b085588abf1d842af522d8ac648b23bfc75d0efd07fe2d881fe87c716bc1f140bf809202fa2f8c5ad0be104b6025812c825f012c0974133809604ca098c04b0261030602480c08177012405d40bd809202f2058c0370161045e01c81168257012c09545cb8b56172a2e7c5ab0b9d17be2d685ee8bdb16b42f645eb8b5a17aa2f4c5ad0bd1086601d8218844300ec110421d8076087210fc03b043d0ff601e83fc87f700f41fd4401807a10021ffc03d07fd100e01e8402870f1d8c1c343898ec60e221c5c76307150e363b1838ca44f1d5491345cd8b5617322e8c5ab0ba11e0e3ae87828f031d743c0477d8eba1df23bdc75d0ef54f463aa93d0a77f00ec9df531f8ec24c7a968c04d25a11ed63da800ca7b702ec04780910cad2fa617382df17d14f6620c85af07be1c429ebc7110216025e327864d012e4af29eac35303a60d5a835d06b229a0f1c8875189804e007c23150d5a312176486a53d38d1a17729e8c7590eb634429e7c66704160a1a9e6c44309b612ca9e5d17f078e41fa7d6cfad0582436a9e4c5790aee35da9b6c02308ba4db29e3c2770722060c15953c588ba02e404b53c38d3a4f0622884d2a77f017c00d821ca77b012c026835aa7771a7427786d6a49f1d549275323a40622ba41cc5a50d221cfc41c48ffa64623fa41cc2250bb91da63aa87688f871f0c41c53b98e3a198c3b7c7550edd4ede38e909f8cc62312414c829102f236440b4fe9a13e3fa418f914ca76b20c448153b3889248229d8c7f702bd4ebe11290c0a75b09bc948476b8eaa1daa911c26f24454eae1488656a5070ecc9c5490b8a1a15f42a347698ed24a0c485487391b221ca9d4c57d0f0d493e9278838a74f24243e083c8a73f082c9cf53a586020c8a9d1d33927394e3e01b803b271d22d619188b511b220a29d0c26b25214e7e39285a30cce0b7c13485bf050e22cc4788814a70f0b7c9c3539d85fe0d7c19d539b8c961b5a9ccc821107d491692286f2a72f0edc4a6481b921a206a9cac20b1cc94e4e11e8e8aa6ef4ddc02c539180b24ddc051538f84ee4e0a9c6c06300ce0bc29c5c69b0f41416634c85eaa09300ec01e904920ba16e482c5389a482211a9c3c26905a9225644a890d1146165a9c2c30f06a54e0e1c882b4a703236445a537f8d1a176a3e4c8e90f9201629add35b00b14d7602c935d04194df645988f112054dee0a380768fdb23e43f6536982a24da2470c90111c21bca3e5c7cb00b11f9e47d87e6a6f3016404d93778fa61f1a9bac0ed023d4dce2b785710ae6)) (q (ReplayFast.packedGroup 6 0x11443cd87ad04be0cfc939952f80d654ea9a8c4510ce613bc34e935109a210cca9784ef08a21a749a884d108661e6c33984130c1a5534a98555381ea04720a6c14d06e954b603f80b4a9a71fc408e4fd7806200d40198fd6a6a307543cd92610ce6114434e9350a4c3114433984ef0d3a16b42d5926104c6188421984d1099a0754aaa52618b5a13bc33984510d3a1b5412f94d324c254ac0ea84cd25b654b2930c69d09de19cc2d6845109a2134ca93879b2a9a4982a69d4d30df216b4228955909a61e6c3d6870d2aa6013c37f870527b1554e228955324c155662d6845101ba02ec96d80870931534e12f845109a2133406e952b0f360ef4a1394d2aaaf3bf474485d91e3d55563cd82630c4210e424a87ad2aa7158c2c75351a6a2098c0ea8657011e02ecaa8c06b06e94d4e06e935324dd553e40487c6aa9b15a43d6554b8a1a14246cf553584be54d2aa4c345028e0dcaaa3c7190e36311aaa2c08f076202ec06c9544917f1cdc96e88bf11cd54be228879b0f5a0dbc19fc347067d49ce1b99273067f0cfca975545a5b61262aa1c26f05b1550612f84510ebe1e6c269952b25b6126414980870cae02eca9383b72a7f01cc1b952db885a4b6aa9ec87d122154ee1dd925f05e154e60f7820c9c5702d403f8e2aaa6f0a7410d5535852654aaa99c7710e5254c61ff8494aa5f1d7402793d925b61dc424a552d815e12629b1d3631b7d54ae06e82f0aa5300f401b8498aa4f16bc20c55258f1a48ac2cd552384ee547ca7b552184ee0e2aa8fc6fd07195476284851caa37051409855198226545e3f387eeaa2b1a8432b5513904e0c92a88c6430719543e4098848aa1b136c6a3550b861e0d52a79d4f3295d5426124927caa0f1c543b555058e3e501aa81c30f0766539ca745501861e0ecc1c454ff8cca5352a7ec7d70fd153ee03582f8a9f3111423c54f78cfe0e4c3be54f5820204b2a79c59910f6228aa78c6e70c621512a77c2ff067953b613b8391070d53ae67684db19c153a63a283b30f41539e325838ea9cb19fc3be54e3861e1c42946c6952519538610085bea9bf082c39285bea9bb1a543c6549f8e3e1daa463d49f118e1df2a6dc20b064553261d9830f0e8a53243d054d98cc619ac5f054d78a16151aa6ac3ef0b81534e1c882770d02497c386838ca9a30d8c3a754cfa5be195aa66c8c525461e2aa65c6350a89532632594c7871e06441c354c5810e00aaa61c7210e3e310aa56c3072959530611282d4a6734ce419d54bf88564d6a9a2c697268952f62f985eaa97721f43a754b98f921f82a5bc075296b01c429e54b3844a436aa58c735282d52be284852ca95b0bfc60954ab8caa0acaa54c50d0a163642a53c82b0de55296228858ca947095411b54a18be6172a463c63d0c86231aa4fc6f50dfa1e843258386a93b0b7c89a549b82a614f403781eca9330b7c1e4549782a20dcaa4ac4130055524e0358504a8370e44a0d5491821a069a154c2a90cad523e38f93f3250a4a6aa46c1732595522e22a9464a91305cca3d54878cfe0e5c3c1548582e651b2a41c87d107952062848518a8ff1ce43c5922b0b3151f613b8386a8f711542b2855ea8f31c7c3b588ff0b310c6e431887d11c6147418d874ea8ef10ac127935ba6b613aaa3ac89d122a1e2aa39c7bd118951c638e88c4a8df15a43c1546d872a48d2a2cc50b28b151ae38f873928be1662a34c3db07f5519e3a1869f0f3d519634080af0935486690c85450c5618c4a31c8c525461e1aa30c72711c5516638f921d243215144879458a8bf229445187bd2406517646286270f0d516e901854528b318c43c35457880a14aaa2ac3ef0cca1c8c2848519110a21fc9c0887b0b7a14aca29c5f328a310142f4544b913a151a2f7c5e90bde18f496c944b0461513e95188c4a89b221c483544b83e6172aa24c36f288f0d9c8ba544587ae1052a21d3f309b651069f38906a87f19943918509285b0fbc28c847510d22212a0ac7150e6650549048405113250b42f4543d8d3e1d0c2f885e904ae1892a1dc257046150e69668544a86f1c7c9f9484587e2211402c54358cee1ca43bd5433a4de13428fad1f528631d2ca17c88b11d550b643e85f30e9550ae33c83f90b9150a644e87fea7ff19dc9ff540b87de502aa13c08d017550963de88eca847051c095542182aa14f2a0fc2630c3d507638b85f70e99506e13b838ca6634874998541990fa2262a0bc715243a23b43a754158a1a4824a09c52b111e2262a08d3ef0a91503e180837aa81b17dc9b4c66526d1502e9bf929aa813243c966929aa80f19ac46248f9849e090447c54058aca125290ed2cd0f7a4872a01c3ef0a121c8c28c54018fda1eea9ffc7290b9102f604680bca7fb19043bd53fb888a235a91ed23d0b314fe62de93f78a324fd644388b6a7e719a446253f1a50a1daa47dc4db11f54f8e38a866927c64fbe94288c4a7db037c06053eb90e6226a9f4c5690cfa1e029f3c7bf0b2d4f9633e85690ef54f8e28693e1888a15129efc3ff09314f6e12c8220a7a7098430f5391889215129bfc51926eb218c44c536d8e321d2a9b4c3ef0b794d2e1308622a6931a8c3cf487190e2223c295534584d22282267c649099d4cae87485d9238d4c7686385d922c14b6e1eb8418a5a722742a2529f8bee1d2a94dc44524114a660179390a527) (q (ReplayFast.packedGroup 6 0x580e44a9390ac031cccaffc8c52bfb50943a555fb8e8a538aafcc025046157deaee86a8abeb10bc20d51f58d1216942fc91f4abe7051c09855f1a84a1d3a964c56108c24b229d4c739275157be22184aeabdb17fc3a5525d8b5a4972a71c76329c557ae488887d0e9557a63d4877cab57199c1b3820b2b55579ead3874a8bb71d2ca1785daabcb209447655e381d20bc2af0d2ab0c660de2aefc74d2bbb21f446a55db85d60a1aaecc3672749575e1878386a57f198495f55d58bfe1aaaae9c60d0d321b42ae8d53d2555573e1b3830111c223b43a654a7aabe0bfca5355cda702226aae5c5bd08ea21ac45b55c984ba0882ae3c4390805571617f87ceab871a1c1d0956eab830e84135956aab7f0f9423a55bda72256ee44e89070ed956e61b1839d27424e269c483c8ab6f0bac1e455b58d0e197c27186a8ab6709ac1bc55b18e8e1c42ad7c26306e5566eacd8912915b22b44695545aa8a2442ad6c5ff2b5716fcad3874cab5317fc2de55a7915a23b2ad2d38129c1568e0a9959f81ce07b2acdc8830d5556669018786ab1f48ac3c3553f82ce506a8f8c5d923e153ee38f88c4a96b04b41db812ea65713ec28280df09ad4c3e0978103820a040c388513b836e02ea24fd13b0f75125e31e86490931124e24f8641092d120e24984830cad47ce18a827b071942a613190a8a2771fb408e51238c86195424d50a98036004c0aa930e8d6710f428286bf0d66195a3fac66f0c41135642987f4899f133c26a50818d3e1e9a402c3a7073e0e8c63d407980f22014173913a900b20147b5c07500de203635282f8900b01e4a3386a5101a47ac402853b23e601c4035959a901b01e435282e7227603a417c80710a7647aa402d4b50c4501e61738078814714cc8ec409f80ea54fa03cc6a5013e1384840809f0942519c352841b00f2140c07480df224612b47c94079813e138425095990d4a41dc89591bf03ce12b47dd80dd017e0be4179880d00f208ec130825904a6097c1408f6b0136478c85490e322da20143ea409f8d4a027c23284e32102028c89591d90fbe14d2051d05501454206037807505f244ac21d9132a0ab03a428240a3a25614149219132813f5664352809f014616544064fa7a65647b2406c80d1f4e01bc03a843b05f244aa7d3c53500e201ac17c913922563d862468504901b44cc8ec8f231019028e82a80e101452036070875f05e60be4ac4829300ea1a8c1ac8504813f5664352809f0186079c82a80a385f201d4038853b20f5027eacc86a52b3a028c4068f45013e3df23efc07129f5027e03d80b50fbe1f4c04f828105e5203605186a50b2a1d7c7b095751c363eec7e18fc7101a3e9a7b0c75f1c0e3dac7b88f731ec22036074843b0a0a140c23e848b0d46195c29d82910c39028eacc875f0d4a0bcc0518f451c0e16547b08f6b05460a44ac484b90d46195a051c0dd0d4a0be412f825304b2098411d82f30502566405187d52b3e4204825904f20be2016402880d03de563aacfc0dd0d4a0be4038807503ca1654acf95892b4314d48ec559f805e0374a3386a526921d1492882f305f20a0403a80710476098412c80a30a7642b43ea90e923da07bc4028045041e18043e4559d8a6644caacdc2f92275522e2b2948aa7831a8c9e055998a6646440ce91e8ab2f054c29d559581de55caac9d241108f211c1e551f3a3c21a9c8f9559180ea01b4281558f841e08342fa835f044d563632e92b8ab1710943e4558981d2140cac3c07505f1498632e848f8e42231223fc6410caa0aba1acc47f091e195a1a8c3590e060d423f5c0d924c1041e08387108b8707dc10e40578b86087202ac05500a6015c10688090fd61f64ac2c113000e026a1a0c34b06821c42ac1c48507f556060778114aaff1fbc3f38114aafb03b408a87e50fda23a2abac07b2ae955ee3e987deaaf301ac27e55178226545c08f5575816a55d43ef557781ea058408f87f10ff555d63e9809caae701f404d81610fee1f423c4d20324821e22ab8c70d0dfe0d5aab7c75b2ada228441f89130f1155b637286ef2ad74aacab4d22506f1559e22d85850ac1559613b941b07220c5415982b52ac7096410e52b9a5722312a8ad2df2a29558612d821aaabf0bfc1af8322aabb03949295529827254b407a949d8fc21fc408f53df83de084411385b30ba61882988c03d2621498604380b0867f49cc19f43478ae6527219fc69d09de114419f84d30ce6498432b84cd068e1b5421993df2a52023c96d8419093200a4057827eaa9b146444088ecaa8b21f43a6552988a255141b753df8d3a13bc228833f09a619cc26683470daa10cc1319529082618349ef80d924ae0ffcaa68494aab7224c47a554d82a25532aacc50d0a123672aaac7330ade14aaaa6c1a52a83463c8c5859520c954ee31392aaa48b491447755358ade44baa98c74f2a5f1f3c475550f860e4a0a9a9d50f07914d463748378868f1a742778451067e134c26692610ce61b2c12f80dd2a5649cc32b953504ea12641a3953b24ea1e542f59540868f1a742778451099a0d1c96d52738eba1d7c3d6433fa4c219cc277869d26a21b5419f81d526a50cfe277869d08a21344277869d0ce64d4436a825f0f364984228833f068e54bc1b94347868e0d0c82c433f84be1e6c22887ad0eba195c19f806f085a0bc41498498867f) (ReplayFast.packedGroup 6 0x509ababc64b0caa135abaac63d0c960ababa9c0df017d491e1309246aea302540498656ae9f039c282574d89825d2e06f84fcae931a7422886730cad5d1e18096df2cf20c929b3c14526cd5d161b393b7284a5072ba1d41b24be5d060b7816b25795cfe06e926eae7b110c23a573b8e9e1b9c28c573985d6501cb9bd2b70d595cd617386aaae6710bc20b5707aa5a03d4b8347ed8fba1fb405a800702395cc634582d8ac8f19dcb23572fa9da19fc37e8782ae5b245c3c651f58e7a47d2b95c71528c55ca67df91d5094e470ab93c6990bd15c9634c86d4ae47082c8445721881217dc917571f8b0e1e8ab8ec1610fee1f92abfc0ed2afd5c6e0da81c10ab904ae0a3834502555c663e996a6ae2f19bc2e5571580e201b40f65713882a560420c41078212041ab88c07b018a0272b87c0750a795c3633c85ca852f0a5c32b400b8016083aa94c07f018e04e4a9485712aed5c2e21d8076ae13053c29c42b78d4a13ea156c2ad0c860adab83d23302395c162999106ab6300941188233062656c22e2c5c50c415c0e0aa96f0ae0310e41ff563b843258ec10e4539887e14e2b7fc3d7085a0feab7ec0d108de0272b53c07d013955fe09b957f2d4d5bee03d80c50169040e081812cadf305541b956f78e8a1e8ab7ac95512a601dab79c6a30f495bc61318374ab17011cac556ef801e005c03b56e5838e5b92b76c1032da55bae47088bd0bbd211602383d31089496621e9258add3098c31055818d4217aa900c13d2b01022e044808b0cad094612892008f9700c43e556e78392509ab72c14929e9130e25c84c30cad5b8e21d8504adc31a8c3d356df873e23bab6ec3b704611e261d0826b0f115b6e39d83a506be481495556d987b61002b6bc56b03224922265c4c70996195ab6ac0ef063e044a146c029082608ca142c2850c5a0a32b69c14902595b46014802507fe01cc08b56cf80de01b41ff802904395b36082812ca6df04049b756cb883610740378023017d084611e81ef04215b26131825b0b9555f609b957cad8f01ac0378538ad8b50a42a556c38a0613f4b60c6730939491e0749246ab0710d4ac156bf83aa49bab5ec72904395aee1e28e92a4cb499411956b99d260f1c759408d811a4af2b55c64f2d555ade025804d2ae1580e2859602ad6b5ad458a839d16015ad61d083a515d95ace56b83a115d55ac6b478eb2ad5b480c3c5569b8d4e3942903d6ad240e5a6ab57c06100ba14f2b56c67f0df20e5c3c1864f03365aae15a969305655aa609b96a781da0472b52c6ff0e1a0d6c9de8129012d5a8e37f870d037a06dc1ad569b8a66394a903c67f072e193cb4d92072d260ad2b50c7d503ca1f22b46c43b20a94d7e21d853ca40f16b42d5867f0df20e5c3be969b2d3e1e0c2b485af0802193cb4c818f014a068414e920726be3accb478ee31daa5a2c2dc8e64ad1716ac2d68c5b0bf231729afc70b0e1a097c1ba805d028e042c95e52078df20e5cb4d829d0cfe1e0c0d085ad0b561df4b4f85690c9e16c414086cf240e16ac2d7840126bd5a1eb458ef7084e3c3a9c9d68d272639ca9afd6871dc6399470f8ed51cfa3b64b46968b027a16e402281ef01aa4d7ab4fc6cb0c355a6e33f83970c9e5a6c157569d827a3892b4dc5ab0b62087403a80710a7a3b72b4cc03b006e0ad2b4bc0cd2d2b01f404d56938b5616c4ab15691829e14f2b47ce1f063e3992b46c2490486397ab45c42b08523bba9aec1ef26b956163e487c50faa1f9cac2568989221002b43c031006a3882b42c0dd05f15a0e04380be9d5357743554e8bad063aa411f8e8aad0709341218e76ad03394c78385951e3955460369550acff01cc03a8374acfb31742fb8c60acf716ac2d682630c4201cc1ba56578b5616c4b2b5679a482208ab3bcebd1d7211bc6fa56758b72393271ac047008638d2b39c0b709a559c63cd87b0acdf0d9c610566d8b5616c412e821ca7f319941f793f8acd715bcb34c50d0a8d599e2d585af07fd549e2d69526a7471cfc1d18839044a4e8ab32c485086a0ff2b31c2ed04c61b4a713ce731c4e0c7c7665661886a0ffab2fc43501c61224282565d9d9a0f1c754565b9cc616e475c4ec79caa3b1c1e38ea49ec3038c7b0565981c613f2b2bc25b0439595639285b90645594e72d8ed1078e3ab2b28c0b92499593e1298232ac9b1ea4981564b81d2140ab24c3972c8f1ca43c1564582e205b401556438d4616248fb56418d0e1cbc955563f8aee3402985c433261558f693b92012c7719ec2e4530b84ae4c2ab1cc3d707fd58de22d84d2ac6b1a7417c4fa39f260f1c7d1563384aa08d293fc14324fd55562869554ac630c5413d8386ac5f17c4a1d85e8ac5b174412e85c8ac571a0415a55a98e2e56a2b14c0e101d212621fac67309ee0fd424c52cb82e61594965558f8e5e563c2cc562781b6509ab12c6c70d76195ab11c04b00920782b0fc17d2592587ab10d61d0719587e0be961d071d4b2638792c8ac3b195413d827d23f5586e1d288ab06c652ec4885619876647daae5c3ef2b95585e131815106e9585639d92aaab335664475561388aa1562b08c25b0441583e0a4853cabc7094caf1560d8fc61ff290cc8eb0e9d1b6e39c850d24311b6636d863d0db1582e1b09174ac130514096454f8e1e153c2ab91fd071d581e462928527215816351858925d5)))) (q (q (ReplayFast.packedGroup 6 0x61c61f284d9092922d6330820b0bfe56b42df86e9116961be32d85ff0d5153861f288d5093a2164a70985890d7196c2858719088a0fbcc0b95a902b222dc435888708f2148404c810d035d61b62f98752b0d74e24ad9585fb0be6092a5ec2f321e5232e34588211106232ca5e92beb0d31cf44715867b0b620f2b15c65b0bfe3aa4b1558659042220c16a86ab297b088ca5e586384de0b9c9c48378a52f142c345826f0eb6197cc1292970dca1bbcc2f58618d3e1d0c2f5585f8eb6226444f88e3267618dc1c0585d8e6a0d9c425985b8e3252ea94bc445252d61663208655056956e617595b8b0af00ec01b82acaf831c641f797c12b4e56a2c11c5a30eb60c1cc115855815a029c05d5853844617aac28c4690d59613e399852cb09b114424d55d58cb65752c25c68b0bfe4afac24c39f1625611e013817eb08b041c0bf584387de22b2c20c6410da9496e339925aabcb5794aaf583fadfe1732b78c1472de160f6038806b05e160ee07080b0a52f4a5cc1258398cda2282c1bc3d908c560d61738b62ad8b0bfc39a850b088a5b1297fc68925fd5f8611297e0b06701b40358372afb30d8cbec561dac3a4b241c658318ab615743878655071960be1b390f2b05b0bac568580184d219843459800b0570e3c32586550f4e60a63808560905f169439f8225105d60962859824b04f4e044348896ab5b196cad65825888a152ac11c7352a5e5f02456c65b0bfe56a445686aab04318f43248494b03f0f64200581d84be0dcac0dc43707fd529e7588201294d605e391865b0bfe142c1f78445302e16f2c0cc7c111ed605eae6854ab02b1a2c35555bfab7e1722c09d7d32fd60feac08c3d907f5603e2e585cf085a0f5c33c83fab01b1ccc3a7580b8be608042e5580985be0b9c5f55807829e045ac02c2550465600e3248560b00317e4be857ff8bea3792bfec4d90925222e44588d0a867192c327865528655fe6bfc83c10786414a8b0cec91d8a1f3a808d171202214a48b057fb8bf2376abfcd0f9078a416abfbc36706c6300abfac50b0a955fce025804903bd5fc6b7f85c908665fb2308c61104b2172a1f0c3e10a2d178e12885e30b955fbe31185caafdb58b431185c8afd75f4c03a84390432172abf4c16707155f9e0b38388afcb575c32591f6afc70e8c57f57e18e621a142fc85dd285e1d32befc66105155f7695f95dd2bb15f6e3ac850b11c15f661b38c00a437172c90d85d0afaf57743a557d58e3247d2b75c1672c291ffeb0e92c9071d14c63a085a508125bac3ff8337112614c2be9c5d12c5a0862b0ac30f07620e3aa1cc3a52c294ea69d4850d0afa50e448757d1a57e569696b88d0ab3717fc38b865b2b36590416e89132b4a0ababe7c6750dad20ce19d82d5104220cabe6c14702595f2e173959aaf9302dc267562182fa5882be3c0fb02595f1638e97c52bba5f02be2c5ff2e695f0e331871d0b7d5f062ff95d8af7f11542ae57358d165cd2bdec22f03fd5eee22a80af2f731a0424e55d98e6a5762bdbc02b009e5e2abdac02907be5e2abd9c70f0ab15ec633a97af84ee0abaaa2c5ff2a8a5902bd6c67111661bd43be57ab84c61892acdc6870cb659042ff959aaf53082cad99679acf24d0abd3c2df04d24f3abd2d4e90c965e0abd1c35f074644fabd0c5f710715e7e13595daaeeb23f43199774af3b10cc20a562b8e4a17fcbca55638d0258acab182b2a8231114a0855dfabbe1aaa992c67f04ee4c92bcdc26905c2489c9e7979990322422a27d44f25555e5e247932f11dd56ce18095b2af2b0d8439a874ca7bf08f49ef5761861e5d82b75c5a52dd554562d69514a4231d5c90857818cba5e02422c4211089586e397961aab7b15c4ade55ab8e4a56aaa99c67d2a6551fe2bb947ea7b3013c9ec57398cba5ce2b9ac65d2e6956c696895b0ae571cbcb95563f8ae658faab6c62f2ad95e4e2b79330a8171c8ca05578d860e5e32bc5c69f2f1558563439614aefb19c4bbe536780964d9ab97c3972e5d5b5609f96d4acc719d4b315575818a55d2a0ec73128390f562d383d483e316a40f847cd8b521f32949c67925255d9e07097668b8b09742e2405784ba015abc8c15326bd54e611e953887eb114c1fa55a98cb656a2b24c6772c915aae31f96aaaba719bcae955238726548aa9bc2592a6d23e639b88f8a9b31974a6c48e9826e23a2473c73711cd22ce34d88b291631d6c45848f18e8a23c2b1cc42d2c715a0e06c9682ac870edcb21578f886e599a840c743210151162169444a7bb07cc9ee5279885a49e2936c03b24d95e3613583ab06f15e2e3a1962eaf1318343d852118b4a484496e578785ce5dfabc2c2e7274e4982bc1c3b32bad4cf6963933d02d60e32bc0d44f2c2957661b1874ca6871c6caec52938ad259220b6c0af0b561154949849d0cae05b40b883f726855dfe1cf93892dbd5df61cb87a90f015dee1cb8780aef34cec484876aaeef07ac0f48076aeeb49041bc542b8c2e50aabb9c4550aca1572bb8d6ff0bd15dbe2b49434aedb189c316956aaed71d1c2f8534f84be4d3abb4c3fd004602c2bb3c259053a0beabb2c25904315d8e21e86cd04c21892417c8e1105e0ceab86c3fb2e1a0ffabb0d41b05e1171621c85c4aebf01d403782f0841f07bc107563580ea01bcb1a575d81be13040e580bcaeb719d436a575981ba) (ReplayFast.packedGroup 6 0x47ccbe94bad82b2059c2a58ac30c625f721c5c719071632246a78d570e6a0d8c2d1874f11da5f6c17f8c2487171c641c58bad190635342ff94a78d165f721c5d9130e320e2c5c08c850cc217fc3a988f32702537c5f8438b8a161d641ca87190e6a1d3c47688eb259a529c1da816707120e2c17e87030c961f3c3d386350ada1512a53cac3163e22d456c4dbb8f660e546dd87290cee529cad68cbb16a20ed41b797a318a956b63d983951b761ca433b94a7295b6434921c4e30f6619dc394924330665b241b9807302aa52b2a53d5ad316e142c38c93612d8a226447698251102056428c91f3294d56b6222850b0e32197c27195ad29aa0d9c1b18ad516d20ed4175868b2c621ab4be988d507ca63faa6ac71926c21d4c43395be9b770e5438c8dbb2dc632ec5ec8dcb0e6a0d8c336874f11e64e04a6a820b18a95b8e27197c106c65b8abe0c65f171232dc175987f0bfe216446a86b0adc7138c32f87190e6a5f043a78bd711e60bac441968d8d161ab26ddc7192d1a36ec47698b72d8b1c64c40874f0e6a32c26ddc50b259a22049fd851907de36eab46c50b0e3221acad6968d06ce0d8c5fd568d8e3262043a78735195956b6271865f088a142c47988ed11ea21a496688810f7e11dcc12851d0b3e02640ac810d2a63078c0d354a787ca5f4a435c7192b5916fe3d9867f10d6529ca988ce119b6142cc8388a70b7e3374394936106ce30122dfc5ff0cb616faa98d4a70f6621ac1cb953106ce304c2718ad72c8613ec299918aaa6354c427184db320954c6a989242ab5b0fbc9fb987eaa635544b3f9421295b14148c554a78f6621ac1cb867f0e3252b46708cdb18d61d64285873506c61d3c47688810a3a14641f2831d19ba1ca42e8836f294e301218ec7190b4656b4bed831d180952b63d9886b072e1c641b7962b1d6a3ac492184e31a1e31dca56850b0e6a54c28adc71922b60564b46836318ee31c4c4b8c730a1622dc1f788870a315a3638c98170cbe138cb6281e32dc623ccb4698a6adc71d4c3a785ff0e6a31cab46c4450a1623cc4768869110211dcc49851c90d71ecc1cb867f04ee21acbc1877132165b8cc89968d26c20dbc42588992486645490b839b0f3664441e5591582b2061c82b859529ae2c72c89c36706c62fc2b46c2772f065a34c8992172aca0dbc3cd819b3222415ac89c2772f06061c0c782b50566096410e836f2c62415c3cd99118b2a4522b71d90b0f660e5c13b97830e325b8c57e873506c61d3c47692cd16a24fec5a456e3b2161ecc1cb82772f06138c1b7990f248745148a196e30876490ac86c36706c62fe2b46c2772f06643413b9783031e0acc1b791452d1a450ac87c36706c62b52c86d56506de02ac8a296e32285642e1da933eb21315c49d959079606590c66a84e10ae2165a2dfc7191152229c9c0886310fa16fc28e8753063e3012c82cced2c862c42c3cd36111324fec68255bf8be656fac0bc7191a2e31dc1f787350e9e343c476850b30f14d8638c886310fa1d4c3a785f30dce4d82b62c71909c6167c45488a7270221f4c4b94d18e6a5342a05c50b281558ae1b3836317dd456e8ad8c732c5631daa10d67f28413b265888b031d922c2ab15d81718e14b9629990f8a2b70d8c39a915b0a16343cbe08d0aa2b71c643a788ed259a2204c12851907de342a764c65f304a138c173868b25c921ae3d9839704ee5e0c903867f0ebe59243c1972f0dfa1e641da838d0cae607c7648aef15fa0dbc435836722b60fbc57c486b97f621ac5fc4ec98cae607c0ac836f0e320d8cb15915b1d8a3b241f78b4f2d8a2b8ab15cb2115b22c7c173868b2c55458617f9160b09f1424c27590383e60ac2c80c455093563fe4318518b0e719aca0382df04d261cc48258fd84464162c7dd88731f3634c28c58f78bee357ac7ac3ef0a31543e1ce950eb1e70e8ca4c58f18dfe0c3c1d8961502f24ef40ba92bcb1df0b7c56958ed82ce0efac75c14726314a5613b8391252a2d52c74d6ff0b9118a63aa839d060e1d0431458e78c9a1c42c63c3070e3e631ac72c6a10bd1638e31b86ef06f1638622d855cb18f1424c6358df8f6a1f42c6ec5b907e5636e01b80390351636621587c8b1af1bec2af55db84d2576ac6ac17d2c29634e2f983e50b916346100955eb19f0ef41aa58cd86be0f22c65c4431141632634b88a0b12b54b40a09894b18f1d0494158c586be0c92c61c04d009e17c2c60c655056162fe2f998beaa1f1cd4a8758bf87ca1732c5ec075046562ee3f787f902bd62e61b19880b16f0d9c1b18bfeb16b0d9cc4058b385be2b3ac58c2df16f162be16f8bd8b15b1cd4c2d58ab888a11dac54c6850bf21cc42ee58a79a164e04c3f57fd87ca5ff2adbd40725e256dac52c67b0b99628e1d994ecaa33546408e58a181de044a290c031006a1482c4fc5f90e621d32c4ec6790b99626e18783b329ce5862c4cc3b32fc9625e635987f18e5625621594b8b0d31694c3453f5a7ea1702c49c10d0132069ac48c39f04de0df2c47c6992eb561761b3839d30ba0f22c46c5a50d1e2282c45c02907ee5f4ac44c3130055621e38c987ab10b09ac143882926855f5ebeb92beb1071d343988dc2b1031c64c06587f87de56a2c3ec3ff092541a61e39068b0f71ccc3a5587991021462c3bc71926c34d842e4587580e21892c39c8170515)) (q (ReplayFast.packedGroup 6 0x2b52698c50b0eb21c641b194d11d8a45bc47688eb259a0f3cc848d310bfe45e68bc94d58a7210fcc3a4d31981e2b8cb028c308b7f23ac1e7c7352b890c763d9831d0b7e0f3c6a78b2129aa355c394867707023224b218d3132122264a9493608703142c38c839d060e0d8ca5693610c6e18d441e889907023aa646b815b02ba3aa2a6acb210a161c642d194ad1912590c6989909113221f4a6a952986ce3092a6ad8811a8d52b63ad83070e6a54bca6843cf863a0f3c44bc8db183d0f3e3d988970e5219dc1e78745295a23b4a6a9528a95b142c38c92cd1102209428c83e50ba20804c849343295954a638c8753310e0d9c60e54d58be617e42e496ff119a236c61154bd85ce198414348cd8d3e17a21e7c7b3112e19dc39488cd2b720d8cbc383cf297a2db21e7c50b0e320e741b182e70d160f3aa5ec5f30bf217242e596ff042a5e2c6438c2306c65e1aa53c6612f3d225ea538896916b0d9c45a54a78e32529c46d8c20a94f1d6c2d185ff0cb6529c1b3826f0d1636ec4698371089252b660c964315b1529e32d85ff26cb1d4c47988831b7545863b891018a6646326ddc2e730292ece1db8352879f1d4c47988ed11ee220c96687c10d561abc1e7862b0b2a151244bc50b0e32225cc1188cd91b62fc244bc50b0e3232141ce83070e6a0d8ca68826f05ce23cc47688eb11ee2084966883b2fb620b43e09731116218d419e83cf0a8a235ca9445bf976616fa21bc437080516fe18e85bf0f66225c46687290cee32e462a48cd84de1d6c6e585a30cca0fbc4668d7f2c862d42466c4db08861a5c466973c9b0b0e7c1b395932dbd225e38c8cbb29a223b441d96df18a916fe5bf87b30b7e225c1798d8522c21ca433b8cb915cd36161cf83b72c862edc16f8dba912f2dfc38c867f072e225c3948cb9151f2b9cb218c34912f1d145bf9161076e590c44b8d848b7f1ecc54791010e5219dc17985bf171e0b7cb82877906de62dc87d45bf8e320e74183873506c616fc9b0815b02ba22649fd8ea8912f111428583ef281614642b688850f4e4e04434864b112d4586a5e856f1691440633f8a8f0e5262dc9b0883d113260949fd815b02ba3aa4b6f8bfe9d53142c38c839d060e1cd4a6888ed11d62204bed882d0a4214742d385a906760cf40228ea8951f2a3c661940b0ade32c2547c50b0e320e74183873506c653442df88ed11d6056c0ae92cd11025f6c41693fb0a4214742d185a70b520cf45478ea98f6e04dc9b24dbba22a1de48804d7b8ada420265cc3672dbe4d8441e4bb39af60c7475484e30f661c641798bb305d632e46dd964309f644143bc91269b770c7443587b3169e1ca433b916099731c6495f826b2b720bac271865f19721a7c3a1839f222236ec46588d3107e2214409837905161bc423585189767138c32f91111b762354221887d176653445c4964315954afe34285f90e625f5a921c7290cee1742911c3b722293b262c490809af70c743d9867f1d523b244358d7b0e524586271865f222223549b08dbb06ce110c617964315c135ee271865f169e590c6bd84431b754446173968c90d71c64c3f85ff10d64e0437388f30e953b2618e8ea90f660e5ca5684e30cbe1c64173868b0d5a610c46a8cb710fa5342754c4e30cbe11146ddc75b073e09bc173868b0d5a234c58fc83b31c60dc246dc3672f0d16fe285985e87173aa4aec431d8f661c642df838b11b6338466d8b950a160c7463599071152229c44188630a320f9458f8cdd8d164afa58fc5f30bfe4ffc66e431d8a161c6439a83630e9e23b4440851d0a320f9418e8cdd0e5219dc2e485f3294d0c761b187350639236e2df838b0f66236c6878b11163e590c6768b7f89b615c48ad4b1f9a1e31dc1b198170e5219dcc3c48db8b7e0e2c3d9865f09c62c7c5ce82eb16fe31c4b4688d511b621643df987f0b3e342c394867726c22c2c1e182f3076e590c27d911096ff138c32f87190e6a0d8c3a788f311ea23dc44187bf0f821ab42cb83c90d0a15b41cd90811a192c7e27185bf07161ecc38c87590a1611148ad856d0ae22c7c5bf83b72c8642045cb8ceb0b4a60025bfc2f309c6197c5608ec905d609a434581590d5a235446988db10c621941b887bf0a3a11dc751859f021a02643bc9530963f16fc1c5850b10d62c7c5bf82eb0f660bcc6dd877906de58ac87d4dbb888a1d64271865f1b75456e44a929a9b770bac17982690d161ab44698e9106e12dfe3d986770e52111428584e30cbe1c645bf873506c6490ca6a877911d60dbc8b08b6a963f138c3d98b9f22b631cc175877906c60dbc87d916f22d218749af438b8f660e541c587452f0654041d986430c9e09ec13e815902ce5f942b68dbb24462c7c5905223861e4ef40b5816724452c7e58e94d71136220c58f984b158536ee18793bd02d6059c0ac8dbb24471ca4a718bad0056488c1ed82510ba136ee2b68dbb16a252f6a058b589b77197c2718597115222949c08883259a61fcc128bd705be5a325d6c03d007617421c5c7b3072a1c646dd838b0e5219dc5d68c891a9e1cd41b1850b0e9e23b4440851916420f941da85d12c5a58c410c4bad872a2eb46418b1d076a0dbcbd18c1e975b0e5433b8729175a2e0417594bd06ce2fc2a5ec39506de52f25d6c50b0e321cd41b1874f26c223b444c88810a320f942e485f3175a) (q (ReplayFast.packedGroup 6 0x6392c7dc50931f5645e33e9916b2cb1a643a3994ab1a7142438c886310fa634c28f59638f5223c2ab5c3ad0d2a09bcab558d3b1a6621acb0c8e3113215129bac51d26ea1512cafc60d0da5657634b844325ad632622498c8b2b71a8c2c659598c960acab09c5652c255cae34a972ab2af19d415859559206218c28e553baa762312af0c11903ad118690192412bc105c60b884610ac1654e33a82b2b2a3192c97c594fb296240a456c3e51159653634f90810ada652e3998509111e21f42959453310d5eee2b297bab2934a14a6b59478e8a60c2bf7c2192fd65fbaca2c17328355df62b3977cb2230e7cc88588986226222ca1c77922855b66c0f96d90ac16506ae38403086a1b52c9fcec31d7e1f3ac9ec7290b9520463c48810b26f116cc9b593b8ce21ea43bd5939878e44cac9bc5850ab964d61b3872f23f164ae336992ab2675fe48a959238ab206442b058318f46648c3d354c184d20b7ca60523582e6159c91a98310f361dfc37d86fd326305cc2b3838d0caa157ac97c72f324164b6c2d8910b2571a4c221956eb2534bc4c7959278b065b82c92d2412b65648e34d87b2af8f050cbe35921874e6412908c68d24215026a04878ab23f0e3c38187a68b931a642e457718cfe4b0436585ca91931694348822511914b16962929a8b931834bb885c8b23b227494d553f8cfa15a43c186fd2a7d63b6c76941ab23714cc8ba59198afe4ecac8bc5630f05645647192cd2995644e34e84ef0da918de3ab8636b0ef1424c3b5911b02a23b2c83c39525f94aa633092a8b0ef61dcc0ac75b10766052a3ac57d28b1237e2be947511bd641634a92aab16f1d1c82c58a78d0e1974a27556d8cce17029a9d7a705be4d4a280c50127211bce1d0872f06ce0c04c2d883d2ad918de31b86f311c64cecab6c9112bc118de31b956caef35de447758978cd6513a21cc4392ccd624e0e081cd034d499615a81f324c961fe12982f0b0f30e540b9922cb0ef23b4c4058758b0e5a32ac3c06f2b0d617e2c19348ae3f1d141db971eb08719f4c21585d805209fac25c4f707fd610e2b483950f0147f60b991fcb0570edcc11c7450f4160663a283b72715605e2c383b502fa60aac0ad8e311c1600630686d4afcb1d14187961907664ef42a757dd8f364612bebc5872f8305a4bb957a38ce613bcc26579f86c663caaa6c7192a9a5342bb3c4ef2dc7114424c56c589de1144a32568d876e47dab15c435080554660868159035552b63b5942529a14e861b1839d27425342a00c1d70f36076291ec571247a64229d0c8f70f820f2a911c0ed026e54628bcd401023d3b162c496e09163232c4584cb9872651f2465d48329a10e06c0c83d0863b1ecc18e867d0ad2232c8bc87292526591c1ca83811d8a0d9c65c8d0f2e0a2f6265cc36726c22264c848cb932093b1638c8c550a162b9c54783b70ae2642444c92f710c64d8445185190b2e16641f284d907860f1c2e884932ece44521c0c71906de62dc1c08ec51a1e32ec5ec94d129064e82762c7190eb2142c76285bf171e5c1463b438198aa2ffc1c08c12a2f315a491194ad2c565a341b391792d8a0d9cb71970585be5dfab71cacf073e0edc8aa942123415b162f987451a2e2e8c2fb820b1a3a1a7c2f582f324ee0b7c848568d98aa31745bc87590b46199c547844932124d1444d562b872a54040b395bfaa622b9aa56d2230ad20e5cadf94ad2a630d9c8c69421228d52b66098ae7076e14cc1cf91a0a44715a4c5b8d3186de54a2465c7b30cfa15a469887292526591c1ca88cb244652b417582f30a6644b2a56c8db16ea58b45b796431579488e465922306ce52b417582f32c5552b65ce962d172e590c5605223981a58b4603964315ad4426076951891970dbc46583672a5116fe2df94d0919744244658bf92b722dd2465c7190a1658b41c08bf316d22b543518661257e16245fe90810e860e6c4658885295a17ccc3b510986de54c2698c7b31a624424911968d11b63142b46d62d11b62b8cb218c30ac5b1384b01c5712c05488e3d98d31221217fc3d9856922f20d9cb16839724455356a0c9908a4470bcc1cf82e724465352b16c67d0ad245843c155c5a57e2af2a6ac65b0bfe36ec46a887d310e2b7a884d4d52b8a0d9c2b491790bf215a48bc85f322120e5c17982e72c5744b4a1090faa21315a4b1582f32c5a0bac884562d973e54040b38accac571d1433e8569015e56fc68a869f119a17acb1c927730b21272ae2cc0f072a54040b38ae2a9ab1c64a6a54e182a607b2a6ac5ff0ad253841cb82f305ce5352a70c56929c20bccae254d5a25a535489b55c585ce4422a70c67d0ad202bca7055bf87665cbaa70c65b0bfe0b9c3458dbb29c222b28bcd1792cfe5084bd591e6ab5b0e549b2c2772f0534c63d9856906de34c49b295ad196e2fe42ff836722f156b62b487192b72534447688252b5a31445eb985d2abe0e5c05782dd04020ab2ad6c3630bfe45e29b2c8db0e320dbc285936517f617fc32d94ad9b76235443e988717ed45e68bc916ea6cb0d8c76294ac9a631c6469895ad196e2fe42ff865b06ce4d92ad6c36329a223dc3e082e72b270e8c1e44d318f6619f41b785691a621e0c1ca9531ac5654a6299916e9a631ecc2b486f50ee60dbc698952906ce451aa94cbef17f617fc32d8dbb11a64b34c848bf32c0a) (ReplayFast.packedGroup 6 0x2e84bdd8cdeb43368346908d030e7215dcd0bd203342b1a543c35a138e0268460b49566b41f138432e859711fe2312d06cd1f341a683c63a9947876e651ad07c71529a223b43de88c50e2a340ca6888ed259a18ac3348cdf2fae235c6865a0d8e2a340c2c4858719d634349f8d3f133fd682ebeb8d0cb4130edcb7b5a078e5e1e1ad01c57328b1675e17f872711c14b162b992c4b37b0b9c1e659b98ae61e3490e890eb15b1c64431887d0a3257b43a583e5337a3452c2dd2033241602e1af97848def1a8437a86f70bd64974bedc2532f1307e4118535d847a4d72bb8c71b104e21f4aaf980b2f29450621b8c4690731eb43694437919610dc41c9141072a305aa94c50b0a31450641c8437119645042f98719072a0e5c5d395292abe20ac47b99aaaa53080410592a71a35450638c83631196576447b87c1072a0e5cc798ba690730d8c41c98ad1d6b240ca4f4eb1920621f4cd54839886e232c693839117da0d8c39a985b109663ca21bc32906de0d8c21b87ad323510de4659529086e305c4da89b91216316428599ab2a9a23cc1f283ef1182317c92493ff0be65e2441c8c62886f232c194836f2a525f6c3d88363335623b421b96470ace1ca433899ab11ee1f04476882505fe1c641b187351d6a3ac4aaf99b90402344cbb898f317b910de23299d707de450421b9144b3af4b342328d1b15322a7448599d71b7d5f6e1b1914ca9ef53dc37e98ecaa530ca41b79a0305fe1c641b188cb0e6a66ac476952919ca2874510890b1aa65f6cd02c5331d7d54a61b185692a51680e4658c17185226d44dc890b0cfa610c2b48c590f62142ccd5954d11da0f949669909187250a622884ef092947f63ac93fb0a1a50a2485c90b0ace47f2006c00d0ffa057acbed227041665f448158edb1da53b2d00c4ef0d3a4c22cffc50d0af64e42cfed7c326fa4edacfdc5f3254d4dde9bb9696b3f3220c41f59f78f5a4562465c8cb331e551a465c8cb275967d622288a0b3e7143431459f1a54e09442f559ef8e2a4a46a6888ed10761ef4948862d1189673ea1293b6b2cf16accb35931872a64c2cb5c3b532d554fe1cb953eb1bb10a4c6e588b8cf2622a92dc76124b55f2e1d397ca8db715cc36d58018cde60022c0c7390b0153fe39194feaecf19ccbb358f18c9e63c29b4c72326d15ef618897bca9bf199ca6f57ad8f525eb2992c3932649242e2b3839502e60e3437e99cf12150c6e38d831ab3db17cc2fb85e91bc967ae0368624b3d319cc36959e7827a1f2acbac30732ea4eb2cf2c6f52c99515e2f99456aef719fcbbd48cd8e862332cf1c4ef0999678626c849ab3bf0dbc8ba580fa7ba603aceec1f90471515e3a19467119a15b4a2b59db8bf217dc62e59d9a59a235ac7cc71911c263e2cebcd5b27f6373aceac047008614bac7dc86310fa63eace2d9c5276d2eb633b8bacb2a3615c3b0856532a1674e30685ccae7b2414434973cb3a31f0c1bc55a78bee5034ad3936cb38b17dcce2573d89b65cf2ce7c6410f05672632d95dd8bfe57b4aee99c8abef1a142fc95f6b39b4cbc9d659cbb3822262ce4c68909c21aa2ce3c6850d516716a12936ca85f50bc9b659c3a5260862ce0c6770e521c64431887d30ed66fe1f299bd8be64ffacddcb5f0bf22d8acdcc50b0e325f6cc7c55f7abee4db2cdbd2f7321163e63e788ed10fe61dec7c936cb0df04dc9d0551782d207629d0c0ed2a2d4bfe13783789d53197c97f48b18d121384c37482d863a1ec219ecea9060e1cd41ce8363335623ac416833d11da20ec38c9877274222c41bc813904e655dacbbc36f32353aa6cd588ed259a0d8c38c8735060e5f6ccbb86351d5161de38c9876b36b4df446259b384ea08c2cd8c3d707f966be29991a6b35b1c643a759ab8e325342cd4d83324a5669e34e84d0b34b1bb49f059a38dc24f82cd0c4e30cbe1ab2ccfc267056557be26d95eeb0031a64c00553b91da23ac3de92032a75667626c8596a99f1a74a6758cb8cd2632accdc5a30cca1d6c34a826f11416666cbe883caf2b1c6cbca59978e6a1d3aaf6c7172bd934be27084e31a5d66562bc92f4ab1f1a4c2bc958e8a0366342bf8500b1d31a64c74599386c60cf2cc8c57327c1663e18387352ad5487e2bc921eb31b1a4c2bf878ea7fb156c2ae86fb27f9160634985810f1d0a7e32086490da50a3e147829f0cad16a634c85ec861316a418487ceb313029c22b849aa58f19e496399890055662e0a1812eb3130fdc24a58fb8e3263eaa77c36129dd661e13b82f0b30b5db4a27598384de493ac14c58308b660a4c2f59818cea1b4a927d24f06f1657e34c995eb2ff1c641f795a8b2a365440b658538d3e1d0cc29597d904e0c8acbdc699329565e638c951ca8df19f4a375977a59a142c2a586352fb5075e025804903ad178e37a85e2b1d319bc30698e8b07f4f74c1f5513aa26240ac8bc4550ac6645c37d8558b2eb089441e8831067563a6c7485eca8a7110c3549453095d65ce33887290b91532e48188fd11c64bdca6545318d1e14c2cb8d3f325464aeacb7c169326d657e337995eb2db10f427e57818d0e5e02af3c26f32b956a62ff95e72b5148d61ca9234918f0e5446357e9872a5fa2c1cc4433071503638c940cb1530894c54596b8b0e587acb4c72f260964563ac87871222645448759678b5a186c79858e58e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x338432b85092b4e553468b83e50ba25fc41f181f502ed6afe2b698030e025b84c0bcd050aea33b2c01c17d302e1c0c3879802b57b34945b28ab51566587ad5dc7a30f4a1c0432486a30ac22cc40be8cec917b089494e88bd10764eb2d5cc67f0f056ade0b99216b56b12842ba84db09f64752d59c5670f656ac61ce91a2b55f1ec4bbd5aad87425372d55c3a12b651f0eb6f87c32f4d61a6286986885b71a8c3d987a485a70b6c31982d28ed31a543b4551f8cfe0e4c13b951f0f056aa61a981c506ad14c62868530b54f1a8c26b593d8c1a64f2927c3010e42493a94ec73d2539639e3b098e70ac16a9628487390c6d6a8e26e9a30b2eb1cdc3c745578e02155c3cf57d1845e5daa9fec56727f9518639f9974a5ab142ca30445d88ba02e426b52838cc25f42377c5a30cc64b549db46e58dda1b7c37286ef25056a86b6f99f91b756a7e2d685ab0c411da63b49a9f0dc655a2d4fd2ab0dba1da2a38c66528e14d4644e8915113e4cec9a85a9d8be217ac1ee979cb537097410d5a99862a09ec1c75a978e4264a2d4ac35f3251232613482df119152862a485470c621b9c3c7529d8d1e4a723bbc77729421aaad49c3a32f09661635287b0aeeb1bc437386e12edb0e84bb699852eea2312b8dc4550ac65c6ab39c4f12ce56a46584833d15e910ce21985f0b51f138c32f9110b01f441c2f7c7792259135630685ef301e17aa196c52b261a103419684d502396a3619e8afeb4bf1ccc3a7874b065a697a884c5090e6615d4d2289031d62218c447887d0a3a52bc3a7813f22113786983938b1bc15c863479720b51715bc2ba8c92b513344419e8cbcb50f15bc2ba8d80b50b021400659e38f66519abd0c45133c550be39a85f7285e5e82a6ad4d533556a0e398873519956a06585833d15ed69f6d3e8cb2b4ff333c19e8d22b4fb0cf4683535d808a4d72984c69b261169eeaf388fcb007600c3d345db8e66102434785dab4f3501c9789314b4ef1a64b1755e78eb6579ad3ac39b06a5671639899c4b4e74da49c088f326da1b9c9fc5a7183ea09fad37c3e534db12540d28498b27314ccc9c52e98f5a1b5a300c68b0c0201049745a6b8caa1252d34d11d0b724252d33c25305f16996399817ab4c7349c19e8cd2b4c30374c3f59ed8bee17fc6f38de50d3267b2d2fc52f34bb17cc20288cc9d633ac49db5323a6464b72d2dc5790aee339a473c5f711cd6966488887d26d9695e34a944e8bb717dc2ed5a518e5e6942d2ac69d0999694e1d283630791516e97b945aa81b1becd085323a6465032d28d85b11f9693e3339344b49b1a64a285969b4025e8c9dd96c501c20bdaa9ec72f32d254f4af65a4b874a22aa9a8c3a126a1692608c81dab48f4a8c3c65a458cc653ead21c73932414d463c6878b0c664d42d20c58308b668fe0b98560b47b240c43198f58a1663d2d1dc06f00e607b2c2ac4ef08a21a749e184cd30aa58e4bb35a3982d251ea9efc80f10124f7ad1bc533205d4a36111928ca8eb1ce4a3a5a358d0e1e32974c26f05ce4edc97482d8b4671384a2094fab463337c9f95949b29253eaa5cc5f5338d1806173868b0eaa196c2d1839f04de4edc48288fd1212208444188a124821f049509543222236ecc4883c9079a090c06584a30c0254b40a094b8b45b142cd165a2f8b124d22d16c5712c0d5256350822f09a6133405c9494b45768ac3d35929b252501ad15c16930054cbec48932f0ed968a622d8560886710cc12e8624b44f1974a7d5a258d82195a8bfc8ed10af1ef4a4f43f38fd2215c1f950efa2fe528c8775a23a546527ad10c7310cba17e4aff5a1fb07a4ac2d05c0db017565fe349857f0f0d30462248c10b15b0d741ab5845920a220cb9a53ef89b6110ca1f532b8d461332587cba1161d4ade21884189a430b9c7544d1d88b6160c2ac4d158cd21b9c36e93ef27c1343645288a3259a480ccc886e70f15340eba8984499d7039417d4cdfa56e444263ac3670e361d32608c69327512e866818c1119be33ac5d085890b0a348468a8d0c97432e846818c751a4215dc68e8d0d0a66159c8f24d1d9a0631d46908c111a2b111467cc695275131d66818c7517421ea4b2686f5327633e4686856f266933e62b38ba098eb337c6758ba11a06347468a88a71146480cd0d8d212c8633e463a85090e8262b268acc111a3a138c66f8ceb08ca2e846819a0b1a1a116c2c28cf90b2e15dc69086a32c8631d43a0997f1a2a19dc39497f1099a4cac21a843d27fd682e60884e31a0615bc2cb4d1f89b615d42cb4cdf9822110c26d8d030aea2e8467c943f0b2e345445386770e5263ea608cd0319be347c97b920318223474d0d8d2119f2687c67599093415687e66f8d1f18223474681920334363484d058cdf1a3e304468e8d032406686c69085890a662e84d0ec56f0ad24792d0dc577260b1ce49824c1199f2347c9018d030a661ccc60899211a41304638c8d030a122e843d498191e423c9463a85bf1821347e68f8cdea8b3113c0064d1f9a0633e428488a310fe2e8433e8d1f0a320f942b494591a1a15bc2cb84d9092a110422888d719d6227427089151a3a4aec6909a198f52683629991e8a8b32e842b4867d1a065f5c22a8d21092a15dccce4d1f8e4e30425d0cd031a3e683469085770e7233e4284871f28b23434d0c887f11fa146446793f307ca) (ReplayFast.packedGroup 6 0xa84cda83530736193438585ad33a20ef455b89b5155228049ea87550e4223bc180992314ea20f4c348a84812f0e649c69ac910725adc101864f0b5616b4aa796152ec20bc4a95806f01c2025c07d86212e855d86130927f2e87389c575554fad6e1bfc38683832e820d4c031987e955716b42d88aab2c9e553ab85cee30d963b92aa7caab3592039441c96b70406378c37f86450c9a193c386863f06a606e4aa7970b077a0bc4b4c9742ae176b240dc80e5030a5d841de554f8736078c327870d0b56019c1768261077a5d041c681951c4e2df462f8c690e3a69e29acc2570465397e1c7839895571eb46f186ff0c8a1c3431f86d701ce397c55583571cc30514d614e5f8dfe1c341a98aab8c8a16ac31f85ad0dae1b4c21e82570c4120e66f196932cda20e2553dac706a52a6e73085b91d312a5e2d585b1007609649ac821a901f397c2dc8e808bfb16b42d8964e840717cc6f1883904061eb479142038b56080c2d68de30be66b54d648ddb0bfa17ecd6586ff0e1a05244078a9b26aa0bbc9689a75152d2a6e322863f08761eb43684a978b5a16ac6ed869105ba1c5454d8a9717ca0bc4335940704d2030cd66890506d60d9c40b88210f8e0a1c9c388090421203e16e85ad0b56376c398871515362a5c6f186ff0e1a0bb41298be506a619aca03987304d21a441cd8905120669e440b882110fa033414393870e9e482c108836b2a9d080ed6a9acb1bc60ca437f870d0b5a198c38e9adb05ba17dc5538aab0c0618143b689051212205c3e0970b05da094cd6c835330e609a41cd8287359e0f342dc820306d603343e3880f044e3a04bc78e88ae1716b46f185f335aa6b74d6d96b735926b7c322863f0f5a1b44d4a8f2301d2050cb855adf85361eb477259d1ad6e1bfc38682ed05424b44ce88352b5b76b6c6f15add8bee2aa2d6dc5f3107318fc3228838b5b317dc5f35ad58be618fc6f1864510721eb4d6a8de30be618fc32286d11dca0a6c73a85b91df26b5e21a9666b5ab378c2f9863f0c8a1eb4368825f0b5616b42d88ddb35a63c0c2ec82331d196b4e37f870d0e0a16b437c842f27b16b362d58a9905ba378c1778be5280e24243e083c9073e6b32d68c5f71b4d6b3e9d393b6b59b346cc788b5cb59716ac2d68ddf0bee3792d64c5ad0b62593cab85675acea390ad63dac306ad674637f864f0e1a18fc15899b505da0d5c1de99d1358b04a40e78096b36b193c31f82b105da4b42bffd7ff1bbd5fee18f8e6e8b7b66d42de4de38f62378a752c7791d493ab631f86f90332066c3c14de38b5616b430d8de32ff63cc2703ce751d5a0a0c7035ac3837207b2714ce751da20c7c7145ac18dfe1c2c38687050df206e40da93d6acbb597472c5aa78ade373abfdc5ff0b5616b4bfd5a958b5616b47988e751da238a418f9a2ab3a31bfc38685ad0b6208cc1a99aa907795ae6b5c8e48853716ac2d8829b2d37096410d54319cb25a6c7234de38b5616b4a18861b1bc550c66339a950f5e16ac6ee85b1240e2fac10f820b06ce398a9e7c26b06020f1c1e199d1279d378e2d58ddd0b5a50c46f15a95b54e6a52d5fc3010e4a09ac10593cf10520c8ad5ece710b723bcad5dc64d0b5618fc2d784353567126c20053779c9a37ec71f80cd027a4ddad53c5ab1bba16b46f185f7354e481c98d5a958b5637742d68de3352a186c2fb85ab1bba193c31f965718ce39cc1058beb056206947945aa78f56659ad4ac5ab1bba16b46f185f70c363b8a046c101011950c62fb8f308bbb1cc438b85f728621772725ceb71d2e0f1c7255a3f887a6a7ad15cc5f0bee318ad10c2e7222d5f2683e91dd0b2a47ba0efc0b72f92039c0ef52198e5e15cc38c945b2431544ea8988c4a393476c7e284a7239147867dd84ad237d473e38a9a209f9747848e784a71f95650e22d9aa6b02f1a8c22884d6a62f1a74027804908a24c5a94fc731253d5fc63499a06a6671a7c3a198c2a4b31a7432084b70da13d8e218843b09993d6634e845b0ec2133436a84d10b0a5cfa7a4cf491ec63d641a18255046129a62bb85731b65177e134933289871cec1d2939c88bb117426185df24b229a42bb8dc494d30e540b9856d0aee29a4535961cab4f0b7cb6d5259a4b2379aa17c7312b4d496655a8ab3121548d651c8a370055177e22e85df16ca15dc5a445df898611742b685df357a0ec4668856d156a05f455992c918ce1c841af9929328a2faa2efc4c302fa15b42ef96232c3e15dc53445df89860ec491a890f0f7a177a91ac57725c632c22efd4c30ed5130e22e8d250aee341222ed7f1246a0ed422e98168917650c8b4445dafe248d41da856d08b61a8c4fb89f5076e31dc3b085df099a135c22e81c9016e47ecab39829326e16c4283870119f650bc58785e90be249640fc848b098550be351845b09ae02dc26687b3285e55342b18d1707ca49649ff45dfafe248d42b69a2b28ce177ad15d235356665ba2efc405076a0edc63b8d050e820e6c5878691044a177c4618837273a304a91acb112fe215b41d99235167e252c4a38afd16c61c7c0b9961d07222b3e5739a95159d5fc6bf89a2b347e15d45a45a3f966215b4b70845b0e0268fad15cb112fe315b4d5f9a2b0ada600c8408ba113ee27d4d5f87610dea1cb437f87451a0a31dc2ba9abb19da1e443d9934708b6559c2b1877519f6)) (q (ReplayFast.packedGroup 6 0x4adc7764e6186920ca4725d6a91c652a9e02282430f89080e072820306660cbc7198e611dcd080e072835d04463bc40a98e4b25622a9c1018e332446398a101c1b9036e3b9c1018e10954f1bfc3868aa69d1f03440628eef1c2201249234e7f883e109473ed5271dd939e60728e609c975a4c7258e669ce716ac2d6969f1df1398e71081951da9392e76a831f032a388271dce4d1c4f37ec707c1991da9382e09e81129bb739c4140809a9ba70f1c74c438382ca4af2101c5ad0b620b3411c8e8082f31c943908be2812f025c1d18202812f025c4ee89df04060e6c327870d100a0e3c0bc8b0084075a6c04b82032fee3b42101c0970b5a080c66685ab198e374c2f98e0b19a6198c9db89051106376c16e86cb070633426edc64f0c7e025c2d58203198e382c6698dd30be6376c9db890527025f0c1008e0f05625a6c0cc81a51d8d383e04b85ab0406331c7058cd31ba617cc9db890527022e4ca6f8c029c17374c9038203012e2e4c2f985ad199a16ac66387312b56300a6edcdd3012e080c2d58cc70b62382c669920717266a6c6ed4e0b8be6025c2d68ccd0b56331c38e99fd0402382c16e86cb19a21a14ac64dd3812e16b41018ccd0b56331c2fb8097040616ac6638e0f19a6481c5c98e271ba639ca713d2071b0f16ac6c34e0f812e080c2d58cc71dc64edc48293812f86080479480972d36389c6014e0b812e16ac663864f0c7e0abc5c98ddba72a300a6e9c20b180508d62d685b104a608d25f3c35f359d1aae0e7810a87071a1435542038b5a16c404b823904060eec73f82252d36382c75b42038c9e1c346e98383071a0a6c10182250b5a16ac6ed870d2d36506c6318be706be082c73142038e1a193c1c1838d1ba60b742d685b1012e08e4b4d85ab1cf20d7c1ca941b16fa318c62f8c6904d21a4416a820310390e0e2d685b1012e08e47078e7f070639f2707c0970b5a3b341128aa92e81374eb4d80970b5a63dc76682251552374c0bc83bf1c963a5cb1382c11c1d374e2d68225012e5a6c327870d071e0efc6e98e8f1c170d7c6314dd38e1a193c1c785ad0b5608946ed969b0dfe1c2c37c82c305820ae416f8be7240e3794631875506be38ec70581d51d96639cc788dd2b1ef16b42d8809704725a6c1b18e78b1e3150c3775869b4c636b2ba2d7451df539167228e4eaec33c7c2158f06accb16ac2d79664ae8b3c3c2ec8e86ae8716ac2d785650801391672285d91cb15a3eb478f30ae1f01ccb3356338b5a16c4b19569b812e0dbab47ce8d0bb23c0ab3bc1552e1e0dca794c1a31e514bb667f88cb19513b364ef82251559378e7988ef90b7239d22d0d6751cb105e60ba817925790ff60de9252812f025c6f1863f0df216841fe877d0ef6067497643fd8b420ff47669677087e14e40389a9eacef025c78c965d8ef23b72766c6450c7e378c36a8f1f087614f40aa81532cb916861fe8097240e378c32685ab0c7e1be473885a10d961b3c7668be517921c5cd39967717613b3673985ab2d1e317c1b38f1f28423b32b47c20b0e2e193431f86f9188e69cc61496779e3e51bcbc79a6c8b430ff404b863f0df21dec2b485a09b9f10fc54d45a1812e18fc37c877b0ace16826afc72334e516862d785ab080218fc04b86f90efa481c2d683952a8e3be42d08da11b4e2f246e78c468b4316b42d083ef1762357c6148dcf8e6256aa2d0c5a10b5616b46ed8dcf1a36317c39887590a160c04a97936ca5db191431f86d30dae594c752c263347d2a6e1309a9e87fb025c54d83fd1d4a14cc78c4ea5a40e39c42d585ad034a0684d1597452d610ff604b9207153639c41fe8de30c7e1be475286cf0efa1dec0d193570be66a52752c0970b5616bc75284010c9a18fc9764ea58c9a16ac31f85ad09323a94c7b8d5a9d4b025c9038a9b07fa0bc46f185f30c7e19143688097240e2a6c73886ff0e1a1be402f806704be094cd64967706a63a943c18395077a6aa4d624ea58b5616b43bc9a2b24fe5a3a738c5ab0b625a6a54dc5f3012e378c322863f0da62a6c75285ad012e481cd6c85ab0b6239c2752c7790b5a16ac2d785691d4939c6d15821f041639c2752d8f735a210041f78ed49537025c6f185f30c7e19143698ea515365d0c3bc819b2d725d16a108edcae8716ac04b863f240e2f942d686f90f060e5468d9a2b25d30d9cb824ea58b56025c9038d878b62087a54dc6450c7e17cc6f180970da62a6c73287791ce12a6e90385ab17ca2a6c6fb87791c052a6e1418ea51d250ff604b92071bc619142d085ab0c7e16b4037806d00c6188497497430daa13e407384f507fa376c5f28d5b1b0e19b4347844316ba63c468d875b04d60dc443788fb1b7d0ff62d585af00de0ff42d8920700da086cb3a8a9b078e5544b2d574380de16b42d5806d0c4216c404b92070436378c322864d0c7e038407486d12e86599cb1498f7357a1de4ba285b91da95d167358df308de399aba1c5ab0b5a0b740318b5d31e2346cd15970b86ce5dfa974c06f0b5a16ac03686212d8e3c7a101c7bd276d025e3d6809704063cc204bc0971bc616ac2d682630c4210fc974954fad3e3c8a974c263347e191431f92e89c8703841509356955737dc76a846f1db12a166f88e470506390a04bcaab012e1eb4b2948398e625d1204bc2031bc65c2c04b83910e1a1bfc6f180971072) (q (ReplayFast.packedGroup 6 0x5a2c2fb85ff18c10b0e06d8049007a1bfc322864f0b6216bc3eb81ed005606f40df93c50f4e0b0c78e418d8fb6063470c819d1c191f6e002978f1ca5021e2d885af0092021c015870b0e1a06dc0d9810a8faf0124385870d03da2a5c0db810a8b7b19142d5863f0b5a186c54d86d6854f5d0c98f418d800a16f43ed80052cce10d42d684a124f2063415385af0b565c04039806f00c2100405987d71e06129c78947d7800a1f5c01e86ff0c8a1c2c38687050c7e1be46ed86d51ba64ac26edc005007a1bfc385870d0e0a1be40f68a970f6606ec75693d69ba72a5c0dd93d70216029c95e4a97870607b2405cdfd095a38123edc5ad094249e472784a7152d16f600285ab0fb616f4b1c8e4e8707058c1c145bd800a16f440581991dad202e40586aa8fb700143ed8dd28faf064c0cb87d69ba76b5cbc78f0690ab16ac2d68854952f6b5c72848558d9a4f4a403c3492c651f6e0028423100e395421c84d9019616ac2d79667080211942488df100f602743ed885509d61a94ac39430900f00142d585af100e1004405d78f08ca55d470048078336066476f47d78c9a16ac31f85af35651aae2d585af0801187e3cd85908b7b16acb1c42c3812e4dcc9b842a79e1a129c77f420d8e3a198c2de42039e3a070e77e85291c71063625484ad1df5053eabd809a8183017c0309a9e811b0124a6240059de6001471081a31da90156364861a8013053c9af4005800a030475c824b048e3a64b498e66800b01540608eb9027e001471980ed011a37ec0c681131c7600220c6c0c11d7216ac2d8831f1cce3b54153821e811b001471980ed0086015477780c11d7204fc6f486450b5618fc2d880d10012044c18f8e672d2649dcb36821f1d323a04ab88ef72d0e1b54140920706661a9c94c8cc3199e11a416182b90ddd00260218eef01823ae409f80310b5a16bc3f4927d083e108c54b400581823ae410187e9000a399cb6a86ab1c7d00160028e112d263a642d5927705823a02002c0551dde1f5c10187e9031a012c0608eb9027e00c42d585b103863a640028e670076023471f92772cda087c76a8e811dee0a041538aa71bf61f4c30f400584061fa40e18e9900aa3bbc3eb818d0096030475c813f00620c7cb6a81131c7e0014004808d0f8a00dc4018dfb050608320e1c0c11d725a4c73396d51c7e070cbac47d78186032c06880d51c2237ec72680872275080e02a8e3b00aa3bbc0c680c11d7204fc018927d008a3a04101807525a1080e01880551dde06340608eb9027e49f40238e7c831b107c2118e7c80ab030475c82031c9a374c02a8e3f01de030475c813f031a044c3f488072d26399c2d685b11df21b3cb2782f31d020a04a9c420381823ae42d685b10fae080cb278e808faf202c73380551c7e03bc0608eb9027e063408987e90fae3a647078dfb0506187a405c0551c7e03bc0608eb9027e063408987e90fae16ac2d89693043e3a64140861f1bf60a9c76a461f80fa033c04d418d80aa38fc0608eb90c3e04fc01885ab0b620c7c7338ed52d2659b410f9277054e3a6477b82811d0237ec06780452d2a1f5473f87c880ab01547398e4c80ab030475c813f021a015406980cd018e3a646fd8e112d2600dc0c680492eba0234b588ef51c66398c9d0405581823ae409f80310b5a16c41e38ef91daa3a64367829b031a593c7338dfb1d020c7c0f782f3050201549ae461f8b5616b411d824f04963bdc74c86cd087a187a060c0c10d573a3c76a40d985620e62060c0c10fa638fc3558dfb1016036474c480b819e3984b4a40d981b239340a8931881b338fc3558dfb01b203043e996970502398474c825f01d20bec3678ef88d573b543558e431d311aae3558e1105820b147408ee7068658ca355c03701b20434385870d0b6216bc02480870056042c0a3935f1de10366086870b0e1a16c42d78e4b1d02376c74c8e271c9a0f1477382c11c22012474b880b006e0364043802b0d5602ea405ce971c4e392c7408ddb1d3208fc022880b006237ec73093769d2f376c74c8e4b1d02389c72683c51dce0b0470896e700de01ac29e8ef09c4f376c74c80c11c761f4c7138e612d2a38fc739c1871de539862d585b105020a0cab08e669bb7376c7308e4c9bb739cc7088e971bf601ec0608e4b1d0238ec022880b1dde1f4c018813d1bb6399cb88823d0f921f8475bc4db01693a5e12f80e11daa0a841784e0b81de382a739ce731daa193431f82a1034a12543f54e738062392c74096571cce08f440580451cc23b54739828126ee3a3e0c88ef29ce703749ab4e619daa06747794e3b9dde034406a8e3a9c970954968480b883e202a060c7ef01823984b194a9788323bb2405c5ab0b5a202a060c0c106dd202eb749686899306dc0f642278d9e0be2060ce811c960d140608ee70dfe19143d383a7012d03061a28ee7018204f47268ef103765b4c00f82cd34163842060c3451dce0ca44058031152e39cc7478ef7018207bcb2b8e6681830b341138e110bb2074406084c91dd93a3e54b83451dce051c0228263059a384415f81d101763a6400780872dde37ec20f8e8f0f8939ce11f82431d3239cc77b4a97828e012c2d585ad00de3a5c11e823f0486399c74c8ef7152e507a74bc0c300de01142d585ad0f8a39fcb748ef69c970ca43f78e4a9cc716b42d785291de2) (ReplayFast.packedGroup 6 0x25a4bcd8767141638e453d947514c5282e01d803d31391d9e1fe896312d25e6c32e868705c213044e8876714164a2c48288830d5a136401b803d08aa1264321867931aa25024b4c9630cba1a1c1fe82e1098227443b38a0b2516241444186ad09b200dc01e8969133a115424c864331aa24824b4c99728ea266a1fec9630d4a13045058e3712b20ff471a890e87fb258c35284c1141638dc3c2896907fa4c124aed73725151d9e3b389630cba25743b489ba92bb13044e88e3a8ecf13044e889630d4a38dc3b38e3b12b92746389871f0e3a386c526476792c60b8413484c10cba1a1c01b803d1c760e9ca039739312e1d9c48284d90e5a274424b98649c77258c1d797809c73265cbcd8a4c9c6f018c01b803b00ce1a0413b82f9056138d63de92609417258c32e86870ed2279c38f83a71c6d1da61d687688983258c3438e350cba00ec01e8913121e220c3de9a271416138c9f994710d521c4c2604e3592c6686c32e8a47141e1c7c2719a309c5f1ce471a4e258e5e1d3a4b1ce2f1c4a1a541d389630cd238de397944e9c4b1c844cb4a258e7215dca3149639c5e289471b83a712c600ec01e8e390cc6265c3908a4d0b9a38942f98a4f0e5e4b74488887d06ce1d3271cc9970e421cbcd2b476984de1da2512ce2f144a38de7178a52944b00dc01e8997244e23f49018a0b2ece289495d8a469c6b15dc3c34e338cde3892717c3a7293e23f49018e2d8e5e6412713c675271d389601d803d33a5130e11284c292c719cc33a89628a03142c2804e2192f60c4c4b64e1b807600f433c85d09c3348143c64e15807a446c3bc91029c234ad4a1c4e0f8cde1732702c67d006e00f422a85630939380e237916c9bff268c2ff89aa9bfb11149d44dfb841667f26fad21f24565fc26f9c5f9151137be2d1936a9bdb1434ade4deb8cba1db26f4c6692821376e1b183671309374e0bf98da90bf197442f4db980ca01a4660c53d22e9328e0a08fe2975b0d9c8b749f38aca47924ecc409238d273627091d890bf15d4d194855881205ea407c9f3062627ea405c9cd06262762403c7310bf24db2355c367132d13062f985cf149910e638a9600885b10dc4ee4417a84a1d4a205c72327f10ff62bb897e86271ca45d64235809a012c387870106b5002e2dc800b31b9089e21699b0832702fc0118021011e02442f398bd082d042e189810a82a70d84a5840bd8cca572a046d98f1811014e25d840080a301440f380530326068472a405380a2079c0298183031e3952029c05103ce014c04681a51c9102360f38e5480a71c2c386810b011a01440a9819b00a6032c9af8f0880a7066c0298e18811b0144046819b1e3102360f38e5280a700dc2d885af0119014602880cf00a63a842fe8235017a014c02880c503ce030c729815124a6089cc0e96a31c35089e12f8226846b02f4029840b359208d408f9ad307fa39c4903843185863c8a205dac9046a38e476083331d110ff600285ab0b5a39bcaab840b1e3d02f6029805101a23c1a029c6ff0e1a1be402987050b5a10c49ec4053817a014406280d100a638540f38e5102a6033c74e86450c9a13340df92b0817b014c02880d1019e3a740628e150bfa079c72880c30dfe1c3405e8075087e10c4ba2843907fa0d6cb7c443980a203440678e9d0bfa3a1c71b800507ca193431f84990b5616b475e9ac90666330464383ef194502f62fe8e870092054c71b80050b5616b42d78417017a4d3c03b8ebd3592096413083331cd63c3cba2840b8b72330205ec00f017d014ebc88052810f00141f285b9101e596c1998e2e80a710ec02880cf018a079c0618e091c8e014c26085030d9e396a029c40b03ce047c2fe8e451cb2393c716800507ca16ac2d68e570a5236e4b49967480a301446fe86ff0e1a1c142d686f927b210c470040519bde00141e980531bda03b4043852908721aac05e8deb095a014205ec529000a0f4c06180bd09420142355c4390a5215b400283d30dfe1c2c38686f931ce01442b88b44887314a42b6800507a610140f38df10dfe1914028880b1bd606f43d38579012d021e70281e71be2021c6f581bf018653847004087819637fc0f38df12f223802029c1e71be2065c701405180a2014c043440b897a10062d685af2e65047e21e8854810f047c3f9885f081501562d585ad00a9001e066920129fa5a9a002c0052f1e001421c85ad0b62001c11d8f1f048608cc7444007800a16acb1c800706ba10044038e01010e001478c96651e0e0354bb084910d5611946e98e412d425a9a6e9cf1903223b7254dd7190f89201e019802f153512463ed88071c6910060028f190b5616bcb444007800a3c6400385ab0b5e10042488e00800f021c15380051e325994bb085ab1e3e374c7128ec1000e58e477e4007849e021c066802f000a011cac587d5005e1f143f385ab0b6216bcb33840100ea119404e9299000e0a04089821b2ff5374e04380cd005e0a9c0028f190b5616bc200963908ca062c720807d013a1f546e9958b1df9374e1278ec0953737ccb2b8df4952f16ac2d685ff0bf22a2a3edc047008a3a0a355c6ab00090a9e0a08ec0831b07542664087800a1f6c0c682a72cce021c0c99aba85871b3c3d9408781b600f4b8796673576021c0f642a78fb60014bc7818d030e066c0cb82a72cce01cc16147d78b5a)))) (q (q (ReplayFast.packedGroup 6 0x19c5268e330ba2293c119880b0dea1bf49d1812d06ae270a405c5f3002600ec01e806700d208cc31085d1149e1bd437e93a31766270a20bc417293d1aae033806506ea0c4c009803b007a1aac549866f1c6617342e88233154617cc37a86fd2746202c9cb83528fb30b74bbf46ab86260d9c38d806700ca0dd435589fb2dbe20f443e8313283a2a8c4a687670be661ec53747678e861a6c009801500ce01a482c85e90462590c20a46ab86260dec713897a8b770c04ccc96de86f700ec14082df04164e3484343138626019c1bd806506ea16ec01c803b1fd10c4e3ae806300ce1aac17c867106f61f64bd6938d240e1a6c2dd877d0dea5934b5f806500d214f41ba8281062600e401b802d007a268c48c89971b7246dc7f88f711f860da41b583ed018a5612355c6ab05be16ec1bd910e8d570dec01b803b055a16ec032806706ea25641b3914c8b770dec3ec83130eca019403180370076019c03487a90c4a0be41ba82ad0b7638844ac897506ce0b9c2ff90fc8b770dec03387d900d20c4c3d4862500c60be416f910d00ca0dd4c178dfe86f70e5449486ab06f61d9c2b385ba8ecf01a418980670c4201941ba8765101e2624587836714c516ee03280690a7a1aac0338929002608cc3ec89bb00c6003c2dd83b72c86606405f82f9073e3eb489945bb86f615a435587d913761d142dd86a326921e842b6839b108516ee032806706ea0c4c2dd437b8d56004c0338929046626ec1ca806500d214f4477837b0fb21d14033806506ea00443b3877b0dfa0d5ca5a83528ecf1f643a2863d0cfa1e843cf839b076e15b4421437b8026019c11987d90e8a01941ba80111c0a5c7c096835106ae0e6c37e82fd0e1e64ec3bd864106f6157a355c92913760e5403280690ef214f447786ab0fb2019c0328375002608cc4978e050f521d14008812d06a20d5c1cd879b05fa1c3c2ad837b82b20dec41e887d06261d9c4d188db15191d9e38b8767127261ecd398a46925f1d141db98750b0e0d4c32497b28d571de403280690a7a0e5435588ee925326ec1ca87d9062601940318011001e0054034869f12521ea43bc943d082a590c05d81ed1ba61f6403180691c0a160c22d850509a51aae3ec87a9063a265c52986ab2f0d24a63ec89bb260e0edc3a2839506260054034892930be279c20a943c925324a43ec93070736519c2b6858d10861f641898037007a01a433e976708a250f425d8498908724f4497844512664bfc42188410dc24b4a499c3011241210e97f884327c21bb44994939b0f6283a499c961127116ee4a0826f0eb600ec01e85a3124224f449996df06ce1a5c224883f22ba426c2dd88a093cf19c403187d913764c1c1db94670d3e1d1400a80690b1a105470285f109fa1b5c1cb987e93770e543ec8313002600540338069046226ec34f87432c5e618431287a911660ee4d17841493770e5403387d906261d94034862113ce19c43d4869b0da60b744f6880f131226ec5878a7b8bee4e8a4f6cddb13da5dfc4c24a638bee46024f6c39d27124eb24f3c39500ce01941ba89e714c6376c4f64a6393ea275419e8a5293db01a418980670c4246043b38df293cf019c032837500d21de429e8ddb22dd2636187835a92db1c94a6d4963841642b24b0c73323f91f66041831315321f644bf896312c2082c4da496381061f644bf831315320e544da87c31401258604187d912fe0b7c9c6803b21111f6604187d9012e018c01b803b00ce19fc1cb985730b20b7417c86b924be2804b8589b48fb3020c1898a9900ca00ec03389b506ea0d9c84d914d04160e5c4bf47ab844a4a723b3c5ff0bee2a7a235c6710d361b4a1fec3ef2239020e1fe876707fa018c033808305f211ac01d92c112ea64d44d543fd80c6019c04182f908d60c4c1fe803b2f961eac40792c112da64d44d147abaf9611ac18988db13451d9e397808313ea02744d5446b87fa020c55782e708d61d9c1fe806500ce26bc1ba836721fd1d9e041806300ce0be2235c0830f0a1eaa04ec3012ad5020e1fe8961135e258418989a3074e1a543b3872f3242244c41085df0b46199c90980830ce209a416f82d5122e1f0440b896105024e3401c8037007a694c1e6828b050e078c063809d220611ac4c685690361027601d803d00ce01a44b1911d34d211ac89e809d27be1f624b1c441006e00f43bc849d131a11ac70a4961b26a1d9e1fe876712c219c44b18a632d3209dc4c4872f06ce6484488887d13da62044f34a6392b227463979921133b244443e920a92c7258c4ac896986021cbcab5496387fa1d9c4b086712d32192cc2b82dd006e00ecc2c9207075a0c4c34a803d12c6268c397992112262444410888f2a8602cc4b486cb0d9e12644c6999b088a110c4ce89911eb2134c4cb84050ada05ec4cd49698ece615c16e83ad0d2a0ff44b089630e5e648448988212542088ccc7898500ca00dc98c83770ce21e1401c877d0dea1bf41ab8353077a6aa40dc81a692c70b74b85496192f6615c33a82dd2d3209dc4d7970b13f51d9e1fe876712f619d41fe803700761cbc4b089fb04ee0ac44d783a732420b741b3920492c31cbc1fe956b060226ba3b3c3970ecd23be033806506ea2eb44c44767874e25643979921121e20ec477839512c113061f791b687fb13044e889630d0e0ff4170958d0be6) (q (ReplayFast.packedGroup 6 0x21ba490c1410e9d246602e805b03d921be02780492391202e94d95cd26d11d9e9fd93eb11f51af6481886329011816d1392a334351786aa881ec8683051cb6683410261173e2bc857116a9148e0178a9a8a371024aaa44ff819a5a9a26ec65b0e665772259c7332bd912c6344888310e61374a29447390fa20c439a83612f2a0cec2f99852885b0b1416090d886f73e3c7c182bf1f550c8627193fb0ade2252189c6612bb50aee3e18da0857304ec8b7421d8d0209e405482b0810700cca8440698a461b8428d40678c561db2032c67f00c70ab415981f5043900f620a971308321784269403b801e012c9bd40378046115ccc49661093900464548596801f018c033801105f2003c1bd831300ca181450b803712ea0b7c35e403780c6019c00882f9085a00dc01d803d00d21a0415886550a06126201cd84524c1004e7e691af059a43c2007c42d001e004451b868b062628f4334837b24c20b9c482888309c61ab2007c2b90cda09a4239844301060dec0088313001e13745578755244e2414484988d0f822a7c840839b06ce5262007c0630022019c15d82f500d210b423284ff001e02fc1bd803700720b842e7828300263ce201cc66d04d2018c008806705760bd434b844300d210b423284ff06f60c4c01c803b1d3e3f748468e9b06420dc4c1c88d3120a1ab44628aae88e7018c008806705760bd434b8069085a119427f837b007a15b426d84b100260ae413482df1d3e446474d9839120a11ca15cc2bb00220c4c4ba82b912f511ce01d806300d20044216846509fe42341bd80391fba0c84041831308e6449c462894d0b0e15aa009c039006e004c01d8f411e8e3d3c18f82c505823d22258c0630022019c15d82f50d2e110c034842d08ca13fc00780bf06f60c4c01c8037007600f47d78f391efe3dd47c684b308e60a0c190886f28e625ea15dc4db00220c4c2588aaf0cd20dec39087550d2e018c034842d08ca13fc041800f017e019401c80670b9e1d9c7ba8e13063e4fcc7cd890511fa632caf382f906da27d47c683b305763ea23b3c4b100220c4c557866906f61c843aa806300d210b423284ff128e1d9c16282cb1016657447e93f290170044031806705f23a6a3b3c01106262abc334808306f65e5cc8589f48b9f00441898aaf0cd20dec39087550d2e018c034842d08ca13fc041800f017e00ec7348f7f128e4fcc48288fd3196579c16589f5076a4282258c06300d20044216846509fe020c00780bf0626004c01d806709ba0ae42588e691cda3dfc4a685cf21425b7484182f9058242322e7c65f058a0b2c754995d11a112c600884b100c600e403382f905ce3f72258c37b0022018c033831f09620be417390f68963019403383748573197c1bd87550e42231426e865f0d2e110c0318069002210b423284ff0106003c05f837b0026019c48288fd10e6220c35686a90be6173c2588e13080a657446682b904663e022e7c4dd0cbe00e4009803b00ce0b1415e82c132ba3a147748e231cd208c41a1831f1d75020e0418011156610b4521837b06262adc32e872112326a8c50e442d810600443b38ab306262adc1bd926111fa4904b6f8a01085a0e6cbc2835f13ba0ec44a9442d8ece020c0088ab306262adc1bd9261120a220cb9a88fd24825b7c50085f305ce018c03382f9007600f44058a990b9e173452d86fd0c8610b43d6838f2bae064489c480b81060c4c55b926111fa4904b6f8a01120a205c01b803b2f4e202c4bf491981060dec1898ab700222acc93088fd24825b7c500890511065cd42f9881700ca018c0338069141638dc9aa97a712fd23be1d497968ecf1d9c302c2e70c09202e1c882ac8ecf181416e8011006e00ec3b382df12ea0ab4405837b00220c4c55788438e425de2407cf95058243023b3c01107461d9a405c39113e91d9e4ea9643128d1af61ba83670d791816033806506ea018c00882f90626181435ec7b321fd18161b3837b80220c4c041803b007a26d44d789ab0cba1a2c173892106f6590c4c283a30e2a376c39a97c52b6e577c4d189590be662921bdc01113560c4c4d7865d1322138488888d30f7a689c4cb401180220c4c4d787150ed60c4c00889af0e2a0dec481887d0c0a26241cf88fd24824bfc374874a8c0b0c4c00889af0e2a0dec35e890310fa181235ec011062626bca038e2712b11816c3d899a86f700442f986051346020c4da85f7134e1d9c49040118626020c032806300ce01a41ba8011156e0d9c35e85f30c0a4d541bd93b712fe23f433a92412dbe4e3c50046bd8626020c55b83670e42202c54c8e330d79202e1898083156e0d9c39093b7120621f43a6873314e91af60418313156e2aa4398874d11da1aae3de876a8c0b00ec01e8e0e805b0e7cbcb40158e8a0ecc9c2401180ce01941ba86ab0e420d9c00893b7120621f4c36836700224edc481887d283a23f49208827120a4e04390806500c6003c00a80bb03da41243a98367007200dc016803d0c0a180c35e92211fc23d5c7cb813d019a010403d93788d7b0d9cb2a84178dd2482a00ac3670ece0decb6f897132162e82008c03b007a0044707801106ce0194009801500ce01a44a0876704662a2420c853b263a45ca008c367002200dc01e86730cde1af435f8a1522ba380c7ae40118e420d9c2f9841700ca0044009803b007a) (ReplayFast.packedGroup 6 0x49c36086e50ef23e2480186cd1e951b967c790091ea61b3609092332df51b0604580b08d6744dc3bc910c8c1f17cc3068dbf098f4e7c62741df807a352c350867503be1b4ccaf860e83bf025c33a84c70d42497c68481df0f59094e1168615316d077e350803d04a65d6cc0085f303bd094e6a5844509b2313cb6f83010e360d9c41f883d0dca16ec43488271b7e077c2db965508e900f63a3825305ba025c26381090826104435086b3045e62dc36686c1007a4b9c92f8c4f2e163422359c74704a6131c08484130d42630c359802b0172134c27a82f102cb09e4052816527891ace359874704a6352c08484110d42630c09487d9103a01da3ecc0b70fb1094e130825320b12076094810908221d1c35098c300e260f45268675097a1b44ae9860e8d670b7404b84c70e8e1a8436586cf0d8a416426982230166698492f8d09073e0b4c40e883b2dbe313a263c10908221d1c35098c3098e1acc82c822f045a291c0948a4d82c634340ec47d981ca1afe0b181d883bf352c0ef8dbe8d67352c306860f9b7e17cc0ef41098d4263942f981090c1a36fcbd08d4b03bf357c6ca4109b1ca1a84bb582230be6371c08484511346135c26680b309b21afc0ef826f0ec634220efc4d90be61acc13386be821336546e38d4b09c60424c7286a12ed6095c2f997d10e8e630c28581df016e0f7c3ec80770c1e386a3eccdc70fbe0b9c383c7b122550f7e21e850483bf352c6e3825709ae133c3288a47087a04a4ad885050e26039c0ef81d907360ec40ac92971a11042635097d131ca1d1cc61853f0a0e365408484d7099e29341f08451087a04a46a581d91c425d3a084c6a11b2a1c1c28398e52ed6088c2f980b30fb20f7c26681090caa1144b0a8d4b1a1209bc7108dc709c61afa710c5f30c1a386e2058dbe8fb302dc05998e50d425dac11185f309b212e435982670d7e371c30681751b7e102c6a546bf85ce1a2c16b92b30d5d1ace26c80970cae1acc33e86790d7e1a046e48dbf1b8e2f5438e868b2e711b9643e8827274a080495385f30c1a620a29bc72504164f3cd5f93a5078a6494411428f8dca09bc3aa865d0d160b9c3b6890511fa24244108883114249043e0973105aa44446dd9891079a0f2406584a30486625206ec4512c52037496d84d084f715a4056912282eb114427793c3017202cc34e84cd134619cc53c8097082610443a38aa302ea2f5492f8d0904f637243ae974904ea00ac094828f0bca18541ad835700ee0d740aa833f189e1f6436b428f8eba5d2427784510ce61a7436886d52a660a3c149971707fe5d9a13dc39f04f6088c2f286d505ba0b4c40e848f189d09ee3b2874714f241643d6860d0c2a1b5c6df807705ba6b3c09398ac82eb09ec0ba8dc884f70a049e180b90e8e025c3ae9749320e342413f839f045e41643068dbf2f52313a0bad3c301721a7422884ef099a09a416f8a79012e19ac46789051212205c41087c105160264bd1976725b60f5cbcf8cb50e8e2a8c29b839f1a121d8c0ba974904f600aa29bc0b307920b4c1ae822306ae073c1a9417582ea0ec40948537033a076a70ac75933e9384e3158544895f00cc01a8663095d383e85990a50bb242126edc71f1bb651349454e0584b60db2701c3a12556243c41d87bd0ed61b8c9144dff873e618a438c66310e24eda6f9d41b24be0c5c5234335866a14b26edc50b0a41374e94299fe90e34df40198035095f1c742e043838e7a1024347857b0892143443884ae801f003c1c14db9801e6b02686c00f2eed1ffe00787fe9767003ca464ba1801e5252485c00f12152ade00794ce9567003c9634aaf801e587a554c00f2c392a8e007988882ef003c0bb4a9f801e65aa54dc00f2fc92a6600797b69527003cb104a8d801e4d9a544c00f267905b6007816c94eb003c9654a6f801e5912531c00f2d49153e007854e94b7003c9644a53801e5452527c00f27ad293600792c291cb003c4724a47801e4b7a521c00f23f528f600792568057003c0154077801e01da237cf53224e11bc88d4a3785be2eaa50ec69b077d025604a8462942f5e541e788ea942b003c3848317062a09dca6743df87c2145c1ef84cc8c6718b43199a471189283ed23928a94171a4c39c85750f0e48ac68f4a01ad7a1df24fdc13b023927d62329ab493db1c648844601873e180226ac69909a9279e3ac92d48bc305442f0400b8492002a377c7550ddd2776019935c8bb71c5c2ed49d58ae634324e1c735332526ee390997c936b1c7cd1649758ca625d24d7c721274926ae3249a9c934f1c64a4049a388a259ca4cdc3a928c1254e38b8952932f15dca35494d826e2532235c7a908d526461da98029313160cca141b38366589a2dfc71b0b7d261639895f692ff19e4ca8497b8eb2532a4bac643286525c638c973a92c31c5cad449598eb263222e4c66f0b9122d638d88b4879f1c6c1e749558e2a543a4a9c72f2a89211601a8844929b03b408949478692508a247c7bd10760c04247862d06f1250639c976c927b0d6c1a981052f9924e600781730a9e1ffa437c049009e21bc26789550b1e24ec027804908b6134434e894b3436244c48787bd11066a3c498893912a220eca459879074e247449595b3124924e6d13893692670e54b23492f80b6005c1cb80b0925318f432084d090df255449a85790b26))) (q (ReplayFast.packedGroup 6 0xd425f2c1fd04fe007c18c4acd914616620fbcacd30260fec0fb4be38e4648dcc124be18ae615dc6244bdf98b215bc6274bd78e461c9c62f4bcd8b7205e25e0d4eb09c6138466a42bb988e2f2415d8cfe976b2ed45aa856f16992ed62bb857316892e7e2ca91d883ef07dc2e84b8ba6e6360a5bbc02330b92b36013802906312a7e2bc85731655279e63d82ff182d23de31586e10a891ace34e963682f32f040bc8be50d660e6c47b8bd70a1615cc0ba889d0a8a18d43ab8b77045a2444397831a91ef05e45f288f71c722f8a47bca9f02f22f945e086f316ed1b6e3d8959c8d6723dc5f1817917ca1acc39786db173e25be34a8e028db71c540bc8be51c361b6a47bc17917ca2f045bb86b30de62e7cc838acc906b1cbc34a92c48f43279c44c46b38d6605e45f28b8b16ee0d7c1d2836f33ed1ace5c5817917ca1acc5c58b7702f22f941d2896f12162f5c1138bc08d67663c5cf41798f4223dc5cf81790f522f8417982e7159a0ed441a908117be186c2fc86b2953f2e7c4b7890a82f32b347118a9f17ae2f8c47b8b9f02ce2ddc0bc876b11fa4bdc7138589179a67fc5da4e2796ee23dc5cf9a992102626c1b38bdf06de2e2c11c83a3275d388e47b8e27173d2a7e47b8b9f12de2a7c56648f791ee2b343d08e3517be1a7cb468e2291ef2b3441ac7a10f261e5c2b685870b122f345eb8bb533fe2264447851b17be652c5e047a19c7e2b342c48bb5179a1e845c58e33173e23dc45e883517bd23de71f8589176a2f343d08b8b11ee22f45ef48f78f422e2c71f8bcd0e82161c5eb87430d3e61842f885f3080a0d8caaa955b0ea120d698387a117160e8c71f82230e6a0d8c7198b9f07720c1c2c3833b179a2f5c41a88370a1a224c47b94570ea138ce3d08b8b07460d8c56683b5260e45645ef94a329651e863d083b715991e863a28e330e8a1e84325839f159a5bac5cf4e3f9c7e2e7c7218e239c462e2a721d46717be1d149818be10c360bcc2fc82e7227938fe03c8be11c4e4bca71dc39523e50df613783ad06f938e65e69a43121e1ef4a4f8bc09c6f0c041bc48ff8b3623fc3b64e359c6a38dc5f085d30bf2186c71c8be317c20bcc17386b29c7353643b64e359c6e2f8471a89029c6f1ea45f187150ed623f49208acd328e4eb45c54e358bf221f43988c7516ed38ce9c58be105e66882713c3b51599388e19e8bc08db725bc56683b1179a1b6c95d8bd7176a38862c28aae9c37243c6fac7bd2a0d37be1b099969b87197c27186b09abf142c1f793f729fd1dfe3bf87810dfa5442118d2d904613456343826b05d60e843c481212ade2344c284aa38e4e0c04d524a4d80e6524a40ec9290dad204632f84e3338d1ffe33495bb27f51f660ee81e103d204ba3c7c03d1a291e361808dee87b70f6c1ff40ff8abe03fc08b47078ce21a6c3d486d08dcb1cbc2b987868d9b15e46fa46bf871a47cc3868317156d18be2b394868c1f03543a7874b124251da2f2c6310c5e6582263c0f502c111be0b987fe87fb05d42b9944a851f05d42b9991c845b15cc0ba878b0f1a2274a7842278e7605d444e85730eae142c2a286310c6a1e3cceb890e83bf10bc25e974a82eb15cc48a94dc824f1a34cba412184d61a1c17588112fbd00f601e81270241053e4218ada824f15b4a33869f2d1a1d142b7853f024e2d2cb26831d166d049e2b7856d0d3e5a34b0c8b0921020e6c4218ade824315b401e87450ae2048435193492dc2590cb0c839b161e049c3d48b5f10862b92093d6430e8a4d2429f831d1679048629f8b2f2d1a682434d831d1ad504261cf828e807b00f42b785731b8500f601e937281431d7434c86710cad00f62b985710ade15b401e80a11b8e352c32f84e3088a1a2c3ac82e72222234c46887bd02120a0413488cf05e64b5c7488dc91d561de475141099a96371c271865f2222234c43298ab0132111423a83e505ce1a2c5a68109082610443a386a131861d645ea81270a0a048411685eb04c21c1a093cbd51a96371c271865f2222234c43298ab0132111423a83e5169a1d6406180b7024e41543d88fbb02535bec03d814e824f02dc6e3865f09c6444446982e70d16049c7558f9306e209bc1658d090762445a093cdc705ce025c3d7875d0cfe049c32b82b3096a1de42374127816e195413a827909a600ac07381290d7d048628282f9225611bc74d87af0ef20dc43ba999e814315b42b980970ade15c401e8dc70d162d34084841308221d1c35098c3065249ac4d182e703be01dc17c8135024e05d41138bd50d02497c684839f01421ebc3ae925d04f22a8c1ab8223189e4a849cc96de81432f543408465169a1a84c618eaf20164974090827504f21fbc01587d302c640e40ae80a1015e3d520bac15502e9089e2b78573169a049c6e3853f044e4d8c6278dc70cc20a04173874707fa17ac1a885f307626a8468443fd8bca67c429987b32265089e2b7857305020b9c3a385b3044e17ac9368c4f2f365c8c1058dc921221de484a42278be6131a0efcdc705ce1d1c038822d0bd6098429d81758f6244ca01ecb4d02ea2d34084853f007a077c5ea82df044e3a9c3079138844f2f5416f82271d2a183c8874227844e1de42b542279a96657c6ca8dbf044e0ff2307c097169a2f5416f825308221d1c35098c306521eb4338860f0daa12f427a8077026a) (q (ReplayFast.packedGroup 6 0x474a841c4f909ee01da83fc0732af141a613a802a8a9b11242a6997ea0c711242a6998c9d534fec44e81748d6f1adc75450518cea4b82819d98f067a36aa811c6410c921b5a108c00507ca39d47468e291bc60842141c31f05062db2800c6b73041126e24d86b70cad16f6322863f0b7a1b422f2c5730a1617920aac15526313aa6361865682ff408c81985d9200104060bf8a8502023aa221dc43f08761b52825c6990c2a17a2824c69d09ad3c06002842908423c0281cc60f0b2d40761b3986b2b660a0cb3c501786c60d9c5f9500f8e361c64622500da6765cb2805c049009e133a117c22f005540262859374a00b45ec1e191aaa007472c8f890ec9fff2f042cb4ffd80be016c1784ff785da0bbc03b48f78eda23dc3b54fe98d3a61042664fe188fa1b5a7eec6690ed1019ebba83a10ae608b49a8890f0a8a1ef40334fd98ce6644a7e7c39f25fd3f36285937f32112406967876b11fa4bdc90189009f9721842754fbba8b6228a7dac5990f7e05d2113c3a5044d3ece487822c9f5f2c8426d8b309f5b64245ec4fa9ad1e2a2a7c6cf8d09353e5e2289a6c9f1f1874b6393270a793e36229987c9f131974b9b8dea9f0f69b42b54f159f5a0afc1628f869c47173c83f4be59faa417c7fb904b1e2a0c7c9114a9f88a24caa384c70917c9285614083988b9f173c54f8b34941f1c3450a40a78d0e283a01bc0a7006d24f6387893c9b7306f46dc4ca3827a328a4f3ce2313cd345632f8d149f07023c9314ebd8e8a3af2742c13d1d093e06338993c814316b4050420f847a083a7bfc69d2f4126462c38990865b1bc41964f798d1661927bbc6f134bd3ade0638eb68eef1ca43bb416d8cf605b2291c0cd0a453dd6390951291930e8c4644a898caa2a227acc3a3073e2bb27abc22906ad26d632e89b49eab1db438f99549ea7142c205424581ce140a11dc23b04893aee3408ebb0939131e03f84c69e9f0cc41978ffe9e974d8c2bb9aa69e93663c65b4f478cb619840bc431384020c4a7a1d42524153cd679a91b89e831fac92680b09e7b123427d4e619cc247847e54f39842a1742794c5ff02f11e8e3d187a50e06539a4aecf2921b91ac632e895c819303243584f35895a3ed2799ce430cad171e72185c70cad3cbe06380cd1e793ca619990229e3b5ed428b4f15a0be3fdc199904e9e1f1154a524f0d8df21c343858a4e8193034c0644f09b3664f741584f07866e0ccc8ac4f03a042400419790169ddf0a74c52442d85ce5cc21bdc42d06f63bbc88a4effa43a229277dc6a50f653be622d84510ad53bde1758ac69deb02fc0ec4ef3a1ea401419990b69de317c4bc581fb24a90f061e090509ddf0b3485c4eed84ea290a07dc0fb33153b9e39987350e6232ba76fc0d12531091e15193aa848b091c1229087049243f276bc67b2fd910b6216837a9dab1144bdc4eaf9d5e418a152d27706ad0a4e14982a50cad3a8e751914a9da31904a554ecd8c7a65626aac5ff0bf23552154c29505513a7e3af9861119a3a7c2f347538d02126a3a8c7510dba1d4a765c1f5043d203e40790f49d8f4224879831f1fb13af61d9950a8557403489f8337217d0a5e15582969d771904c604c5b8d4a676c2ff8c5a9d5f3abc8a1417f804205fa75cc6772fa53a9eb1d85c31d4d3abe1e19182848f09141234a858046611a1a6c3850e210c66c30925503f60d3418c45a18b422a140bc4ead8bfe17e45ab4eab9d56454480e833321ad3aae755900f065e3ff2755c331066e4312597c331066e43220bfc02502fd2cb63219a6a88b3134c2678459083120e6256915e849b2ccc5978adb10722cb2125c0ab00ed09161268245049608ec84c42478476091a754d75100553a9e2d88710847708ecb1e8e6c848f091c12790929d4741a48864e9f87ba105274ec16f0055132606d814509912e7e5cf91ea9d3703440628fba9d33104cbc54e97adde02c274ace9523c610948df4e958856108c8e846b18d623de40628f429d23138c2708b168d6303340638f348d5f1ac431386ae9d1f197438a92b895331d7c34f975115313a1e09e8e869d13188c9998076979b0a0c5e640c98192033c7994e87826e3fd2742c1391f9d39760e292ee97bf19cca14465197c22f7a323c75d0ebe191c3d68e5c8c8f49cc79787610ebe19443238bb517163c9c0f48f630a693a0e232856a9cbb3c5472e85951e5d3a063af87610b1d39fe3cd87ac9cfb18fc32684989ce70a74c1d4e6f808a01047bb4e6d9cda39bc126823f219939be73690b5048643f2736c241049e092c85d4e6b83725822734c24f31b1399e28592189cc7142c1fe43878d421d8c1c38a530e06630a730cfcb095212947d94e5989b615c42cb88a7114a21f496699a30e9d22562b8889533fd395e3ad826f0d16569488845e58bca645272ac66b04d21d5422486971caa228444d890527221b84a034e558dda1b7cb034e5184fe008c20a4e4f886a1412726c50d282667fa725c65f110621a423a99bf0d5139163ac84e3088a1ab446992cd334a0dc2721c1f5043138fe14882a30995000602187ed016a00043dd494186021c844a04e398e3261da71ac5970c1e1662719c025003e09fa5f2cbe50cad389ed0d8577247d388e18083071805380e70185730aee2f2a701cbdd0ade2f526c1cd090ade344a268c4510d42134263dc04b009a) (ReplayFast.packedGroup 6 0x16ac2d68de31f514cae2d885af0ad629bc0d35327800a0f9437f870b0e0a16ac37c8ea69c3b04f40a08e1ca5ab193c31f82b1000a0f942d592d49d833b041e38ea0979b2f347494ed3800a0f9437f870b0e0a16ac37c825b1d4d2f3600285ab1bee39945e68ee29c8f5aec7694e0d83ce0004706449183ce124473a8e31a5323802067c1e71c8e033c6f84e2b800a0f94326863f1c611f767ac8eea8003010400280350f761f740008e2aa63f4be42b5531d8b62096c10c40d98c9e18fcb2b80d89dfb00142d58a1114920fbc5324e759dfa00124eece7513ba3a32153c2a71ca54c16b4e8e529c631de47c3400b900620040054045808a010c718429780c2016c282408b852e022a980c6712bd14b566f18e0702f148ce322863f0da63a9436b4fe1874e0e7c6724f03894e48ca740c2e731650cde35a9a2486633c0c1988336947b3a0496a46258ebe1a6c7f044d18c3642e43128a3d087a13427f0c6731fc2195a970d08320254b7e57e83a916214b66a90879b2a454b562c793010b254b4634e8657096e1b5a893d12706a91b163b199870d8a195a967c021002e007c13c8ab6a597436c7839020a593635c3bd52c7891a5962950c2572f111fd636c87f50dad3bf62108efca22f19ccc805109b0964422262c4c50be1434639795d10e9d42f69248064a0331cd49504501b21a15c480b4337866e433a197d7f7321a405c2808fb085570cbc1559019066643427bed9671c521f5a797cf2f1efa3d127a7cf4f04713e4e34a82d89e2b3c5488b90bd059a3e4a961c07500da13f2845d6c7173d404e321939a9fb73f6c87a831f21153fee2159172865f0aac198832f1ff53d3e0fc9902965f2cbc7a790129e7f50ecc478238806300c40178f3ea5473f6433984852e4a49e2950c73119990ae615c80cb2e0d3ec61b392a09e6b3cd425284a91f6141d606f92a29fa741d421390709947328c7e94b6b96d62dc419e8b68a54712f495144cb817e09fc2654fd3a0b604fc0a08fd2a1a7434c88352bd87ee125a95ccb7d0ae62dd2869cfa50582434a7f3cfe722893b369038ecc8803100473e52b7847e49f26d4da7f1b51419e2b89066a56b011c0208f98a5670b9cc5852a3885e140a950c36317e93f9e7f3831f21394a76299907a9d9b09dc33f8ecd1da2195a799c36317ed091621a824480c71a040314679ab92097433c8f32a52f353c26d8d7ea3e30e8c65d42db8b120b6a8e5d1cb323123ee39f869123e121b668f886d11f54a1696693fa908f1ce42cc9a1711451186397836706020e842308846a503017c02e837518f5215639e8854959b516c5665273a4e634ac2718d74a4e71384a86526d98822c3c19e8bfca4d730f4606833d17f1498e2708e26a4bb21f4403525789c2225221cd87b087223b431599d88f431e849d95253b4ba61ea926c5f3080a23345874e99875a403497f4177a666590c35185890ebe116c32b827904ea290c74c8176a48f0ed4b028703197125ee286856f12f549162b78c9ea46f15bcc864def8e3637ba919c42326b52abe1d88aaea4571c54afe5229b382317a90fc529203548060dd9200a4330124027904882fb16140be521385ee1b42902cdab1ac62f8c6ee5201836e134a8fdc3632b2547e61d3990525024e1a70ac5a50d2238528f8c22507460bfc1af8832845f1d1cc729581082608ba8f0c3a30d225302549c2df04d20a1a0bec17d14b62a4a8e8ccab067a363a8e5c89d122a5fc28dcd3ff1a352f0eadc8bc28b031ce41d085812236243a356d5c30d5a026422099e0a35f67e48885183b4ce0984c30515fb4fa364a082c10507c110b6137839f0859184e69a833d190110463098410a2bb1c543a55151b31e30028a5c75b06021c9c922513da4820e7cc7195e6a2770f7404a51398e36573a6ffc30706c637fa89bd76725b63dfa239c2ff08e544ce3a0822507464ce494e488b86be6a4a354c88b0d5137a63908de8a2570d7c8fc5127b00a0d6a88ec56d07362abe0be9623155d12c632f84b0a237142484851198be60804b8b5115a76e23143358178a21f1364357441188226392848c727212144361c995209d0f3a1c833510b8ac65efa884c4552d81190632086490da1440e92c99a69d0f45241e3910a9d0b3a147438fd29efb3cbc0628f7c942b00bc3e287d3142a5a5202bc1f500ad43fe6f5949f167d39f600283e51cf93ebe039806b0a053a467488fae973f2e7c83d50fd886a51a2878c43530211b1e36386bb2e7d43b632086490da9435e33887809eaf1c043878f56a0db64ccbfc906d078e444a1acc017003602bc13f8358a19b190c32586d4a0c303bcb8e98a0853b39cc14e80212ec90f0683083c120ad382e077971d1c15430606290bf898e5834a965051a30a0f0c8a24eed8ec2116c77690509e77038414986c09e7301fc03e8f3a81a70354069912483ff084c0ff47ed8cf63ce2000c7ed00021eec3f0800329a54136b2380649ef7414c7bd82c1209942eeb1f8d82a17301bccf550b78f7e347a7e0c2c11f8142d6d488b368e3b1c7c38e8721187d147e38c851e8117195c0459a70a1671cbcacc874ca14b1c5c3a64c238bee308a850c50b06ce486284cd093295d4256b938c40a127488ca8e5091860260523c6c75b0f1942360b4855ea113138c7135087aa5e482a842c16931c141e683c91e50b2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c6f140458002193c386804500a2062c1c68f230092002402586ff0e1a1eb473f9401277a1f72028c63f0c8a000406080510daa011402e9319010d01463d98f22808b000479180090182017437f870d1c7a39fc12f93bd30390026060804f009616ac2d696af040629940048a66801f03042d585ad15222a84004c5f71e3d000631f86f90002003c02281a3032e00240a6877c8013003c0228051001210c2028c00f0342033a022c00f032e003c02281a1023d0116022800f000218fc37c970903461df402a9680808b003c0cb8051001e011408fc1a31d26193c31f82b31799014602280cf00aa0142067c70d0df21c2c00086ff001e062cc7381be80a318fc00781a30b5616b430d86450dae002476e40458342003e00086ff0c8a003c0228051240e39c40cd8567033a061c0aa96b1019e36e43d386511dc1033e9039a1e80a3011400780cf023e06740c381552d263b94161805082ab2394aae85fd013e36e4b518a62823f033c022800f00021bfc385870d0df2047c73e818731ce15aa022c0450c9e18fc06782b304760114327863f019e0acc00785ab0b626a6c0aa80552c2e0a0a0aac0450e1a193c31f80cf056616c42d59a9b0b5a186c00780010dfe1c2c37c9233030e639c1a240cf8336003a022c19d001f18fc37c80cf008a003c3be8001029b14e46ab40519cfa0b12007c001019e0a9c02285b10b5e069c537800f00a20b0c73e932a80a3191437f879f176a3cb2022c64d00021c2cc9180cf053601140a685ad0b62593c02885391c55014600280351cb63cc4746821103ce38742148803154d011602280cf054e1bfc38681911cca17f41b798eb06b50116067829b054e001414080450376014429c8f7d336a396c7988e2903ce387421489dc80a3481c32680010e16648c00283e50c7e3e1a022d2070502033c14d82a700021bfc326870b0e1a1c142d686f92cf6648c2fe815531d659fc9c9930500a201142b593d908ca3c0494c84911be10a9e06780010dfe1c2c386863f0df206940c798e7054e100426b86cf091a1df42b544d7819e000415380e12d0252dc17844018b5616c4a9b814d26365ac43eb8ee2854f1c3437c870b00021bfc0c798e7019e16ac2d89537034a193c90388bb0ad5002e00587c4829b373c08f9680819f193c31f8553019e0534159823b9b0e2f320a6c0cf2d72033c00086ff0e16193c38686f9031e639c0a685bd1b0d0536327863f019e0abc3228553029a1b5424680e3000216b4b3f8f41258d0536327863f019e0abc00086450c9a05347b0848d1e7a10bc3f584d6829b0004a109680819f033c2d5855324ee3a2c993861d034a064432680010e16648c0a687790f6615aca5b84651fb20a9c2008f010fb6394c70085231c81033e0a687790f5a033c30e81a503221934000870b324619142a987b3000a0f9437f85ab0b420e64b0c92eb0b5a16c411c82650c7e191436a80010dfe1c2c38687050b561be42b5985521064fb452781491d81033e30e81a50c9a000438599230c7e154c0a687790f6600141f286ff0c9e1c142d586f905020ac475392770476033c2b594b708ca3f6415384011e021f6c718461d834a18fc2a98001029a1de43278ed305621eb432283992c320dba2ded207263d154e2a9967b2d71154e0a680550002193438599231c550536772814d034a1874b29414d80020534326870b1d4a68fc12e9923034a0d16327863f0562191437f879f1e5a38a470392b8829b3cb478985951cb50006000814d068a14e636782c3240e15a499443458a663c8a0a6c14d0a663b72162c00507ca16ac99c8aab2cde3aca0a6c0010c8a18fc0a692070ef216f479185390da23e3a0a6c001029a097e0d1829b034a06440dd870d0dfe097c72f87b31cfe1eb4a0d99b506a614cc00283e50c9a18fc7c385870fb9097e322863f1c3d06ee2d585ad1b9e553a0a6c191034a00040d185fd04be1bfc322870d0e0a18fcb3d836f31d63c341ad8e7f0da25a12000c53300023b7206cce7f1c8e3922029c263029900060d185330c9e16ac31f85b101b200040c3819b056606ec10f8bcd0b5616b4b8a9a3b0c41000606c96b90aa60364b3d82c500a6481c98e856906de5544b3f84fd2e9a1284000818f1799000673a93050002391c729400186520d141a180511d1600047068e08858b03642a992071e4659ec2b4863f0c8a1b5498e85ad0b623554b3887eb300a3bac70b82cd058a39da2a9cf231cfe3a8472940d99e46154c71e80531cea06940ce80cf260a06443bc8005006a193c38685ab1cfe0e3c961856b08ca036476c92771cda1f6c3e287d32ff237e2961c7ad1cfe1bfc385947b324e3b6496193269db3193c31f8ed89d433a841e28eea9c7b1de4322863f0daa1eca6fccdf92d4e38f22a9cf230ef2193c31f80551c56154c0d2966d1db30ac472fc64f0e1a39fc72f4e93acae5ae26aac63f0c8a1b546aa4e6584be1bfc385870d0e0a1be4aa4952b149d387e3688f7c8c3b3b4c96a45bd80e616f430e4d579c923b642ca8ee09aab39f400283e50b5616b455593391dc635546ab4df784be0532141d6ab1cfa00141f28e931c3e39946fb8aab05063aca0dfce7d0ad506ee37f8705037e06ec7865339800a39942dc8ee2810f5adc026804b0b565a4cb588987134a021c7714fa98d9e0bca6f1c00507ca) (ReplayFast.packedGroup 6 0x1514cbc808501ea62ecb5440358e321ccc284833d2a9a66ac01a88ed11d623d4966888110f61efccbc99d5295e05ec2cb80ed07a62c743ac85470a8a0c24d424b1d8d4a354c58e82b3063a162403c4bab99c228644858d4e96db0e5458dc7b1249108bec72804f045d02762be86a5013a1e14423c7b10a660e548c8457d813a0ddc1d3838b0e7215f458d85670aee1e2c488890f122a223c96687bf0b32165c0f388471a6e14349868b6d08465552423c09d07160e9c2be8b1b0aee1ce43c589150f7e16640f38597121e4b34488887d111e159c1bb8509295e05ec2118b6d108e641c58e4b6d8aee151c60888d701ea13ac22793b110e92c6e1ca86710e721e0c37d86fd0e2664c42bb878b122221f44308b1b241a307a58dc7390aee1e2c48888630a1a51fc731851d03c65462430d20d183515f61bb8a191216353c39c857d0f1624543df890f259a2444447850d0a8e30442a28d3d089e51fca57817b0b2e079c07a842302be13ac43087fc813b027458d43139222223c2bb8739295e1424431890f0eae168c39188e1060e424a04ec3a70716027460e8c250e724ab4488887d1226205c5d58c230be617fc6109649254e0c4c5b64c23b10e306a60ec09d07160e9c2bb94dd1222223ccc78bf10ce21ce460d8db9295e65946118c210e52301691198d29757663c39c85671836307c38c8175110e224c696409d87161ce404e4b1b87161ce4c90891110fa482c6024a3782b2398a508c7150e5e629a309c35f0e425b6c1e4862728e621221c5cc1d0c2635245088d4b1bc62c6cc858bab244e24243e08a3707161a6c6958e009423184c6f18c1d0c2635245088b1b07221c8499f92fd07363204c05869525c6351cb6d89110cea0b7441398d12f5d28463098d49183a2eacd2892268c27307450886131a9528461b38a1112d233644858d431cce34d26a2c50b159b15cc56646138c260e2e6a3868b05ce37cc7038e091bf249246f88d451902196c38b85ff071538267038df31a8e35243d997a519020e8cc058c1c9c0f37cc6a3868b05ce0e546a487b30cba1c54358876d24e6242435187c11c0353a48fd8c809be737cc6a34df99a562c6a309c7a90c26606458d461399020e8c3098c8106c61ea41b79159076a2c6a6f8c3952f49378e6f88cd89a57378c6f88cd91322350c6a4990b183a2eac1b388cf12121f046fc856d0b1239546954df9b28e63cc6404de38f52351c6f18df399b2236c60e4de38f5226446f14df19a920e7c4218c1c9bc70c7469a4dcf876238826dcc72f34b253726c3c6990c1a67c26afc69521a1355e44e93fa8c77168c2ff863a9a5b15bc28694af24461472159d29709c61384696424b9fee19d413b83912f620acc12e824a9aab0d9c8684777a97a08043bb4d0382ce647a5e6cec9083109e613c9068890f121c23d843097431c54aff4ab7b5022ce249ec6691279190621f86411ec52aae34e84d2954f0e74c6344598d3a1162551cc291ab65e9c5d84a998812002254bc2770722506c0c799528c27184c66c4a6598fe4f8c64e4a638cea1242527cb0711962bca51ec1bf31d9010608480410859283e3508f7893bb690c6c7493da27a23f2423cd433172320a401d8990322626a3eec33d15a91f6e39a94ee8faf0b9cc57471187422a8a386ccd7119631fa385c33d17e11c26581833d15dd1c1639487470b911bfe87e93fe8df3461c90f918e8ddf2c4cd468b408d8f0b9c6ea400180024b3a19bc001066d189600086248d8b000451e46c180021b1235fc00125a119e60008678899700042654177800205da35bc0011e750d6600083588caf0004776464f80021b1a149c0010525193600086b68117000404541018002040224dc0010935040e00081028c8b000438442478002091a2e3c0010b8d18fe000930e85530004154463380022a6230ec0011c7d17f600086c08b7b00046f9434180020d022d8c0011a0516be0008ab68b5b000495745ab8002496a2d0c0012e9115fe00096ec820f0004083457b800258922a9c00129c5120e00084828a73000493740fd800203f226bc00124f51246000925e88bf000493344318002195a214c0010e2110062bf91ca870f4744680434d800257ea1a2c6430c961b42196c0010ebe1e541a642c5804600a422f8a42854f18cc377429bad5a21fa141cca5206633ea12fc3671e6508ee93a8f3e843701b48c142118d2a3a62101c69523f107de88184ce808b1d8402241c387264b62094c0c5025100163458004837f19d450741bb8e0224f20b6c72f2031055638a900e829b11ec878411f8dd20cb206ec6fd03ed03663718f76819f197c72240c1809a2e8204bd631070d021e27880dc80ab1d8c35f40518e46357a022c56502d9003e0f18ea2801315ec7264005873e4a1a000c5331e32000403080092b2e00240f18001009e012c0028f230ad23bf400781c30f52211c04b400580020024060805f0c9e16ac31f85b11e46066c0ce800505860acc10d8bcc800b0024385800507ca061c0cd8f230002193431f84990ad6158448c85870f59003e0608f1f152e003a004c00100ba018429e80092cba3c8a004c00100ba018429e80451e460b0c00080511e4603640044051808a0004060805f034a4c9c02882c30182002400283e50c9e16ac31f82b10b4239fc750405180020134060805f264e)) (q (ReplayFast.packedGroup 6 0x287622e856f1a1d26d64da96050e060ed4764858908a20b6c2778f7f0ce64b6c0b39a6d071126d64c8856b32160ed42c486a31d922644b2180b733ba340a05bc36f136a643405b897f8ade097a05bd1a921d625fc1668fc5016e0bc4a5b91e4936b43248aa82cd057e3e7c87d80b705e252dc8b7497fa35243ac15f9134890b4b6c2428a9e9233197c27191af2dbd10b6094842c9177483438d873311da23842df830118f1195e29991708b571a6c2d540018cea1d8400086569117116c0b48585148520e63d980788f431614be04183a0de060c7b247898aca5b12356c50b088a50b2324d48b2f7610d405795912c9625fc031422d874e08b230fc8632a39131e1ca87b289530e5c88041218d0e1984175826b0f12048446886ac89370bac22bc2f32b3909e61b38c0c8153115c00f82790152126a238c61b1d5a479a234c75d0ce216ba22fcbe92b390fdeb578fc28673070448c431785f25672153d65f0d3a5962120d27f034d077e63d89268327037c0ef9075097a19cc0c940c78272031c19483b7049a5c1c3f784a10481093609c955284831fe42c5853f098d0856b8896fb00f611a42389345013507ce2fe866f2ed104d609a8fa122d6129c8b14135826a3e642528f9a826b12a441c412ba3e61d8c52382930d460efa010c135072247cc0b383170b5a58c453a824d0042187cb729190804304d40108277072247cc0b382430d020c5c22f80af14ea16b4324963125f6093473c81b1090211f42b4844107365d640ac88bb03e60854120812b0b9e0ce45708b3916aa2cac5a98b4f0e4e1a4c15343398a922274483817516ce527c5a1412b82564d949b7990f066f45c42ca916684834bec73c80af072206c42b48167048604ac232828104821eb49b292ee848339bc7ea8f4520e6413c83b905f084e090409f8336849b0e4409a83170b5a008413b91f302ce090c340845f0c924bec057824d08fa06c4ad183f7268109361c88135062e16b413b91f302ce1a0432488bb042a4bec057824d03623e3403992b0849b0ce41c8813523e6059c13b88bb03e629d418b85ad02b258c410a8569030e1e8412685ad11161644711488ba6ca643c82f424d87364bec1c8861f0f5a4d941268b2720ce2ce23d0c391026a47cc0b38187062e15a453a888b0b5a1e8219cc39114ea04d418b85ad004209dc8f9816704861a0422f8649015e078c0d8847d067226d43d0d421173e1e842c849b5815e078c1c881b10ad2222e3d687a1a6ca0dba19cc1e3015e0e4409a91f302ce4bec13b831714ea16b432481b10ad258c41cd8159117607cc10a8a1d0c3e1eb49b282dd049a2d045798add17ce2cea126c24d15fe2ccc5748b5316b60d7c17f85710b46405486583390f41093616e888b0d96643cc30824d136a3ac45a78571229126d657c99c515f5222e4da888b1bc62bf24dacae115ce26d456d488b91160d7cd678b58943b0e4409a83170b5a008413b91f302ce090c340845f0c92078c05781b108fa078c78786bb8a662e7a324c39123e64bec13b88bb042a02bc121818b022e5b44c0380730926592c1fbc6cf23d10cde74d9298862f19241c8813523e6059c97d827711760854014825914ea02bc18b9465092e061cb6783ff30360fdcb1a833687ef1a6c17c43378b220be435c8b9e862f4bec1c882771176096407486bb05f104d609a8243862e05aca0d4135815e0e4413b956315124a9445d92fb04b21a04121921728360e6c37e830f07ee1a6c35c8a1d285634341b781a7026a5a44bfb9174848702bc1c882772ac62a2495288bb25f609643408242865f4504601424382d605bc1fb802b0d764af209ac391151202bc13b9563254a22ec97d825914ea1a0423282810ec663b493a86fd062e0fdc2d086bb0d3250ac35c8337092e3fdc93c813506de1cbc74a832f230245948b68f5d219e090c0238ede87ef2a243ef82f9022e0394b1481a707ee3a72354c68b0bf21aa4c544e01b3ca4c0251bc39b146d20ce11282df04d220ca38ec6690e3a2312405ca2114be2a1c4058a9c8d6b1ad41494df98a5240b26f9c2eb1e5137c619e8b268aaf1a8cc1485571a39378e32e8af715e22bcc2b89948887b415421e85fb885e23321e5c92106d60f2a203c4070bf622fa6a5c72f35563526a418c74850f19aca039799050d351e91588ce9a871a6cb0c48c7876a231a414d7a7105225b21c2c76304ee10c41c2924b27ba44ec2f84d2ba836485490b4cd98b265dca611d605076a1c0c1ca97e68eef1984175881711061dda60ec60d20b20944b8b4897975e2e04cf78b94806b165c45488a511064b347099110800f0e2c2998567013a00d46a08d370e6615bc003877924ae34a444b918e800f159c8f58c1d1a724924b6b81a3033a06948228ff120f6001c7b84c1db39234a444bc589163100d63528567013a0e2c01a856d0ade354c1f9c31d00f100d61c586a50ace027401a83f31aa6320c18e94c9112e336a1f9c7190e66142460e888d111e21ec9668881114e23ac2a3854532f2269c2cc8597241a12cc490844d01de044c27383f2983b2c7445288ed18392c7639994af0eb21c6428492cd11022c742a28d2d060218d44704c1d8b2e139c2cc81e50e6652bcb1687590e32142490699ad100e34b4911887f20124bdc31a844d0a8e1f3c07a811e963b142496688810a8e) (q (ReplayFast.packedGroup 6 0x2c3c18e8bc283671a9416d81778ad20214299964306c60dbc8b740898f3e1bd49f24085ac86021416d808917fe308c63b96df107a21f49068cb08113022404282db0b12590c091807902ee06cc18e8321193906ce18e8c7e82ef0c7464f41238ace4212049d5872695022604282db011206cc17981770a6615a4beb85892c860dbc351867d0ebe1144218807903921dcc26386450126622c719851708521e540fe81f52486486c2e592db00e217cc54f811709b2048c1738fdb0d5e0e7c46a8b0f24ba31b20fec27f2fd659420e4c5330f06591c37a92eb012506ce2b485891512521c1cb80af25b61bd4c0b96e1037a07240d64177810a0b6cb21836f0d4619f43af845108620224cee8cc917fe3b9c2b4817732162a241cb8c7725b6435411c417786ce0bcc5c782df25c9024e0498c7111b62fe2049c2f306de024c12f83670ade4acc89740938c3643e46f991728113021416d86a30b12268c10d96430cfa02240bb836f012614cc0d982e721f225fcc8641b38a660e5c8c740938a6632ecd0e8cb08113590c2c4808505b63b241da853303660e6c351867d0ebe1144218846509420bcc13f80b9012602249e0910b09b207f465d8cb1171e0b7ca9a41fd8a6607f45c38b8905ce54d20fec66105d614cc345911111a2206c2ef95751ea106ce04282db0b12519c351867d0ebe11442188029004a07f429997d70ad2145c92a87732319048e5ff926d17ea2da438c92be810b02142c4964302460a1c14987a9136a06ca149d3c308a21a8c3af9a0127760984a958293226d0a1eb218589050e0ae437a993b0f52380435187a507360ed4299870134220e5c0d282c7057e31ba163cf71057e2fdc80e8b86857f0dbc8ba923723d50ae614382b90e026844299856b23d10ae6b2189b5010a31e41cf87010f2a6844299856b23410a1e0918589010a590c35192eb2c9a06ced4181b284733524b6f41b398f2329c60097d930ce5b7a091d6430d461d0c09181b30cde18342f4983f0bd506ceb21858928ce1ea40428ec9076a33142d18c790eb6329c659850911763002091c58928ce1ea4b2180851d924f0c7bf81c9080a32cc091888f2aaa5dcc65e41238b12519c3d480852c863b241da8c79107a5b7c60040858eca0212069c48f11da483205bc56f2aaa235c2cb840508821364d2a4085ac8602144da8c6d073e02dc65086632f2e2fd205bc2db0cde0214b218589136a31b41cf8c9d0a661ccc05b80d30f2a06cc2b7812314ca47948c7860d09aa1bdc2778f7f25463e5a0d9c71518da0e7c13789c5193e378c5c2866b050e4cbcbcb81591a05048e64e85330ade29948f2918f09de12147cb40d3ac86162464e8533143a49148d140b7810a590c2c482db193a1ccc2998715136a31b413789c5345e47ac37a856f050e327c6f18b84810b0b6c31485b30d76162439586630e3e26d4b2186a30ebe14cca7d89051206241c9c0882110c61efc25780850e86420405b80d30b3e1664091845b08a2607c77c91b307de320c2b78c8082470e6c2d986a5094269542699639016606f40e481cf20e23f4c7fa903507de03d40d980d709d621e43f881232d5254720d9d05305a61b2cc7e40d38b661a9425081e320f23be4d2a84d301a658e40e481cf0b2a03548159043236a09341f683ef1f961fca069c5b334aa134cb1c81c9039e46c481f902507da0fbc021824d02721fbc3f987d309fe3da406986730cea1faa069c4310116429c2dc91d70d964a840699125256e437a05bc7430b12590c3af84d90d921b0c2cf9059119a078c20984b5097a19340fc978900e218fc0ec81070c65021631485b30d76198c16d94fb120e1efc481887d10c6590c299808509b21b3c277962b0b3e06cc8d9912d07de0f1cc408c80810b18a4331858929f6241c3df890310c62414b2185330eaa021483c81b30b120b6c29980b683671c7c2b59a110a0e14641f799c5190d02de83c84510ce61214d369540810b162416d81e30b3e16640428187033644dc2b595670d661c040de9830810b590c2c48533094202140da81b9037a410481484591f7a027c15c40858b1214cc2d191a1010a2aac7de844105960b444504085ac86162429991a12016168c0d984c9208240a40428d0d016e098412b912d057e4392042c0f500ea027c11b916f21ca27ec16382cf0fde22843fc8543010a058205bc5890a6646849a3900b2c86343405b8fe9225a2f3415f80290472439205bd25105da02da35dda2f0e021624a3382db0a6647a4d08856b226e13bc0cd86ba8c5326d4b2186291d6a21f45f7920d18dd378e0b48000850f0b7c6a39119050d18a6b21949f11fa4904b6f8bfb2c8626d416d8629293e23f492096df31220564681826f073e0de437486f1120621f4431866f1c71340e37d956724d52876d098ec48c5309bc38f839f10861dac47e924106f21ba438f876b1206223c43196431a5a2fda16dc58933c620e44da96431b520b6c41c89b50b12590c50e8d030c5232c46d1d9cd293d18a638f839b0a1218a4664949f0e7a210c47e8be7248215bcc488cbb02b21eccc144d03994a368c4cd835f18852f9e38f949f1206218ca8e888f1657488ca574a1d9a0a28743d99334948f114452348398b1220e210dc21b05f12c9e340827508612a260578ed494eb0124027900b302e0a5a523c6810861) (ReplayFast.packedGroup 6 0x1ea414980b1038321bc2b3858e816307f414987a908e2006402e811707760f7c1cd80610a7a07040e681ab034e15a4058804d0092434a058c01d00c207f41fd805b002e02c402f805d06ea006408b853d0f521b2c7398eef1fce26a44dc898f13324c8c4d2447187361ea4338856d00ba016c026801900360074025805f00c21de43b98397022e08641ba886f038207340d48e97262e162c22a9a39092a1c3c380970d06ae17cc26a8a5f13d626646a5896683fb0a4c0fe87b109965abc02e805b00be01847449333003a0fec9ff84850ace161c2384485890a0c745068321149113566dc8a03067a277a242c05d00b6017c0308a7d149621ac50941fd8f6219f42b484cb26665abc242805f00b601847c680af05f607f2265c05d00b6017c03087b126663a24550853d099615a41ba8bad1359132e50c801d00c229541fd942f27fe2a42257c567095d12f62c38950895f161443744858036017c3948484891f48745134485ac925fba22cc36706c6261a214c04f0092453c2538f9488271c5438c8a568527012402784cf085224d4024804f099e10a41498a410826017402580611456116423489e3090a28c4beb81690a6a28248ea8fbf208640ac27290be890b143424281592cd6227c44e92f72676241c451848f2fe6078c2cc448f873647fa242d623076e25544e04469803201241da816731361f6222cca410ade28c40b48991144e588c4f183b7154e2702214c4130526121421484690aea11642d28a6114e65f5c4c88a49071627bc38f866934f64fca214c04f009224ec2ba8428890b15c42344429ad5e5ca2209c293082611a42bc84848827012402784cf148229145138049009628aca3a89971462078ca8b89348527012402784cf009a104c21487a9148a121424786cb052612bc25e90e105823eda25ec48500ba012402f84a713720dd41b38fa0895f012402784cf148a121402e805f13720dd41b39162891f012402784cf148a1214338804d0036017c2d48aad091e17dc54e87290b9612bc8dd84db33862882257c04d009217647c284a721c1123e0278049239a3f2425391de8853012402784cf00ba016c025805f00c210a45228a3926663a2451a85f9091e5abc5158df92389123e024804f099e28e49998a350bf2017402d805f00c23a244ca837506ce45f2242c57514f110a63d8842908d30174030804f009214f4b94442980ba016c02f80611d1215d422c8a6b09c217e42144459a666299a214c04f009246f42568fb888271e14024804f099e104c3d88a2700ba013c02680610a7a1cbc38c8a2b0aee439c8e1961b13820f7c51a93210bb257aa209c04f00ba018429e80490af25ca2149c04f00920a4c89043df809e013434c976a862f1a9402d805f05ce0c5a19fc567321e34c2169cb550ace2d9a168c6692e7a53ea165c68925110b1e2b8939085573cd48e442939f22129c894428785e66024ace41b3836626d40bb8589010a590c351879f0e02684411d836305560a4c14342ab961e341c68882250ade43ba149d3ad133621046e08d571ba10a1e6ae899b19c508ee38a94ac8367162405c83971c0105de05c80af0b123dfcbb3875f01721a8c2288b272c8613bc11d963925b603763069860817302142c486a30ebe03742288177278613bc2d082870f5226d47c180b907320d8c0d981bd24020aaa0d9d1492286165482b40b981ba05dc2c493c301721d7c35189a31efe19cc14387a9136a132c014964326ae027c0d98fd8850f05dc06e858928ce0a4a0d9cbcd21520cfa0bbc2db02ee03760428589058e03741658363050e06cc1688ec907360ed46828ce10792048c42492851a1d0b461658287058e06cc06e808518462c3c5d1826911f6304a165c2870b120b1c0d980852c861a8c3d494670f4a0ed41b18b0f2b3a4944c1e981d044a433a143c28701090b1e042827f050f0e7418381b306c60f24424883b1f9d09fe4da80852c860a1c13f42b987924bc490742878e2a534447687bd119e483c44b427f8b1226d40428ce3174a0a1cb708ec90e022c3cd08866d27a209fa143c9b519c62e94143839b0f2a0ae4a0689b5010a0d8c39a82c7161e1a448f08833103e1b8ca5d42c7936a0b6c6718085342233f42e485072a9a0fbc68c42b9936a338c5d282870f2a0b6c336808527a2344422288c9161e341c67193fb0ade2264cbd8cfc850f19b40428589136a0d8c39a86a30f3e519c3d28701161e0e6c34888330dd6684413fc8c9088a34420d9c2df04fe06cc4da8085050e2e54907890310fa66ac5cc428784fe67bc042427f85be06cc4da8085174a0cf45e341c9803a008c013802904fe11a20d9c1b30f521624b2686f50ce21dec70096430246067429981c906de4f2c2b7990d22e907261b7825f22e906ce16d80dd010a308c16f8ba3067a2f12073c7431de1037635282db058e0374179853303660b9c00384e32249037635281c903660ae406f85890d4a0b6cb2181b303920ae4073806f149a3b241da87430ebe0a1c85c87290cee18fc0ec810702463c7406e8428858f1a94179853303f90a1e2c486a505b6590c0d981c928ce0ae403687430a661a8c3af85eb119a5e2425a85e70eea0a1a15cc50507be17ea0e4c53303920a1e35282f303fb0b9c89641c98d4a0b6c0d98589010a048c611800700f2138c32f86a50d52)))) (q (q (ReplayFast.packedGroup 6 0x4e01f80b100260c5c0408a3881472a9411289da802702c401f80cb0026013c02483f7041e4ccc0518aa113ee252c1db813b14d5028e27080a2827722f44eb40cb8276032c02c801302fe070402e804d0096017c0f7836d05ce3bca0e0d333128604ec0658013009a52ca0bfc13b0196004c999804d29662a8209dc3b5062e252a065c059062e275a02cc74507660a4a009c04d00960e6c02c80130746275c3a2898c80270e6c999805f00c2188c94083a326660134024801313a5020680585891295004e2fc801280b30e7c18b89f6807f02c409d817f007e0164040846501964e2c9798745038215b40fb8583060d07de4e083a913c507069c5870300be4ccc030869b0fea53b47fe40cb80ba016c027804900be01840e0869d103a032c0f783a72de907be02d805f267e0bc2065c049009e0704cd3845b075a032c50186951bfa27ba065c1c1201615b41d08214810301640bf8081019607061d38a4481974c5c1d38a20810305fc09d80b100ba018497980cb141202042b2853b23d1032e98b85891261020609d80b127161d14999803f0eaa05fc5048a35145628c44e093090b4a14342f98a1713290166058813b00ba018429d91a6807f05fc09d86a501620174027804d007e006400e8049009601841fb81f70ce207040ef8117277e0ffc7eb83712042467c86d91991fda428c8c980cb084603b409b81ef047a0f4c3e580590f8a3c0c3db885308ce0fbc2368081081a484454e437183ee07041d3840683ef0dc45208049009e07dc1b989db18f65c0c8d34373809a436c025902100ba017c19483731e0d101e02e805b00be01841d1839f13be280cc8396f486e30e8c1d38abb080e2542107d19f094e46620e0c67103be017c03093330c421c1a09dc0b10276013c024856d1cc2133c02e804f0096018429e902f238e14a4515413b8162017c030813b041e07041b8933302fe2904338870703be1882203d81913b50dc60bf8a4485932c3c11289bc838304ec10782c9009202c4522804f1cc2162c38a805d00c214ec8f4856503810b2610780b105920dc42c396af23d50dc649a933300ba013c02480611cc2161c29d893b13b2250a164c0b1041e0dc41648a310e2a24d4c0c83b5138267cc4f142c98162083c02f933300920fdc02e804f0592013c024858d1cc10dc649d804f009228ac99983f700ba017c164d81906e613541b18494841f04ec058804f0092402c98b99a708b6083c16483078b121212164d31714422a1c10ad3e314f1083e024804f334e116c0fb900b125217cc98b805f00c2083c0ef880b26661882107cabb0b12254209dc0b102760e6c024804f03ee17cc10794dd0e5e104caf5420f8092013ccd3845b03ee4c5c34e89290f0a013402f806103be18841ef85f10e5e1bd43be839508e104ee1cd80b1027605fc513899529ba243c966820f21ae0e5437989e2841f15a42b38a09253628c20bfc0b100c2017402483f7009e05fc253853d238d077e00d801d249250d439483970ad2604a0bfc05d00c2568209dc0b100920fdc1cd804d0096017c03081df25ea244c488890f118221f418384bd02762a540bf84a7204e438c19989db07be18842728aa482ff013c026804b12ba239c4ed83df154904ee39787bd01620e6c09d848f0d261d5c02483f7009e01342d48a8b0b46198c10791bf21c612ac0bf420f80920fdc027804d094e128c86e817f85920dc209dc71511821d5c058804907ee013c026803f0096017c03085d3080e23e4310817f0276139448d84cb0a2e46fc0658e690f8e1f543f08809222a02c402483f7009e46fc065804d21ba1b642d2801b0502083c7079537042a3d9a28bc4a70bb2438a265c4cb117d13962fb88e70997129c8f144bd87364bd4488887d0d260e6c39784bd0e2a42cc2f986d905ba386225ec04f009a2a54852941d0be616a4552430781620c1c26584130979132e1b389b0860f02c4ae983070e2a12f41b389a8897b1a4c02483f700ba013c85984950be64c6436c448f8be64572183c39b25ea244443e80b1091e0c1a24ad16d094e4592247c04f009a17ccb578fa6860f1cdc8ae41df87362904a6e872f1222243c43e87bd276e28cc0ef8c751329077eae98a35121e1ef45208715009e01342f993f3200628242b28a31091e2902058c0b10eca077c3d64293861e4ef20efc293060e161c02780491312077a214c73d15310c1e14980b1092a077c3cd84cb18f64ccc2b6804d00961c5426a8eab06c60c1c99f84bd32522592183cc7b09aa3b9c2148307161e27c44f78a9913c5135677389c71382274c54c89c888531c543aa804d00960d8c755842913c628c4cf98a2a885310a41ce8b0f13e214c44f741df8f36077c265c05d00be0dd20efc935009a012c0ef83631d5612f61d18428892b02c43b287b3052615b42c49317090b24ec0fec93127c624fa0e0ca4528862882058c29301621eb49998aa50e6212f454189510b1229cc54c8a4081630a4c0fe80b1250207021d6ca87075a27c20e0c7a9038220143d4856d08b111c623888cb140627ac4f8940913c111c64ef89c5139250244df41c18382013c024858f0b165fa432a99a68383159ca4240b1852607f43d4856d073602c422c99070381116622c8a5f1332271438d961a88b311c4397878b122221f422c99ac88e310dc4ef40b183fa) (q (ReplayFast.packedGroup 6 0x640258567022e06ac0d48397125e5dcc66c947b0ada4c5c3878701046a0d5c1cd835d003a3862027c0130092013c4a140498102004c02780490196005cc838b0f135203b618082108197005c2bb8a66816b48fc3c34049802e006c024804b016a075c0ec839b0ada049c48a87bf0092006c02581d90ada667400940b58102641c94083390736078c00b868d0102004c26c805b00c2032c27e971b016a15cca9240cb8102005c09180b5002e15cc00984d92a4902d64cf846113e1020600980810196013c55280ed016a005a076c08112a102d639b89b13242243c41d96df13fe0ec4940404f80b6013c02680612ed60f7c05a40cb810226c400b89db06be0e9438d8d5e818b053432640b58d42140a058c72f12dd020604092810736005c70d8e2c8103005c1d3805f00ba0dd400b87850f5a013c0268081130e1cbc38a83632f0254ec86791650e9a26b42f985d90b5226a2040c0170e421dac481887d0e5e482a03dc0c7205d01663678e86803b0b9c16f89788037006c2b6801700b2692c990801d02d205643c2801309b2013c026858b097e165c45292cd340e18c42a48a7f2ed6272202cc01b0ada004c26c923e803b006c00b87850b1e15b40ac801702e624ac1d0801d2676245ca6e401da81e249200dc05d00b6006c0f18181030e007402c81b503d9016602780490096060c7f591a9203e465c7d5807b018a03b409b8529095a527405a401d874e005a00dc017074e006c00b8785003a24fc0b98081077a0162040c01300b601842b2855509fa486414b4059809e012c8d4901f232e14a449d401d8036056400b8e63126d006e0ac80172fe605a40b3839b003a27c400d89ee803b5fcc1cd816902b2005c02e804f0096018400e81910a7a016437c8a6080b3398c1fe850d14910076bf9839b00b24cec48b80170026020496e8a7f014668d48f7801d1501028e2bb8a60810315cc99d891710822274a50405986fa005a00dc73911bd005e02c80170026006c55687b1003b013c02686c90b51006e02c80170026017402487ad0f621b3c364935f00361a4400e8a9d0bee17747e09130803b007403093ff25260fea00dc01b00be260c0408a9d04324a9a040c7310bee56ac4dc4059802e0164040875f0026016c024805f00c214142818a7508ca1284351879b0b120be41ac894b12560b9c1cf8f4d2aea3e2a040d3330f52020405180b1328e032c999808509a9032e1b180cb13fe266c55240cb80be01741ba804d0e2a4a4416489ef13e215bc86540b18102004c051805f00ba0dd436793330f36162494084d5009201341b183a3101d02063d49333010225444a1892b124a24fc49d87152a0e1cc4180897a8103017c02e83750026016c027804d0092012c030898909fa159422a80810e8a0d5c63d870f0f361562040c7a90101028e009805b009e012403089892fae13f202cc01700b24ccc02e804f009a012c02f80b10f520db40658aa513b626c405197d905fe3fe486183a30e3639ec417852514e5032e05880130d9e016c027804900c2032c97d990b09fa262449d893f0ade07f2065c05901621ea41bb801300b6018406584fd04fe05fa065c0b1002613bc065856d08d224d42ba893a8197016406581e3027605fe4938925321e6a5c48e413b8092012c0b394008197004c05884ef00b21b3c99984d90276032c0bf895e8277017402d804d00920184beb853b03da3dea065c13b05fe032c0bfc66b11fd04ee4cf89951caa256a065c96b12e625941b191328163017c02d801300c2141428186a30b5a0bd453a85890f36016402e805b03da017c1b680610a7641b2040c951124e67bc495403f8cca1ab200bc03f00b6004c030808109fa005c2b292c72666136402e853d0162032c5248895144d032e02d801300c213f4232804907ee1364b0195751ee102c60278a7f14c227645184081a666017c0308081036602c431096af009e01347d389428163004c04084ef009e01244c480170cde077c2b54081809e01244c480172666004c02e805b00be01842828a750ad215b4b578e890102004c26c80b114fe294477f85968163013c0268fa681035abc027804d1f4e2a9201fc017137200fc54380811576004c26c87210162032c556813b156a19744c28a5e827700fc0408013150e136452f856b09de580c52240cb809e0134065860d0b51032e00984d9156a4a2c53c89070ade4f9a058c03f150e020455d801309b20174027804d0092017c54e8663276e241447e888325ee3a0c5108a5f3212291498b8ab529722ab435084d10bd9020601f8a8700261364040856914420a5c52f84450ce2077c54e943f14f1020600d805f2ef650d44c1821913722a7410590b0807f00fc55d8567002d00fe0098081007e13bc51080b10ada136452f9441286d00fe009805b00c200fa058c08108b6004c02d8061243200fe01f85048103004c02d806109fa00fe2b28017ad5e47a2009c0b1007e004c18b808115622ad40278049002e24a480584af03be15b45408a5515225abc8f4940b0ad215f200bc0811562013c00c80170036007402492351cc2162c00d805f0ace5deca1a96af12f226b410c89631521020655a8019002e006c00e8081246a24045408a6b2576243c48a87bd0f7e347c50c948b12f2541452a4081a0162ad45358739129616145409a0314a9) (ReplayFast.packedGroup 6 0x4be4826959122450eb618b82e70d4a0bcc2998569225903f607e811687531a941b8439386ce30221bac1452b3d016e02d8adc86e30b9c22b436d90961ca4bb841218ad204821b0c8b516750c5e0d986a502460b9c18b82f30db50c5e1ac8cd7062e34fc1c982770cfe048c6a083a703660d84acd8d3886c30d6466b812303660c5c69f86a516d90d6609183591a810c5e0d981231a820e9c5084123862e06cc69a85330d4a1ecc1b68b1906c231fc1b183712ce245c42b78575052e048c694437186c231fc1b1836d0a660e8c8a9436d86de0d860d986a51a6a14cc58c96431a5213ec270857523aa161c92b8296862f2c640d985330d4a01e42c48d2909f627320d9c3611a7634f418b869b03662c64c3a96431a6a0a5c2148d28836734f418b83611a7631fc0d987a91a7e67bc66b836d136a2c620d9c3611a7631fc0d9836d9a520e2c39f83a3044a1eac4618837273a306a0d9c361062e34f40d98b18862f0d8469d86911a821cdc1d3836d1a7e0c5c9558cd71222243c41887bd1836130c9138c7f07522ea21b0cd3d183634d41ba8d410e860d8469c99731a7e48346fa88ec86c30dd46a083ad183631fc1b08d3506e265da1d6c3751a8234d460d837111e2335cb6f883d10fa21821b8c7a906e234fa1bacc1b06ea64d45d443759836027469f8d351282335c1ba83a986722c621bacc1b013a34fc69a894119ae1a6453186750f0a31fc1d2861305ba0e44bd798ed03fa4f7438189aa86db15f46a04359813a34fc18bc7690cba198c69c8d3d07420ddc3c2836d121e0c5c1ac8d3e862f0e841bb87852eea4b7469d83170b921c4c60d83010e5e18da1b6c7bd013a541c69f435986b24b7469d4359b2e60c5e3a3870c860f663c5c24297852e33d41b68d9f0e5e1a541cf92ab121e20ecb6f8c3c852f0c1c14b83171b3e0d6459c431793a230f214bc307062e0a5c6cf4317874e1e1461e830706ce0dd214bc29716710c1e1d68317060e2ce218bc31707510eb66ce8bbf062e0b7c46789090f8247ec64f83a9a5fa2ce21bec69b14c50c5e1b68d9f072a0e446ce8c3d062e2efa1bacd9f1b362db44a98d9686db0db459c4371b39e48321b6cd8f06da36741b883739206541a1b8c87d241a30f21b6c359052f0db46cd8d8f0a660a5c05c9247010a37fc67a42979b360b9c14b8d6886db366c1b685891ad2363c29984dd1b2e0dc42638cf511b630f21b8c7291b3635a4270946f09f6462a1b6cd9b00f216246b48d8f0a66138426e91d91b2e5dbc27d43598d361ea4c158c9f0a660d1e1b199de867f1b8c36e95c0860f09dc3b18c9f3216059c99f802104860e446cf8c3d28360e6c69b91f30e761c0c34a833f1b3a19fc1838913122221cc4418831098636640308d690af23484af78d9b080a69da19fc7210cd2513a19cc3b1267d0c5e91388fd24062772183c39125fa4b8c64f42f98a7202fc0e884cc81bf037c29c42f58e2a10e2164c2e72b390b169fd941924190a5e270857523aa56248974293910a23cc71c405b8d4a0d9c1498ac7116a0bac59d805b158e0bac352853305e643e202dc6770e520dbca10967f2aa24c6cb6483290076016c7ef957f200d0a4e35287b115ba0d9c38d868b05ce5e1c58380212b5a2c6457999a12fc20e8c46a8473167909fe3528add06ce0b9cace87df2b0e4c64660424b8d4a126a11ec3952a01004ea83890310fa37ba000c013000108d6009888a8433004c32440a9802602a2095c013025500860098020842b004c6e7420f8026092a0fec013147907de00982c483df004c970417d802605f20efc01321050406009810083af004c7fb41c1802611ba02ac01300a906fe00985bc8307004c0df4181802624e20bfc0131a1904ee0098bb2824f004c485411f802616ba07cc0131565032e0098aa8808b004c02240a3802629ba049c0130a9d02060098a5a80ef004c98840618026294a02fc01311c901760098a4280b7004c938402b802600aa027c01300ed0136123839880972bd40248aff00962bbc190833f15ed012e025874315e62bd40248aff0d46013455f804f0be617fccf88af8809f621c479888319b9013635185ad15da236c56a404b95e614cc38c86a30d4a2bec2fc8807257e23cc55f888310222bbc2d68f5907720b9c8d280932225012657a87650d4a012438a865d118a241c3df88fd25ee240c43e888f0e6612842b6858315ee61ec4bd88d72cd617e430385990e9e03e42268921023d01268e799e315f5007622a843080371a6c21840198cb652e200bcfbb0b2d004e00b801d010200642b485670026006c26c83a50092283452589d50ae6165a024c017010200642b4801d0ace006c1d2878506c6116473380a2803727144df88351391006600e808100ba018400c89c5003626f41ca853d2319006e4c386f3002d00660258017003a1e1400c837707750066025801900ba020408b801b002e004c026898b2a3e0e544ad81ab0efe0ce40248fa9068e267a026c35f003a017c02e836d2d5e45ba025c01b01020074025805f00ba0db4a36804d009e262c1af9154809f0134cc78016809b020400d946d003a005c4c389c50de626f2025c01707360e941d0946d1379012602d80612216638427e401d80360204024805d0026567c0278017003a1cdc34684d9127e15cc05a401d802e1a343c2805d009a))) (q (ReplayFast.packedGroup 6 0x83c826995300ca0ef42b482750e0a4d641a8420f872e066cd5c86f50dfa633a092d1010ace04920fec6c90f520e5c2f0846902490526b78814883db098c01d41498536018436586c90f52031405283970cfe0524093862f0ace522c37a86fb0dfa1ca4ca083bd06a649dc985847f055e0f8c2af82750145052614d80610d961b243d480a5072e0524264814503da02ac768858f09a6173c8c74149814a018414d86c90f520e5c092c58f2a81042e19b905a818f0a6c36580c5072e0c3c54b918c80c30314052829b072e018421f919080c30184a1083972321018608580c700c1042e1cb806d05de02ac85e40c7872e539437e86f521ae159c924867f32c6492c6958a97041e49dc0c3976306ae05242c78b9e80c319fc3ae80c708620e5ca7286fb21ae159c92493e90462042c0eb81fd0342063c030410baf9e0abc25a927704ba5dac310406185da075c14e86212f7a0184092810a846319fc3ae80c7072e435c2b393e924925394cb686d703ae07f40d0819b072e08c40a49190846314cc0ab41fd8dfa1bd415a81fd0549031e1cb94e50dfa1bd486b85670cfe49243ae865504ee031cbb186b503ae07f41ab835526160ef44ba858d1c0107f60a281010481031e1cb94e500ae435c11882ac818b03143c280a505360e5c1df80c70ad2104c01096b503fa164cc8b41fd8b22173c8d440c7818e02940628785077e0a6c1cb867f0eba0f74093827731da34ac0fe96312e5e1bf40b7818f1d9a0ad417786cb0d720bb436098372c750f7605280c50f0a5ad41df83dd06de643c8aa43dd814a03143c28a4f0ace029406287852d6a2adc06280a5051e1c22063c0a5018a1e141df932506de5ad4c879158818b029406380c48463066c83540c787ee0a6a062cb01086e2d0a052c29b07ee11a40638485065e031424283f7072e19fc118869908de4bb4a9f816723e60154c76956514c61c0c052846307ba69da237c48507ee031424783f7086e331c2378c8d281615bc65a446f87ee11ba118c3f7018a121424d848f046211be209846e893732a46d08a7b1b4d08c621b8cc7191a50bc66640c5890a0fdc1cb867f0e524a4c062849b0462123e21b8cbe846308c4247449b8e523e049ee98e8891f279c2858759086e05b466685a531f108c6bfb816723e6015411898e9086e05b46468e59193503161cb924925261ca41fb867f0eba4bb4654831702ce09dc8f9805506c608c41b7832f1ae263a426d8da7274608942f990c5018a4ffa242c3f7072e641c2428413091e551c24d8705094633fc6238da706ce16ec398820133f608e2251c485082619fc1cb83f7320e123c24d872909460d9c9b0883d2dbe0d9c9b0889919ca360c94d44a3890a104c1cb83f7320e123c24d870507ee104c614850b18c61cc4ce088990ca24a6a24dd5470a66126c6ca8cff188e1cccaa5920d0602644224dc50b093633941c58d5b1fc230a439985a32295126e238849b1a3636fc18087331db647f224dc719065211c42228dbf1e964fec80488992446223cc27449590f62c72247d90707ee0a5c6898c5906ce5b7c41e887d310236da242c3f7072e14cc5c5858b231d11c6a17803d281511be38c83970ad202bc2379531187111beb0197fd1f9911b6397992d29b90b66abe89c2818f11a41cb82d9018e11b418b83138ad24402063c46905b2031c189857d052e15cc299846f06720dbc7d8917086270e5ca37953f18121c4c24742d9818e0a6c2998469072e19fc16c83130e32121404e953f08e1123e34a83a71aa9121636684851a0201546b944858aee463a189c573231d0b66063853308d20e5c8c7896917c1031e14d846907ee0e5c33f856d0b16104c2be805508de12141d0828f018e1cbc1c3878b0a1224444879091062667047a440c78ada14cc1cb9aad122a1efc2cc856d355a244443e8913104209bc34a83a10e5e66b41e39239230a0b640e980c72035121641a871908e30e9c34a8d55181911be14b844508da33e4679405582ce09dc02a446d852e1cbc1d08175113a6644378956a88d30e5c233c567220111662b3996e882715a4b6243f7872e1ea41efc53323210a6e1cb83df05360fdc2999191063a0ff6317856702d2161c37d855a87ef0f7c14d990b19f60e5c621875b0e360c041fb85871b2214cc14b8733241a3b6ca54952e87ef0d9c38d839f2dbe5dfcba385bb107a0b74100883110fa5d54906968d2afa1f6c652429b87be6abc2b4829b07ee0c5c6d583fd02ea2274a54999087fb0e6c1d0933f19f50fde1fb829b08266abc2b4940b07f90fde14d839707ed10e6b6f8c6687ef1ec49248c5d2142377214dc3f7072e0a6c58d8dca85370f7c1fb8dd708726abc2b48d4f052e104c6d987390536500a21cc39b07424cfc687441387ee101e5348dd70ade371a1fec09d1ac50fde2b39aae8433347410c43df87be0e5c5a885672b7d0f7e1cb853f167e0f7c1fb83fd16220cf457e874516422dfc18e8b3124924d245ac856d28150ff61cb85692b7d0fde1cb83f70f624fa21fbcb3f164220d45b243df967e14fc1ef8159105a548a1efcb3f07ee0f7ca9143f78a7e20b21efcb3f07be0e5c33f875d0f024fa49249325031e48141d98ecd15fa0dbc3ef958706c633021efc7850f624c9451b952287730ee4ac49293015e15a433f95871f190ee60578569072e) (q (ReplayFast.packedGroup 6 0xa1a096c3ad052e04b42ff87170cb61d64271844505ce370c34588d50c7621f413395d9170a0e54bc1412d85d61a2c13483ad0cb6168c3ac84452b4a6682095c2970d0e1e1435287b10dca17fc48988832b6a610c18b41258e321c6c38b8c3e822f1ea418e4103961e17dc2fc8d168203159c2ab40e58e2a15d4a2140c78aee1c64b0d873317cd02ae38a95f1280d02962b78733282e0d8c5f340978e321cec3ab85e50656399a030c4e3130900ee11481fe806b1c8c9fa8518801f00ec352803500420184c85800f0e861a7c04b977b2c925cbcb388101258249dc2199860812f19fc01a8061001e1a7c24883972b5a0dbcc85802104ee090c093803b0d4a1d74052856d038605640b78187031e3b3415a82dd087a096405594ed012e170cc1b93ff0be6040c44d80c701c9040e35288831d221aba072c2b31d5d02ae34f84910e860e149ee84c4814b19fc01a8061001e1a7c24887432b5a049c01d86a5072e1d74a3387a70ee2029476692c1031e4f748f981bf13550296121821b0fbe02ac0728117034e3c74196400f806a01841cb95ad06de642c0108277048600ec352867f014a003cbd782b50336063c0e1910d0256561c3ef84fb0a7a037a052c061072e00d4ad6990b004200ec352867f2ef65924b97951f0f360294080d5870fbe4154958853d20f1003e01a8061072e56b41b7990b004209dc01d86a50eba003c65c838d030e063c76695870fbe415429e80df0d4a59c48c8400f806a090c37e8315001e04040b7802b006a0e5c3ae818f1d9a061c33f877d00c200ec35280212b5a0dbcc8595870fbe415476b853d07b212443cb80de820319fc1cb806100761a9401a80210efa56b4c8581c3221a1e642998007254a06fc271844109f61a2c72588a90202078c2cf410186de037ec87810a801f018401a95ad32160e5c01d85c304b25c5400740c7a9ae15242228316814b4f1c007c6a50c360dbcc878ead001e4172030c03500c253dccc2803a80c300d4c838d2b00761a941cb875d00c20b74766818f355d018601a99071a5600d4010812700761a943d89aaf0b1e56740c395870fbe415429e8b9e80b3641c5aa403580761a941cb803500b201842b38297014a0c7492440a5806a01842b382970076159c2b480a51a16353448c8c50814b15a4435800680c30e5c02c803b2ef66ae4b2486fb00c2031c05280df1a3a0ff41b3810110d617fc3a888f3110622c458b41018d4a13ec69791692842474a06fc6a5063902961cb9ab90df6016401d86a50149031e030839735721bec02c803b0d4a031c052c2190149031eb24977b00761a9418e83fd15b221ac571406180b200d401d829707fa018202cc03500b200ec3529aaf0ad2159c6a98d1312323162030c05b04fd00d6030805900761a9401a80c7355e15a446d8c28818f14fc01d80a5000e0c5c01d86a5063a5dea052c03b0d4a0e5c33f8569015e4a4c1dc80c70b12613454484ed07fe2a140d681af0296567a01ac06100761a9401a83170ad24a4c1dc868b05ce33dc4568a88806b0e5c02c8061014a14fc01d86a50cfe142c06f856d020215a405783b9309a136401a41018a7e1a9418e80070f01037e01d86a507e5031e01d86a5072e19fc3ae8569015e4a4ca3783b90dea1a8cc268a892dc2291c27896392eae037cb7381bd0359029601d86a5355e15a4672406180b200ec222865f014a138c0638cff2222234c432847507de018468d40c78076029429f86a5018e0c74271865f13ca27a4604871b06ce444446a887d313e2c3c006856d007a4204636839b08e5003632f84e32222234c96682e70d16111406793e10a9209b4138850f0a220032063c0790ada03141908cf2818b138c8ad40a58076197c14084e30d160b9c1379111019e234c468857110ca206c21698aa812b4b4c0ba405980b2159c01d87850d4a6aba02cc03b2f9601643c2803b00c233dc46d8c3e80b300ec3c2839700c20164be58d0b0de63142030c03b0d4a0e5c58d40598e5e1a1c3c286a50f62399c962857327d24924a9e966e80770a6c052803b072e1a6c325867f0d8a440429983970ace2ed48c7403b812a0184052829b0cfe00ec36a8059028a4ac202cc7070a660e5c092403b812a0294be3829b072e19fc3ae803b00b238042338bb506ea44042b4907f29ea04b40d391892cb21adcb3f8e8680b31634bbe85928077025405297c700c20a6c1cb867f0eba104c2798149007612dc53180592efa11ac08086b7034d0166233858e8077029404a829b09e613d406283970eba440402c803b028e0d2cb318771020501661cb829b1c02029404a81492202159c5da8059018d0526b8a8a8c818f0e5c700853321ae159c5da91ea812b018406280a505360e5c0a494e50dea1bf404a83552842464204ac39721ae159c33f93e90eba0254700858d33021b4432782810942496429986b71ebe04a47d24095b3020bb43ae867f0da2193c1cb94e50dfa1bd486b856727d2492414083bd1a56298c925818f140249dc0148357012a50842509259176a031c7b741498536029429987a9072e45843178bb50c5e0e5c2c7918e818f04a47df4065a4d24992030c53309520a6c05280c500c21ea436486cb029207f403280c70d961ea41cb867f0eba159c3b8818f0b62654c1568747077a0974934835080cb0e5c69581252e2a) (ReplayFast.packedGroup 6 0x142c2d985a3007e36341cf826f1f9e0b9c8a59aa1107e1cb450797fe807f11242708e56806b16cc29f81ad006a33fc62387250cc60c041cf9982806b311c01a853f029500d6010803380aa00cc01f8cff006a0ce45a14035807e0c5c0198cff00aa00d40918ca905fe14fc02d8dad0cca111452e872506be3dd4a388905120623f44848869104e4bdc3e083232caa04fc100820908f211d421580d100a236ac35399e707a1014604c82770cea4e0a01fc1230e4a00fc28583ef006a01540288519072209dc00783ef0cca111428585f30e4a168c3ac888510fe218c9c08869304e4bdc48194ff29f218f433a9825040202640ac82ad283647cc17e8703061e1f3c93a85eb013617d439f8cd0813750dc6f24051807e048c02a800f0066051c693403f8066015401a812319ca00fc2dc85b5001e359439288c51206209caaf8c8d06722c9201fc05502461c9401f88631206026c33180bc807f142c39285188067015401a81230e4a01442db803311fa00fc04dc00f118a359201fc03311fa21fc01a80510b72048c39285b30e3a54a408a4033806a01442dc8123040a16dc0198055050216cc97b818f088a00fc52e81bf022a1c746f493e1120a056c0ae850f013506fe01f8a5d024600d402a8051031e49042dc82050b6e00cc18082810e4a16cc2d18759037e070c3e7850f0a22150408a844506021c741bf890504e6026e43487b908ea11e43ea80d10135070e52e844525ee14fc37381ad0e3a152c482815b02ba21a423a8479085603440e19694837f00fc52e8123006a0154028818f088a4bdc2dc82050b6e00cc18082810e4a16cc2d187590a7e14340d687cf0e3a149c2a5890507aa056c0ae88690f7211d423c87d501a25a5201fc123006a0154028818f088a4bdc2dc82050b6e00cc18082810e4a16cc2d187590a164a6cc1287cf02b605740df81db0a4e0f5401f8519110a218c434890329f21c7406896951572637a0edc1bf024600d402a8051031e4bdcc12815d02b60c0439285a30eb2142c3e7929b088a16e410285b700660a042d9803f0a3210ac442886310d2240ca7c871d01a25a5455c81c38faa21443dc83d5094a175c20741bf801e01520c7c00f0e4a350428585b90b6e359446298ff120501461378050827f03cc077854a822b14fc0d640518b6614fc028850b062e045447e81be822b014428583170cca111452c8a5d0a22143c09183010e4a16cc2d187590a7e490496b81ad249e23141bf890302ba209c4d78327027e04543f287b5059e1f32028c12306021c942d18759031e01443e7418f80aa16cc29f88af11fa063ca7f81bf8e3a06b20c7d3b9017b003c6b2405182460c049208051017a0de2028c72d006a16cc2d187590a7e111433292d70baa063c02881ad825a36b20c7c6650eb2168c22292d70d06048c97b8301006a17cc39285b30e3a152c43889051206056c0ae9381104e53fc2e08327064629746d383e7027e04542f587e5044607c43da40bd86ee3f8202ac123017a01545d887c319c901562d980bd0576048c02a853f1c06502a05ec0bd031e35941ca8d41086e323497e8b24831f2ec409185b3244e241440b8aa2817b048c29f80bd02972f2402d8dad244e241440b97a6817b2f8c05e8123006a01441f7850b0cca1114392814b08f263fc433414b92fa2604392803f00fa08241bb87250856034404d87d50fa21f243fb8365022263d4444882b064a0c140af41478cca1c94d1e88c4817b048c02ac20b00a100d602a8123006a02f400780391ac902f69cf8bb080ab048c01a80550e4a111427180bc80ab00d4091853f0b6604b401c8dac806b048c3928035062e19940a38dad1bf6231448293812f86080418b88c511fa490448288691b562f2402a8b4282930e44bd840558cea5b7c67f82770722015415a8d71013248ea0a3c0350b6614fc096c05b001e0aea01acf53025a286c50f850b02461c9401a8d650cc6581c9db99fd041a4cc490e890304120fb445288630b2e147406a811126b500d650d8a1f0a161c940078bb10cce082ca6f8035115e22dc45c83ed07d24bdc3df8887103264242a2851d0c72113c088810f0b32165c06a84eb26b621e443b87b90fa60c0c3e696fd047e0a22096c50b024604b40078bb129be22bc9c088f30e4a168c3ac83cf253e00f4646412d9aca142c39293b733fa240c431887d0a3a0c7c3a8412ba76e31a2091cc47185214fc328940a81cf003c14340db83c2076c06d80be819f1cec895405b80b6033c0738dab167e310c0079907178a1a54ad38ca481cf039cc8380cf1686039cc83800f024664d45634123b20e2b72073c395001e033c14b80e7188e2dc45fa85730e5e080c11182251882586c389812528de63a2073c00f01ce32a4c9a8b8481cf1c6c7d8800f0ce2039c2b9961a81cf0e8c5e4935331e60db46d040cf80b60e5406787a932c63ec41b7914c819f310c1b3800f178a0e5417982df21e60dbcc838b3e80b7003c1ca82e70d4a0bcc096812b07520a5c0678729126651bc09184e301ce200c1b78fb121ee13ec05c805a81cf19dc39482f30f361e5cb1897eb1d72604ca3483d7069a039c1b78fb12fde43dc0368e4e819f0b9c35282f302f230fc1b3868b04d243cc1b783ad313215b4067412d82561a945b681791b4264d461f412b82561a9409681458f62))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbccd6985b11d5016609680590e8a0ecccb195ad061e0e5497e823d2f4a5e0cc4c963102de05ac3eb82f31d96065cb3f95512f56509c0e19127045e16320e1c75d0682070c3b8837a832f3af493f8ec6825b0ccc0968395032e1e6c1ef419786de64341ca800f2f5a065c17982bc832f0e5400797ad06de64340cb971519d664341b787d721ea0e8c57b4197872a003c0b383b523e651b4bd687d705e6087c7638197057904b6247812c86670ccc19b848f00b50cde1da839502ce5fa41c4864b0e064baa199d90d169e2bdc17f800f10522b2a198d2e90662003c4b48bdc86630cc400788db17b10cc600787a91596606414b833d17110cb63ee8adc8657142c2868c3a864f003c740432585e63a04ace431f9ace339c19e8c90862b2c146f88af0803b1d7433e801c860f30346858d0f116a003c5ce421988065d7c10c430585e61f5cace430385be2af208ac5f90229041e093805a80bb009400f810700b90bf681190130ce2006a17cc6a505e50bbe2c3816927f9084e109804e859f45243cd913e857b0f0489f83c521e50aee16f8bc4856b57249ed86d2853305e40198bdc816b34442b88cee809332b40248cc5024202d4663412199420124662871f02422be40428c9528863214beb93f1196d04862ba8af9010a3252024c04919860a6466387a90a66048214ccaf919420ad465b8e670e3214242bb87330092272c4e782990072304400b83c3051e183a15acca1024e11646398c950b022fea14ccd452b1e32dc22c8c94824351245fd40498242331c0248cc50096325414c8c7311b62fea14cc127196e58b465040498242331c14c804919290a660908cc71396273c14c8cb70ae22be40848e5518e6642c0bc429995f2048466389cb139e26440848c7282430a640078179056a31cc68a8c850cfa048214ccbfb198a0a6493042b58f0a1a9405a884719890abe3d883de853323f490183a72c8102d605a8299196e116c1578cad194215dc39c86050536517c2cb8cc3111e13640bd840534aa161457c42998ae6090c65640b5992a02d44808cb6816b325414c8c730f0a05cc15782b5190a02d466c42b5b2e232b214cc2b5190a0abc14c42b595f202d40338cb6855f1c7c6504299a7e623f49018cad0aee6ab205ac16908aa1e84be0856528f6328464a856d195a141c931871f0d261ce466182990a3202d4339987085571ecc98342a786ce0e04906411f8ec6047c13e802a854b0dbc8bd429d8e5e142cce599908537240c488945c853321fc431920312065172144c6a51f5d09ee03f8f3684eb0aac80b916e84e7054470242718f2a0f7a136cc5b2cf9006e3af801a84b309646bf856f1ae909662ba85711b65092e3a39a4d0a55090e39c850d28b623f43b686270c564ea2120c2f308bd08fe1cc83de846317c4bce85ea84430c1c5cc4219ab8e58ac36c40d18e4e0342024c0850091001e2b4800682bb190c0ae420f8e2e4a7a025c085009500ee13a803a841b1a9441c4209a48e26d2102c75b2271080e884911683ff1d642f241fd8b8e08820f9c03316b907c619892ca83c3310c19e8c1283972cbc0e54139801e2b02021c1390085076e77a817705b5072e86c8b2f203e0ccc8aa41c386920954afc8946837f0a04125404381ea010c06a849e835b0f4c21083f0831f1a8c33c415b8b4a168c212815b10b6182a0aec64b053217f2071c489086a038c15381f32cbd056e2d385a5084a10320a5c5331db500d601a8da0828f110c344865f10e6220c45093cd057a0b2a095d2ab223a1e1a08ac6852bbd02f61d0826b3255026e35185ac807323b424a88ea806714fc2d980330072026c026858f30a901360198039013613bc01a86730b6602f40268021022a5b8c1f2850b0b662f5c0958519110a218c9c0890324424edc5f6412b8b662f5c09586bd189d045601980ad0072026c01985b3009a008405e87ad01cf13bc34e867324264eea026c5b3006600e404d80bd0d3a11443d693bb0a664644793804c817b13bc34e84510ce61d7400785690b4200dc5ef827b2c723dfccd382f903960754299946d234207247c1880507fe59fc1a8409b806a00cc28585b317ae168c05e80e70ad2026c3338147029630e460b811504d6256444d414b8a161d640ad82c706ce052a0adc7c319e1052e10585a31132209c19186e90635051e1ca99072fee04fe1b791468137003c28585b317ae2eec5be82c7086e4bdc04d8b93320e2e9a073c0350b662f5c01980e7027e427c6c6413f806600d407393b7089200d428580330b461d64163889b113e4cec09f9a4f17d904fe63480212dbe349a073c50b11fa4bdc08a924101ce048c5dd80212dbe33c2091d9b711f904561638c3881cf23f497b9909120a205cbd38c3881a3044428e40bd966a034401a853f0b9e02f49d940d18a7e16442e780330b66003c2b48aeb01a20d9c857961122ed0346575820b15a502f644e8907276e2d9a04dc367104621fc47593430a3216e43a840558f9e23accd6403f8b464ee46fd89bb0e921f3a01cc055007e00cc04d87ad050e00846928d270bfe00e204dc7b101cd015601f8c170066319c01080bc807f00fc04d8055017b2df43d8824a813700fc46d805598ce1f0c5f5403f8b6600d45eb803f0cc6231447e9241087221c4300405189b269b201fc00f1bce196c6348301006a) (ReplayFast.packedGroup 6 0x65ec40a40f9822a159c09e81693472144c28a87010df619f422a92c92216003c080875d2856307420a8c630812447c8ca983d0d961ae4367931903a64ffc953998901f23d5c0fe416b822a05a42b3804d0cfa1154964813b0f61053609d81010299013609d8101009a053601a8c38809b04ec026813d806a313a026c127027604f40a6804d09b6110ca1f803518bd0536093813b029a136c026c1c3009a30a20a6c13b022a159ca1a87b10a66053484691d30d921bfa0a6c533286a474c364814d27fd016e394867700b504f609d8035188d04ee08a800f0ace0bbc29987a905e644b401a92b28273476c3cd919c822b045409d8101006a003c093856715b6248c48f8abd15ae04e4d0c8ae6827309ac3ad868909c20bac954866111a6237441d8813163e1f0446c83792fbe110c223844b079a0c3418598df09fd045609c811515d504e60808139024e003c09d857925ea243c41d8035157a2b5c05e88d915b2056466c4139966a04e456d413b824e0e7c09d41018ace040422c8127027700d456b41018202116400780351579040622c800f006a04ec08085330f522b9c17582f3225904ee1358459024e003c01a845b027604f4c70855f0ada0ef41968aeb06061cbc94681ba82771164093813b027b00d4b59413b806a056422c8127001e2af4575813b0aee2b7a09dd4dd121e20ec46c8ad6810304ecca281730aa20202081c7850d4a1ec40df40f387565e3491288aa80b7361c2f198e8806b00d408a810301e6264408b805a825b082405c40f3806a045400780b901e601340968ced1a0a483447692cd027a343c2c397d70a6627d45d5413db21233ea096c035022a003c05c804d0e3604b45cb8b9b23ea48342ba8b0f11e61a7c3a184b1172a5f5c0b58b9c825b003c175810306ce03cc299812c820700d408a82ef006a045402680f3118e003c05c813d020615b403c8258827b2e6c0df8d04820700d408a804d01e60d9c463800f0172483447588f510f61efc09e943500b25554202991b2cfe5084bd5943d020647b209ec5691ffd03ce1b3803501e60452096d80f263604b48a2404da5d20132096c77922dd013646d804c80ab00e4906404d822a00d41b3804d01e6003c19e8085176e0d9c180875b0e362f442998733241a14242ba88ed00aa3c6c96685871f5903ce3d4869b305665da026c04d0e66003c5de404d801e0d9c01a871b11b608e42dd97472efe3614b6f82e305ca17cc10082dd027a20f4953846b02f225dc301878d01e61f2a01ac03512d200d41b3800f032e01340968b9d1cce2e62096c035032e04b2026d935006b00d43948367001e0454026821f335a1d4439687310be64a9c9ff820104a20f941178b6d320e30740b6422f832e1c6c1178d13161e3f34ac08cf0845f0d9c38d85ba843f0d9c0078197043e5c145e4404d809a065c117805b04fd08be4768825047a0f94440871b2a5208ba13fc04d039223b4412823d07ca22040cb871b1a2654a467f423d806a0d9c38d924304020c8a117c43711da20ec0cb8115197e641cb6f8d12809b0d9c0cb86e90602087ccd681970602013410fc05b19fd01364768881009a0c0437880350e52003c08a871b0a320f9475c8d0902ce38ea026c2ff0602065c08a920d009a641c02d8cbf007315bc01c404d9a2633fc85d8038806b065c02c8367001e045401a804d053210dc02499072e0a346a0f9c0370055065e0938367022a003c22c856713a207cc67f8cf1174e34240cb98810aea205445388eb1a3e21ec672885534722c3c380816f2f4e346a0f9c00f13a20d9c9748bc917aa62040e4c8ed10765b7a0e1c09d19c905aeb168b98822b05ac1b381c303e6159c08a81c9022e646a0e4c1c9167d04560f985690ace070c007816b06ce1c6c352823d158e087c13f8317045e198408a87790ee21dd427190f3167a122c074861105f508f6352831d323508be1b08ac683e7070c1b3917b03e6070c007816b06ce1ea42998e8121f107ce0e1800f02d60d9c17981c98f52646a08ac7310229070e0b5836f0e8a5544b3f800f284207cc0e199630f521a6c4599357068611ac17e81c909fa15a48f441c984c655449ab867106de59fc3ae86bf09764eec0e48e432ed60fec92196e8838707cca10816b001e0d9c98d81c3064e17bcace41c3a63650842f083df0f36441c0e183c52309087e77b8b3e83e750840b5836f0e8a5544007964d1d024d5c896959d0ef2441a0b5c16b03e60e5410f949b06ce17848a2421f86ce070a0f9c139162a05ac6c241c3a0ae50848324197974e0d9c413887d032e482c3a883e50dd217cc4b691b8832f2e9c42c887d2442482c68d872d0e622c3c0b7c729286a30743d84139b26a05ac230813906ce003c0e1416b86ce003c0b5816f032e2b040e1c1271596399c563416fb26a05ae007876515a605bc33b872902d62d843988197162a24cc169856916862c9428582690cda3854149416b86ce05ac007816f0e52070c38d8c1d1f021d1c1008b4d1602579490641c3801e1ec4ace8533263645d20cbd70b02d7003c0b598ee82df003c5698b5d0a6e2c5409381f300b105ae0b585730aee25a45848127168905ae39783c5133a537202cc33100b2342c0b58d1306ce0c1c00786710f521a6c5ce82b50416426ca1090ac82d7003cc9a8b9c80b30164096c05b06ce)) (q (ReplayFast.packedGroup 6 0x354a9485210a3a4db41f2842701e2044c12793130fd2264c93e402f805e0076001801d006a3122017c02f106a00cc001813c806700cc01780030cda00d402d80590f52606456f405b80c200f40624059806a312a019c035006600bc2b9828f012e502c14e8bfa8067000c00e8035065e0dbc08b825f323500be1c58003806a000a00cc03318bd001e399805a8007000c00c8533000e00bc286800f003a016418b8c29184a045c34d80831132642460c80b915b1020e3388733001e218c43e99c1134e4db461082b50b7242b202cc0030e6600bc286856f001e4fec44c92f710c6223c43e88a30b2e136c01b805900b71c64cd58d2c80b32b7405c8c2a806f00cc9148c46800f00bc3528321000e0c5c00e853323d2045c3d84019800600bc286856f0eb2003c33e856900321ca44999435006e1a9439987b10a66016c34f874333e217cc02c988723ca3c5cc7c88eb2ce221ec8d083350071016635294350f62591c007805901722b7202cc6a50f621d0c007869f33e217cc286856f0eb230ac6048b7108921a24135877725061b7c02c405b8d4a15a4a1a87b1001e016c620962d186602e4572405b8ad214342b7800f0d0a17e4917840900b62dbc95f87191855016e35294350f62003c05c8add0e32571201bc569003224cc394867d08ca000c017856f0e6600dc4d989b7182e232c623954731f600e444c88a7321238d201bc56912661ca433e993b18860784c7d8bff113264245474019800600bc00c8c5f00b631743d4803680b71ccc2b786a500b6235443e808304da04943a540838d3e1d0cca58c3e80b7003c0bc82eb1e8e0b2c61880b915c500662b4867d08ca000c017850d0ade003c02d87330e2e12cc26e896111e623b447583e51106220443d95550a5a10841e98019081a21743f38801129a54740d640198e2e006495f84d926262dba02dc003005e00cc00780370f522de401b87a9001e016c05c8ae680b7199c2b7850d0b461c5c01b87a90eb230d422485db18c24d1402cc733112223cc929852a806f15a4d06402f801e007401b802f0cfa15a40808c5116ea316402c8c550f521a6cc21808901e649aa02cc2eb0e6612cc26e85ff12c223cc61783e51106443c989402f806e007402c805b01061ec400e802e810700743d48c5880b700dc007801d0106016c10c8c51183e0a5c29984c0810700dc080405b803a003c18240378e52007401a803727ca50d492496d70a66068c0d2819d208a3fc47b8929d00fa382a01bc01d005e00d400e8c58805f045c14b400380061ca433b8577006a48c4488888f10fa00bcc2799ab180900be00e82970aee000c017809d2462243c96687850e524f943d886a50a1a1ce42bb8c1102062b3400b9555261a079c21184eb10f221d43f887f70a8a59ac22780f5049a663c0af402f8aee04ec017801d052d00be23280350e5219dc2bb800f003a0a7484498fb18aa244402d932118a5000e2bb800f000654f401b4003806a15dc0078739020e00bcb0d80830a1a049c00140838aee003c39c802f2c3600746068c5516ea31445fc83a104d61e2c488890f111e21f441d987b041e0de42f98c530de2092a017c6e30e2e05e460783a104d655a43c54003806a053400188930229000e28687390aee003caaa852d33aa0e9c3c581751226244448b87bf2702205c43e87c130f61d3c1e5802f06d2020c2ce80d70005020e427878a800710944228003023a1fcc93e808312ae55b44d04003800603d42a694be805f0dac1b484250eae079c1e183c70f16244401787f3023a093407b906302b6238a017d27d010600bc1428956829b143439c857728b6040c43f8d2c820f1ce42bb8395020e0494284961b029a0c4c04e414d803a05345fc990715c10536733828f07862b3209dc50d024f4f8444e8115874e05d2081c88d111e4b3448888d70c6238ba080c01d00b103cec0c99690b1902f688383c520c902861e2959c809b1a8c5234037820605e200ec01d009a1e143d8856734190076080801d006e00d46154037806a028402683a10ce21e140808c2d0aee1ce446594dd17e62444cb2888f10fa30cca57820f244630c439498d2803b045429980a1009a0e84338857925ea244443180f3065202f401a86cd08da36e404e835d0be6003c2b3816908aa5f04d1c922d25921bec283870f0e02145428993d504a2172c01b820300560664056822903f20bc400e906d200244b40e983e5078e3fd4911851e817b02840268115001e00d439783a10af24bd4487883b122221f4447869318762dc413580bd06f20cfc1ac86f130f668e429585f30e021014204909481e7028402683a10af24bd4487883b06ee049c0078221355603cc5fa4127809a1cbc05083a10af24bd4488888f022a1e1401a88cb0d9a36e45f88bf710aa05ec2f99a3917fa101438097268143049c050804d0f0a04040e1813b141603e2050c04d020204ec07c92bb1222223c007804d022a158c09d8577020203e4397845534721bec28387010a2a144c05040f9806a301a050c13b0a56101433880f908122c3c34c80a10462412cbc4413b806a302a07cc52b080a102458786992fa230740f9404d8276045400781270ace05a4026910b347215b428387010a2605340b58533027a00d45be832f188e305c135839f05be03e41018c5f0132199cb90828b18c6) (q (ReplayFast.packedGroup 6 0xc5a05bc103071602dc66a836b8a1a0b1c44c888f05ea555428d924c816f16241b5869b2d1a31ac081871507161434a6888ed11d623d4966887b0f7e02dc1638cd486d7338416d8cd5020609be38a8036829331641b58bdd04de0e44157836d02ea0dac5ee826f0042354c3348721118a240c48488270f82052494a8cbe82930d7caaf83c904020b740a4436d86d62f74137839b267e2d52137cd1304de344c0ba836d1c6e4cec484949f052d0db61cf8d1286d705d41b388cf120621f46db9881052d0c4e17f98c4816b0c4c22b4003800602d2155c0030555076e00181da86d3000c6d442db80060b6a106c00304190d960019a8886c3000c363435980061bba1abc003350d0d56001915e86a3000c50a434d800661a20aac00302a90b0e00182c28697000cc164349800666ea1a1c0031cfd0cfe0019946866f000c6f04335800667b2199c00330610cc60019834865f000cbec432d80065f8a193c00330910c7600195588627000c5f4431180064f42186c00326990c2e001894e860f000c51f430380061eb217ec0030f650bee00187ae85df000c51d42e58006377a171c00319950b4e0018c78857b000c65e42b5800632ca14ec00316950a6e0018a708533000c5364293800633ba145c0031aed0a160018b3284ff000c61b426d80062bfa135c0031a0d093e00189fc849b000c4fc424b80062d4a120c0031a2108fe0018db4847b000c6e8423980063192117c0031b5908a60018b408443000c64c421f8006334a10cc0031625083e0018b5e8413000c6c44203800637020ffc0031b9107f60018d2683e7000c6f241e1800637120e1c003199d06ee0018d8a835b000c6c64197800635920c7c0031bcd05ee0018d2282f3000c6c04175800637620b7c0031ba905b6001839882d7000c600415b800631a20a6c00315d105060018c4c827b000c62b413b80062dea093c0030ad504960018d32823b000c6b0411780062c8a08ac0031aa1044e0018c8a820f000c61341038006338a080c0031ab903e60018bae81ef000c5ed40f580062f4a079c003177103c60018ad081cf000c6e640dd80062d6a06bc0031ab103560018dbc818f000c65340c58006369204ec0031b25025e0018c44811b000c5e3408b800633f2044c0031add021e001872a81072b145618d1f1591018667885751a11016e00193c91b91016600187ad07bd012e0018587328d00ee188803a8093000c5b140458006016c02c806101060cf46008bf7008a1c2c0728bf3010a0cb2022c00300c2020c19e8c012a0e000c02286fb00c2020c19e8bf70e6605544818863111e0cb46969a3924d501160308083067a016c02c875f17ee012c0438089008a0122044c00318021ccc33189ed338a2e845f9926d0be616847ec97db2b010116001804b0ce60184041833d1802016c02c869b17ee63ec44c89032a0a53ec5b5862b008a235c935408780060184041833d1802016c02c804b17ee1bd43a1926d338a012433798fb1d69012e0308083067a2fdc02d805917fe000c600885f00962fca041c00300c2055460a8bef22fe5342030c00317ea3114cf78c0880b7016c0468bf480b7000c02d8c15018e302a02dc00322a2663c0638bf680b3305c601833d188d00be0178b8700062e4c5c8873900b62afc02c8b9280b72e24d018b84805f016c0178b8e80b7018402d8b8880c3000c34d8b87172215bc0308b8308922e142148b8d0e86505202dc003170e2e4402d8b8101ca020a02dc05b01072e0c030c0b9157d016e5c3857500b614cc4f9405b970e15d4030856500b50186001869b170e2e443a1806100922e14ca79a4480c31d0c2d5869b170e183406e8b852fb6652c86688a73339016e0018b87172203945c08673171a24342048533238101660018b910aee1ce40b48059170616143d08b8517021c7c4cb829b0cd2078c44794cd295e0e6cd244059970a000c5c892bb122a1efc48787bd1222218c2bb871f141653ec2cb94811702196426c83e508aa501201bd28b120a220c439865d0ae21384b03928f0dda2562017c6a5005e00d60018efa80671c841d380a6805f0dc45c7401d800608fa00cc00316cd005e00187af0481003e339869d2776021c07340038006003c00b803516e5005e00b8003006a30ea00bc02f0ad2007433e8003001e00d400b80330e5a1cc401b801902de318a01bc003006a00dc00780b915bd00de001802f003a15a401a9a19189658b461640338e3200d401b88f311da205c44192cd11026424a9483e500b2016c01a85690cfa003c019931317be02e426c8ae715c60bac2ff86ae80b715a4394893327fe490cc9d820100b603e4a538c3480b7003c3ae8451031d01662b48019187250d45ef87b0806f00d42b4867d0eba66b49b685f3006e016402d8729126650d4953806118721ec422897a30d3a022a030c0353276018401e8807151d0186007806080b700d4007801900b60186c8780b9202d016e2b680350e8a00f4b2699da806f4db42f980350a1658b4c8496031132136401b87071895016638c85690cfa1194019845100b221fc451952930e2165a02cc719006a142c97b85450c7218c402c8019136626dc01b87292c8e50d414988a70eee38d202cc00f017200d456f4033806a30b200bc7190a16399c200872f0ae607fc566945b002e050443f88eb09b2) (ReplayFast.packedGroup 6 0xecc37d869b0ebe3af426b857f2d9a0414b04807100d61b04836425584aa092a00ac2d90496005412ac56f0539005617b82d9049608a40f682e306ce003c1858d4307660c3c2a994ed010e03c400a95512cfe04420f6c4d922b6580c08b84ef05090446337830f001e1a6c088835b26ae07b436a41118cde1c9c2858251022205642a3889910c621f4a9498bf0ea1044612a9a99071e6014cc39800802b1e6c18794ed1d7a005429997c704a245bc8a291531fc6425c09381a5033a0644bfc8111040e11947ad905b20761b3c36585231ff6459a17bc36704520b64125850b0eb209b41b79a050b7d0b8e1b3822905b2092c285875911e209b41b78ecf0b7d0b6616c869b05c6350c54d8583029a0a1414e9489241a045c85b88f485c70a74114871904da534447585090a6609b439a8363029a0dbc17f993e85b30a741148219029a0c9c15fc733241a446c4764285850a2ca4a83890310fa483456d414f960a0a141cf814e816f02dc7d942bb969215bc5a842a596922cfcc5a8ae68303079c274859a81070a9415d808282e72b1ca4f890310fa2b249068abc810705cc041839f158105ce0418ac1157a034c5644083957a05cc16c82bf07660604a3d9507120e1efc04142d98d46160cb0c82bf802600ba15dc2a5009608ec01742a597960dcc43e920d16e904e609c91dc84fb069c24681aa84eb24f490742718ae615dc11f42378d4a0bf41c883de846723f492096de82a708cc007899125d615b41b18715074609a4c858b7317961dac17f81531206209c41882d9062508ce1948225025a046a112c32906a9083e3ac920d0a1a23b42df92cd0c6a235a0f8c2b504425f5c90682bd11da4b34c8480c683830dbc049836702360ad40898221058a15d415e85870cad046e049853306c6046c04e80890aea070414b831d0eb20dbc04b8ebf0b7d07064c885873562022a08dc09333560cf4475887b023626442c38355052642042ba837e823766ac475887b11da2204966833d0e321cd429981c1060e0a2c0bc82ef06ae0c74d32984f0eb2235ca9494d707a6046c0e5c30928b10706cd588ed259a0d8cc84823f063a0dbc09e8ebf1d8616fa05bd2cd0f7a23da049c1cb0382163405b809306de643cd5b94890a663afc76181f1053a2ca41c58715288507c6c8781f10e6602ac0178013157907c61368229029a14242df40b786b242d418a81cb0b1a07040f88aed01ca1c543998363016e53440558f0f0aca23d456094650f7e66720f8d0b51eb267bc0698ad4839707043d38701001e42d40e5826d04320d8c1ce91a32cee455a0e5c31503960dac0728b0b2c2602da0e5d9ef01ca1c5457793f12c262bda0e0c56d0f4e003c85a85750629061e57e8049167e2d2496f98c682670d9414b413184c6525a090c2331e29037e17e8079876601e4b7b40bb85ce0aea03cc3b32a06608c0b3817332b5007e80982f70689003e00782710e8a00bc11287430e5a01e44c8812d003e02ec17182bd044205ac28d955b241502ee05d8bf901b73d0c46740bb8cd61434ade9017282e323a03cc2250e8a1d0c39686f504da2bec33587151a8e233c95f85f30bee241457e8121102e19bc2e582011525007e1128745132204b4d45400f8a66003c11287450e06007ca7699450f2a0afa00fc01f0f2a1d141a3401f80f2003c3a287430e06036cb7982fd01be04c409992ef00e601ac013801f071e02ec20c86552091037e03c87450e861c0c06f9715335208dc1078389030e072a06fc0db001e5bcc03c874506de643c08582c320d9036e03c80db03e21d143a180df038241b4b8a8187046e072a06fc079001e1d14179983d25e6607495882c301bd07c60078079044a1d143a1870307120e3c1b799dd03e2083e0ce81ca83e30dbcc87810b2bea404206dc7452a3604c4af9807100d60bc48364079801e1d143a18703076a04b40b3933f0f460e241c7836f05fa1e44321827d33ba036c1b88079036e5d4c1b1810a80f30dbc0b381dd0fb20674013841d06f60b0c13a400f841e1e4c3ce856d00f208943a287430e5a1c0c29994ed054a003c0b3838f06de1c54cee876b03e2240c08c888f295e3ec48ba400f824e16340078324854b14cc3c9874513220dbcc879174841f1e4c3a28363054901e603c87930f3a1d141ba836f041d0dd63a2832e841f0e8c8ac41c18e8a0dba03cc0790f2a0ed499a82250e0215d42b782853482092a03cc0790d3608943a2870329da0704107812d02ce0d5c1c7836f065e190c13e80db22e20dc6a5b96c72c1e0bc421d420f838208943a1820f049616943ac850d0b7e053203cc33b05fa01e4024433b876a4cfc17e80b484d31c54c9442258e8a089415a83630e86080c396814105fe09a41da812d05161a3c99f80f5074620ca134c29d044b09c413487150e8a097c112992916e5089613487150e8a097c17f992904d21c543a2825f0e861cb45e783a3044a0cec9da876a84d309c43a18745195e16943aa802f0cd6233c57a869104d2241405c8991114232442248caa84e31c0c1c8827128f90db6a0382df274d040e08180b706ea3392081c103016e3394397837082070db40814371820602dc67283710f0e0e06355890e86ff215458743758aee0e2a1b8c0b70d2a33921b6c71f062d02de58181030e2a02dc66d8587067e31aca6888ed10ae)))) (q (q (ReplayFast.packedGroup 6 0x51627b801082471b5c00841118daa0042065c6d3002102de368801080f315cc05b402f85fa00bcc8580cb005e14cc007985f0d4616b409391e8805f004429982f32b3a0b84959807906de582c01740cb8f0a00443458005050a1c5427082e70d6102c638c952880471a04011405d8ec20172040c391010102a6329815c8137003c975404b82ee0b6a011c023015100a617e83de8023004459f80111b22026c16d80111ada00a402593f1298600a204dc04b0a7e101c014809b1b8e0e9c05b409b809614fc2038029048600446d5404b80220a5c014871500962cfc04d837713221174b0d8daa8137004459f85331b220a5c025832905060b6c2c38d6d13ea5f5c0d9404b8096004414b404b8022329404d80111b56012c59f409b802236440088b3f00220bf405898d504ee0bcc04d40b1802200a467d8941188501262cc94f3114e488c30f4011819600a4008950711fa4904481888f10c601241bb871f1692061c553951d0162037e7e796df0dd22caa058c74516920ddc15d85750222053a008c0490052004406f81230162375a091c0df009200a438f876b11fa490401480670871037e0918029293e23f49208903111e218c06f832905b60044024871f1f9e5b7c3748db304b24262091c029293e23f492092f71206223c43180df06520b6c024871f0a160b1c7e796df0dd234b46ba40df85b60044014949f11fa4bdc06f818d1975037e0148da30091004601480490196012c16d871f2fae67bc0148c9700223222065c0290e3e1dac02480cb11fa490421c40cb816200a2024c04902b2051406f845d02462c4401490ff120e1efc48188630e3e032c2c18b4928f254742cb81e3021a3a440be85650355032e014871f02fa032a091c0df02f6051206fc14500521c7c06f8b111a1e0b6c3b5812319d9037e0a2817301be00a438f876b11fa4bdc16d818f18aa642461a418f80521c7c3b589090f8223f497b82db031e142c1638c9732160d7cc798bb6831f32ec1d1835f32161f5c1e44173828a01240148b5121fe240c47e886305fa05ca0bec02901be0e445678afc82e700a428592f7128a25240ac871f0eaa540c57e8b492a3a235c3a080ef089a072a0a2c0290e3e0bec3b583df11fa480c0b9817d05f605141c8822d0609063628582c7192d05f66878d250ae605f20b9c0290e3e1dac47e920308ba05f4014871f0ed623f490182fb031a0f7a024c0290e3e012422e817305f61dac1ef88fd240605f40c6d231028b0e440a2417da46234920b9c173009205ee22e80290e3e0b6c4c8876b120e1efc2cb97d7178105ce01490ff120621f4152404982e605ec28580290e3e1dac47e92f72cd6535cbfa862b080e0b6c024417b805205cc87f88fd25ee59ac5a4417396a2343c0b9812702ce008417983050fae0bec1da80df23e240da0b9c0290e3e1dac48387bf11fa480c481886316a205cc9188dd705b60ed46d994810b2e0f9426c82b3165a5bac0b391f1207905ce203856d02762d420b7c391050d02d63408753048a1272024c0291aea56f46d94029816a070c0b7818f0e8a078402483b705b606ec17e83370a66102401491c682df012405a81c30f0a05bc0bd81e10aee03b411c416f87624cfc00b416b8e3614343ac873311c2081444685f328a2555208ec56f0a1a1ccc1ad835302320d74296955b301902d60b58049016a0cec0c740b582d607843c280b502de0ebc754811d0042005a05ac16b00920ddc22e81e10e820e943c589150f7e1e1417d80b500420e4408e817d1a3e06ea0b5c32906d1054e180815a82430d3c9ee4029a60e5b2c20e841b005201d4ac381208277003c1da8332820b0634cd340ab820a05cc1818991025a642c00783b5066615b40f6815302761a6c10580ab02d607c40e0420b9922395415a4153820a05cc1818991025a642c00783b5066615b40f6869b0416054c655420b84160af4055c7330155082e181813b84d21a6c08d410582e60c0c4c8812d3216003c1da83330ada1a6c01781050276020c07b413b8eb2143409d8545272218d42df8b6e82772274483820f2a0e04ea0f6c32f321a405c72a8363005d05ce0f6839b02e665dcbfb86951f620cbcbfb871f337264341c097f70e5e04aa0f6c1730a660dbc8ba91a7074e5fda0b9c00f076a4e2a08bd7f7065e64347d8947504bd04161da815281e30ad40ff92e3122221f4cd5809c81d3138c270812481c323dc14b40dd8d3a13cc3208b9e817703a4845409b8176567200cc39f074e07f2002c005003100560b980f0802319a489e876e800b005419880111106012434580052baa0372002c01506620bf4ace80b500222084024868b0cf6026c2f9834930c21a7c983821b04460e6c070800505aa086413394e927ba4e0a04dc01505fa02d40088883009236ec32f8117002a0124010821911b60532008c83f00220864b6f814c8023005406f80490022138414284e3022e026c1a5884d0209004642680150022037c1988105820a0532008c01104aa00541ac8745053a15d4142811185fa617a082c26d065a633200ac015064e0a7400a821904520afc0a6406b824e479200ac14d05b208a4007824b0ebe005437d870f05ee350c1d9856d29da0d9c07881ed00d650841a095512cfe0d6c088825101ba0f6c238820b022e42ac84e8673298e1954d36406b91e2) (q (ReplayFast.packedGroup 6 0x15bcb3494af2f26182430380430b2d03666f589070f7e23f497b890310fa223c8e787151446359c6b582f50e6614342b7966912f614b430486070b2e166406c804281d70edc15540d5860600d4018404f84ca013a018c0310b0e0012064c3ef01a900c6002813102b214cc0c79875026e00c43d381dd0e0205c40649833017d0326105875f008a030c0854031831e61d42998151006205ba061c12b2ea6023c15f403182a2056409b81310a66063c3af803103b2030c09597530ac2023c38082bf0f3d030e0c79875018500c6299818f30ea056409b80310e021bec3af863f02620544bb9907f01870114085403182a2063cc3a813b02b214cc29f855b0346069401880c302da0114140903b1fc656547ad40318262054429981590ab6068c65181a50ac2115432a81cf026e063cc3a813b0a7e060c3cf816d008a0a040858031058606ec83f84fd01920bf420f842f02424ad4736812f0f761f2407587f70faa40ecb4a827b02c1060e0a8818f30ea14cc3ca804522e905460c7987506dd04de00080b8826305640c198e10aba5efc002833f026e06f40a89833013e04c4c0e84fd058d06f60229146826f07b429981590306156c28a8e6b000a06f429f8199032a410481491e51fde3db47de8f39026e55dc2ba90c0830706740f68533030608ce1db800483db0564299818f23ee4cb40ce818386de05be022914482b305a400240e19132240ca4f80e0829b049c01f412b812212e4ba940e5802a642c002409384ee5bac002404d841a001201fc30323d100ce6748a2d145e0422009c103140a281c084400f85f200d41644005809a003c00a8013007e2b541d1836f008a00cc026800f061200141c8802101020f7c56c8ae1059e0ae48a3857105ba0a140c182e28027003c0268013002a00fe026830f3146003a009c033001e0134002803f06120084040801315ee2bbc1628af4807f003c026801587220162007c005002a233c481887d10c6241440b866b0066003c049803f06ce64d4bd38a9316ba08040be81f10b9a2d0c1f289708127001400a88cf11fa480c007992f15d5003e0028015119e240c43e866b009a1c54019818f02560a1400780e5241a60346f68ad9008a2b8454d9488801f2b7c0958015029a013400783330ada00cc0c78093050a001438a858d15365224a21838a8257001400a866b009a003c467890310c6241440b803302562b7c01f814d324e2d14bd38a93168e08040be81f10b9a045c59b414d86ce001438a839b06d904ae026800f10fa223c002871500661ccc906980d06ba011475e83b305e60464c93856d261a2b82026c12b15ae00140268015119e240c43e920d16110136095804d160d04161b3882710fa105c191404d82562b5c1b380050e2a527c4818863104e21f490589710ea21ba41f285f30646595410098a5161900ce026802f330a0f7c026802f020a001432e8687029a4a2c512890512122b7c44187c1006644441d38595337900ce0198004809b001432e812b15ae1c840268b150d0e2894584404d806a1d7c002812b15ae498448288830cba00741ef868b05ce0b2ccd0959d050a040c148804c825705bc095815915c105be002839f10862b7c0528adc81fb03f40d4412b825605661cf8843000904ae0958015000a05bc0f68aeb02b23f7456c415995d60bdc66c828502b215e491c41ed95ba0014a4f88fd120e49043df81ed0ada160c2cb828509b2136ca458ad883db0014c4881592ee6000456c8275050905be0028deb120a220c410865d02560054888804109b2138ca45892c829b1c54002412b85020ddc0b6812b15ba0014a4f89090f8223f4920890310c61c7c1cf987325fe624498a80990de205640f194910a3904ae0028233244d036e0f882d4807f036c1b38005002a489c481887d104e218c3908755167a66b44b886e70dd21d441f2803f064617cc5ab820102fa173206dc005002a1cc406d411787ca02c2002c005122221f414e920d02990016002872f342a00142bb829c808b045cc87812b13220112095d90f022e04ac022c367008904ae1da812d267e14040f64117b21e0d9c022832f2fee1cbc08b8fb102de405c3499a23025505be08b97f70b0a0c0c99b825e805f1a9401740298d4a00a2082c6a502dd02d635280b4802f1a9400b4011820a004206ec0dd002102ae0558010803f007c008430986fa0042182c6a50609047e08f80108037006c00842ab8d4a0aaa157c6a5055d0bf6cab801085f7298c00840018002004217bc7890021008e011801085e7350c00842edb2ca0042171ca9700210b86352836083df07bc00842db8c4a004216cc41100210b56b938010858f43b400842bf8c9a00420efc1df00210aee825801083af075c00842b39efe0042129c2530021060e0c18010853f0a7c00842a5b16e0042143c6a513e90a0ecf4801084db4c240084269b402004212cc5c900210956a15801084975d6c00842458af60042121c3f5002108e6ae98010845b1a9482a42298d4a1f7a10dd059002108669e18010841f4eec008420ba5e60042102d303002107c6306801083c3186400841cb8c2e00420e1c61500210706365801083771b2400841b38d3a00420c7c69b0021063634c8010830f19cc008417d8cde00420bdc4f9002105de27a801082e713cc008415d89de00420a7c2ed0021) (ReplayFast.packedGroup 6 0x4c00a83a1001e00a400b830d346a243c96689130042642444182e10595008618683a102f200dc010827e803303ccc8480f6802f000c0148017003211440578681001e00540098029006612641f283a104e200bcd1a8911121e218c447883b275a037c034403389b2389c0078015005200be13880ed0281006600780150742004c0148009051e422411f400f802a0e841bb8003330a004c0148169001e1614c9b9a110f4207dc37d800909c6345484480f502ca08d400c83bb05ce00ecace880d03d602ea00cd19f2b06464c3f680c8801f003c0148019016a0024844828a803300541d086870eb6000ccc2802909c215e497a891311064aa42bc9263003202d407a401989c2002415b8f11028d00560018029002e0054001998505ce56741148f6b037e00a400b801303fa006401780370066090201bc50b0ae60252017c033048211240174033816a0024844826a805f18e4222857300125374057891310423e4c09485351ee1000e0098029005e000c10697d700660a4cb168240806b215411e4033805200bc00197d7041a00d2010c6310c720c041d0900d06f1004e01480970066022404e8021011600dc11780132fae00d201bc3010aea0842010c029006602240178037005e08bc01083390012031c7088d20806700a40198096806f00a400b4033813a083411786871c5e00b6488887d241900a60148041010600cc016803702910106019802d251623f490183a7332900ce016865d0dc256f438f8083052d00b638a8029055e6614041802d029219741d38305014e0e443b4963e805b00a432e9985055e00b43b689051206220c43180d30d160ea417391112b3a668426c82a30542002401983a700f100ce6788cff022e5b8a016c65d00ce00a4016865d0eda241441089b3008100a632e802909c20312014c2e7005e00a40b6853301ae08343af80830cba00cc06c80470ada15bcb468c2d19ce23bc64840478cba1db448387bf11fa4bdc0048681015e060407484410c623a3c7c484d909ce5194023849881d3235c9048d66808f002405782810902511415482470b323d4488f908f03ca011c124929881b319741068083005e00cc3b6890310c6035c00482e7005205b405786831f12136424b83e501620362041c083016a002406bc4e305ce1a2c7c440c599be1db2041c53f01ae00740b69985041a5f5c062808305f20adc175910481af00bccc283a8816b522c05784550aca1d840b49a390f421bec38080b5051203f206ac16d2fba5502069c02f330a08dc1d440cf800a07fc3998043029a004c0fe875b02d268442c286fb0a0e1c0411780cf02fa09640f985a502a663e2067c22f00120b94b6c83ef01aa46da026c0d50471010e0ff81ad0aea0024009822f1a3e21b445381f305da0d32009c0030a660024271998505ce4764ace8f6b0459003646d815a800700140048013041a03a415b80430b0e000c006856d0cbe0e7c0694043876e0834299804305260e7c8cd4043a10214cc021826b161e01343b382408087110c84085330cbe0a1c10185a51cad004e00985330012010c1358005009b08342c382870525010e00980c50a6600141068587056e002432f8f0500860a2c2218e568087002414380ce80270014021823f009a002427182bd0482083400940d39cae3c44774879b1e15013602683568087010c2b78571009a0a2a021c0d304d60ad400484e3073a0014106804281a70c840044003841a000a067c91904fd0036221844502f1000e127824d0482000c0064013873a010a004c38b0026033c0cb8009000a083409280d30b0e0454b16831681a7004c06781970012001410681250aea0adc074853323a900260028013019e065c01881150012040c0968125020e1ccc90588ed259a67fa004c013019e065c00480f90109002600980cf032e00c408a8125001210a408040098026033c0cb8733024a00c408a80d301ae07c446684050011034e0678013032e1d0c0188115031e168c069810681f30cf418b40d3860205aa009c013019e30a4069810302260e445d89227120621f407c41138026016207cc013019e30a4906838a81a7004c067839f0716034c6144013862e1c7c3b5890310fa66ac00983170e3e00c43b588fd25ee240c43e8127031e001404280f9076e5a342b6838b0a6651e48d083c3310103e663e99091905004e002802f041a004c18b885f0715033e07c890f0f7a044c06740f981f26482089c7150ed6033a07cc7390715033e0958113020e04c406780f8826304ac089810705fe1cec072956b020504ae00281070256040c19c993501f104ae1c581070e220c5a090c36f008a45ea084c18708fa10c2075c8050776469a030da5b00c102de18180b6818b0314beb8004818b00c4026803109c61384092802f0025010e09382b7027100d60758043006a0314044833d02110316b1684e1013a0e0c0624109811208241458039100d00d634f8109006a0012084c04301d600bc1aa925701120cf411040eb808600bc14b823f026605e4bea823d01d60012021c0430212001414b812110be4742090c2970e2a19741db84e110be2614d078d7b1b6104260218297067a324c6b98745000a0edcd138903239e65346be404384de036419e8ddb008628a40844035806a60aa021cddb1bd6241c3df88fd25ee240c44782f50e66))) (q (ReplayFast.packedGroup 6 0x1c01c920b1132229c024929b2071008e00f8021b212001c44c401f800600c400c83110026027418e8733011605b404b815502960c0484340198006063c00b80052d1a15b400983b72c861d140188167061e5bac1338019011a0a5c044809d012e055416f811d0d2e0c74399920d054e088c47988eb03c6208443d82d70a5a02ccaf04019802e001400180132c8600c400f802111320062010c005002e590c1948013003e226401099090516015413f4021803e205400280030026005c0c7968d0ada590c3a2803102f204f411f97a7241a039c475887b10aa699411e840501b5007e00b80052dd6195432192fd0006004cb21803110fa007c09e920d047d007e43180b107ca001c1458b7f2c060144004400790fa223c4318006803753541494017800a14cc00b80b900360dbc019401b8026000c0c783b50235005e00280b90026000c01882bd018e0884c84889910c6223c43e82b5000f483400340138026001411d80848027005c00980030062063c38a801b000a026c2b694430012061ca8380e111fa241c431887d25ee1efc9d9859709b2007c01096eb0caa69b41f289a70a323124373920a8043000c055401fa5fa02aa00dc0170026000c01882970ae2000c018829701ca39545de8dd32a0d005e00b9507120621f46b3920d1855005e0098003002e02ac0024017800a000c179856d00625bac97e86430caa541c070890710c621f43df859709b20054617920d1ae50056a4780b134de0022009c013002a301ca83890310fa48346734015802a004ca8388fd24825b7c61580a518590056009800300620a5c617950712060d9c43e98811ae5004e0028715000600c400a80130e66541c07088fd111e21f497b874f33fe011414b82ed10aa48346294013802a000c01880132a0e038447e887d25ee4e44373920b0655004e00a80130e2a000c01882971892510c180800901c20d9c082818710c6209c43e875112e208042f9965507ca17346d740158006063c018856d0ae215d4b4683868027000c018950701c223f443e92f700261b9c39993911a01004e38a874f24160e4c13c80a51815003e11980fb000606540d18189002e05ec007802123d1003e0d1823306860482006c533001208cc001818f0ebe004c006800f003e00540ce8291008a0dbc08491750f36042a00ac0af0026006cc498014803702bc00181870036019200ac003002a61840e09466802b012c00180af076a08cc018804506de005408580250586081200ac003037205fc00a82430839007e0078009001a14cc009801f015e08cc001818f0ebe01141b780270f36008c0f4817f033a077c97c80630496015c12a4023815e042c08481df052a008a013c0af0466000c16d81ef052a07a4011c1571cba069a00fc00d0466003c00480af0006061c78485330026012c156804506de06748ba875f0f36042c06190f91f3a0b04863400f8012003405785330026012c1da8003030e08cc3af806d00e2053c00f8f4f00460ab410e804506de06740c880bf04ca0784043800f0c7e00963ca9174801f5004007402380ea106c001814f00e208cc0c780310ebe097410b825b0196021c022879b0f2a18fc00a401f800601d402583b504661d0c01481c3288a105410d80272f6a4f74c5280870631003600485330026012c1da8003030e003400f801b04ae01d4014822b1ca23a7a00dc23327ba000c0c380312f125b740fd801b004a12041f09255010e07c42e6401f8e86063c4d5823116ee006a006c0090a660ed4119801f001a39740e981b92a9201140b6827d0215003600f80090a66004c1198003001a06d40e681912a82077c1b78156801b007c0048533002608cc006819d292e05ba006c009076a14cc009800d02da069a006c04b0006063c3af819b2d065004006401f846600242998045003d00860c3940103b60244047801a803f000c0c7801f068645d4036800326ae098c141401f8096004c1da80030466063c018875f06de01d420d8071000600540dc812f021638cc0844015a022007c1c3831f1dce15c480a8fe5282e55f2009c04b076a08cc001818f0ebe004c00a9445004207a40da817f0052008c015805f006701140b691448057008c001818702da06bc07181112b5e05ba011c003015e075c0d7804506de008a014c7430575008e01499dd004500a60578187090e0ac42e2824a804702bc891829504ca06ec8bd402180960054a228013076a08cc001818f0ebe005c0bd847b0912121c0d881a9038a47a40dd82c306de05b4466815705526774027401f84d6080c4cd82b4802f005c83c4015802a005e1a191e8802b0054009804b076a08cc3af907923d2005c0b6918c802f0b0c001817b015e008c75d81a92d86058c0e2845306de00ac0ab8212802b004c1da8003046607a40da8015035e05b40eb8ebb04e601148b740158332011409f40138006061c119818f00de01d404f81450026124c05782f102461e6c83c819902dd004e037804b0006061c0a29989017e08cc04f807500e60ed43af944500ee0fe413680870f361e5431f8045026a404418f400d834a02bc0d0800c801f56745f299391f460b04867400d8006069c0d5827d015a007c2414003800a00a400a800f00060032007c015002600a41d0800f002e0c34d1a890f259a20ec0109909006618b471b813c8067) (q (ReplayFast.packedGroup 6 0x4e00180070e2a003c005826900124fcc481887d001a0044712856d23d21cbc06e85772d2241f404c80050352482c1e18013038a46aa008c003000e1c54007800b04d200249f9890310fa00342b980210e5e06440d181a51c4a4a744908533208a3dc47f8807d06ce4182005c00d000a15b4010872f001e001c2f9801100160022008c003041e057410c82b304c2191c30e92e6801b1cbc003800d0c4e386c3c3400dae56001e002801b00220034000800704e2050411f91ad003a0ad4113809c803b001c1d8801c803700440068001000e15b411f80470a663ed400d91a6803b00bc1354011800e0e9c0018001001e0074004845102ba06cc00385770e721e2c488888f10fa007c286852b080a0044cd7401f800609a42f98c75027900760008007001a3aa409e85770e7200b43c5401b839a07540e9904500f63f0a000c00f00060014000801d0033000c10a80aa801b0e9c003c029000e00fc0134007805200640068007281a0012003c019000e144c011400780060064006801b003e00d429980070ec206cc22d817d08620fec2e8802303ea145408f804a800f000c0be81b302e6072c003402380320034d088004803f007c011801b285e002200fc0030032003400d845b036600243b082530e8e0b6401285090e66007c01a808728aa500c205856d10fe17cc020805d000a21ec152840502fe14bc06081930232545a00fc0030e8e094c22d81b30ec205f4026825903e210c437d82a505aa07e425d828d014668a2006c0030036002400c801f004a00e44368023031a003402140398006009400f801b00124fbc01a817d10da008c3a381f1054a0b54b7f82510b99006e00280190f42003a00cc0250e3214cc00d83290032013c1ae80393019013e01b9446800f001c05b404b800e033a021c0070085012600380ea808f001c0784045800e0522020c007066900fe00384368077001c4654037800e0c0a01ac00705c900ce0038d088063001c627402b800e32d2014c007045d009e003821e804b001c0ff4023800e07ca00fc0070359006e00381748033001c0ad4017800e3652007c007002e001c00d800f000a0c0c9b98b8b2f820024299801900b6483c02c88fd240664bc00397c10012483c48387bf120621f4334871502d235e453b8d9509b60b448f4904529a2167c1f581a300fa32d406681e51fe22abcaca83511c1601841748207310900660038005001e2e2c29997c1001205a49b9801b060615d42bb81ad1ae247a47908f25208a483c33487330a1201f402c89031eaa0c6c0ce8e0b0031006e0038303003614cc7b84017801e005a00dc007060614cc02c81a523d1006600383032539004e0099030802f0c0c99a4013b0de3fca007c007001e004c0d180588027001c007858b000a05a429f801f0026046400c85331d0a0c0c02c81a5208a3fc47b8807d003641843f796a906520d7ccef4013800e00141818013002e071c7e8818b2061005e0038013060668dc0038019000a0c0c0e98017003e008c0d481430b1640140d4800300a637dc14f80fe8047001c18185330042068c7f84021800e016200fc0070606006494e4017800e0c0c2998017231a067c7f94017800e069402c4013802e007c0038303000a0744009401f800e0c0cd1b401b80fa03bc3e987f92d2e057c14083770039005e00380050606005c0e390310322016200bc00700b2006c00b8533000e069401f40178a66001c00c830320f6001c086801903520c0c8228007060602cc00c8f2f1ee2001c077807f0606005c29f85652ae6058400482810ffa469c3f183c5059a3adcace90e92bc6476200dc007000a0c0c0e99a368033001c007819d00b1005e003858a802714cc7e1400f800e14cc01f400182d21614000400d81020bea005c6691741001e002800d002e024c0058013000e022c04b81c92419001e00696430006063c005823323ee15b4009832900620c7438c8733001e0bbc18381790072001c9058899114e01249f09038801f000c006800b002600c400b809300420904007883d2dbe04f2007c003031e0034005823323ee15b400987450062223cca58034801b002c00b8013000600c40728133003200341108021018d003600d8465000a005c00980e50016000c01881330ade14cc011801f001a003c8c7401f8036007c011c0130032000c0c7811a803f11940028533001a1e6c00791908037006c00b801301ca0e740058003006204cc2b78533024e46848f2879b23d10066002800b0026000c018801701ca04cc2b785330031006e0028017002603940058003006204cc2b7853305a6022c00d80198b12012c035400b80260274002800b1132004c00180310032005c072801304490066042823f32120a2a005c87d3356000c0098005010a218c38c8017050200c411f828b05320a6c0a0850b247a3f345bf960306ce041406881e7084e1d44124800a802f005c00296430026000c0c78023051600c411f982b003e580c26f84d92d1a15b438c84492012642444c923d03ca079c0f1801905360a6407a8533076e05b406a814120a202f4082810f31d6081c8bc901a8047007c00c8003002e0014b2180130062008c14980210481008e00980030062008c09e80030062004c01192e901ed008e00f8003031e005c002968d0ada004cb21832900460bbc18387190e66) (ReplayFast.packedGroup 3 0x1b8007001e002c0018001008a004ca83890310fa482c018400380061cc439980050016003c003802100020114006803d2a0e0024481818702ba11444318015002d0036398878e800b001400180ab000e003c005800d008a0044009c0032a0e240c43e87150ffe61ec00485f304d10046019803b0055003600780190a660122005c00f0942008400685730aee00140058195033206140ce8ff31ee6411c03e80ef02c21fec3fe87f10fc623a4b7d9031036e3f1a005c003000e1c54007800b04d200249f9890510d219a4006856d00421cbc008907d2f923cac2ca817700263dcc23b80a9088218c412280a1289d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37945 : (runProg 6 (evenMask 217) (s37945,get4 s37945 0) p37945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h30 h32 h44 h46 h48 h60 h64 h78 h87 h90 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37945 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3483,(R Z7226 u64 64),(R u1 Z4 1)⟩,⟨Z864,Z4418,Z864,Z864⟩,⟨(R Z1763 u106 106),(R Z5325 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2678,(R Z6010 u44 44),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z187 1),Z3708,(R Z7488 u64 64),(R u1 Z187 1)⟩,⟨Z1076,Z4636,Z1076,Z1076⟩,⟨Z1955,(R Z5445 u107 107),Z1955,Z1955⟩,⟨(R u117 Z2789 117),Z6418,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3875,(R Z7643 u30 30),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z4965 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2080 u112 112),(R Z5551 u107 107),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2937 121),Z6646,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4187,(R Z7732 u64 64),(R u78 Z679 78)⟩,⟨Z1473,Z5090,Z1473,Z1473⟩,⟨Z2418,Z5730,Z2418,Z2418⟩,⟨Z3208,Z6965,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,(R Z7264 u64 64),(R u65 Z29 65)⟩,⟨(R Z916 u90 90),Z4512,(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1822 4),(R Z5357 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2716 u124 124),Z6138,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z253 u14 14),Z3756,Z7533,(R Z253 u14 14)⟩,⟨Z1116,Z4696,Z1116,Z1116⟩,⟨Z1977,(R Z5467 u106 106),Z1977,Z1977⟩,⟨(R u117 Z2844 117),(R Z6474 u44 44),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4058 u15 15) u90 90),Z7670,(R Z518 u15 15)⟩,⟨Z1308,(R Z4998 u15 15),Z1308,Z1308⟩,⟨(R Z2161 u46 46),Z5580,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2953 57),(R (R Z6685 u44 44) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4289 u90 90),(R (R Z7787 u44 44) u46 46),(R u78 Z696 78)⟩,⟨(R u32 Z1557 32),Z5110,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2507,(R Z5778 u106 106),Z2507,Z2507⟩,⟨Z3259,Z6989,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3595,(R (R Z7388 u44 44) u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),Z4548,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,(R (R Z5377 u90 90) u106 106),Z1871,Z1871⟩,⟨(R u117 Z2740 117),(R Z6274 u44 44),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z332 u87 87),Z3789,Z7579,(R Z332 u87 87)⟩,⟨(R u23 Z1135 23),(R Z4907 u15 15),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2012,Z5494,Z2012,Z2012⟩,⟨Z2898,(R Z6514 u44 44),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z563 4),(R Z4098 u15 15),(R Z7689 u30 30),(R u4 Z563 4)⟩,⟨Z1370,(R (R Z5019 u15 15) u106 106),Z1370,Z1370⟩,⟨Z2308,(R Z5671 u106 106),Z2308,Z2308⟩,⟨(R u57 Z3015 57),Z6742,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z741,Z4328,(R (R Z7823 u44 44) u46 46),Z741⟩,⟨(R u32 Z1611 32),(R Z5151 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2585,(R Z5809 u107 107),Z2585,Z2585⟩,⟨Z3339,(R Z7029 u44 44),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3647,(R Z7444 u30 30),(R u68 Z163 68)⟩,⟨(R u68 Z1015 68),(R Z4592 u107 107),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1917 117),(R Z5408 u90 90),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2757 53),Z6354,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3835,Z7620,(R u68 Z372 68)⟩,⟨(R u23 Z1186 23),(R (R Z4944 u15 15) u90 90),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u48 Z2038 48),Z5528,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2917 57),(R Z6558 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4134,(R Z7713 u44 44),(R (R Z621 u14 14) u15 15)⟩,⟨(R u60 Z1398 60),(R Z5050 u15 15),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2347,Z5703,Z2347,Z2347⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6847 u30 30) u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z757,Z4376,(R Z7841 u64 64),Z757⟩,⟨(R u65 Z1703 65),Z5179,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,Z5864,Z2645,Z2645⟩,⟨Z3385,Z7120,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R Z7234 u46 46),(R u1 Z15 1)⟩,⟨Z879,Z4472,Z879,Z879⟩,⟨Z1782,(R (R Z5330 u90 90) u106 106),Z1782,Z1782⟩,⟨(R u60 Z2684 60),Z6042,(R u60 Z2684 60),(R u60 Z2684 60)⟩⟩,⟨⟨(R u65 Z207 65),Z3715,(R Z7502 u30 30),(R u65 Z207 65)⟩,⟨Z1099,Z4674,Z1099,Z1099⟩,⟨Z1963,Z5450,Z1963,Z1963⟩,⟨(R u53 Z2809 53),(R Z6430 u44 44),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3879,(R (R Z7648 u30 30) u46 46),(R u65 Z431 65)⟩,⟨(R u57 Z1250 57),(R (R Z4970 u15 15) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2086 57),(R Z5558 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2941 121),(R Z6658 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4258 u90 90),(R (R Z7750 u30 30) u46 46),(R u78 Z684 78)⟩,⟨Z1496,Z5094,Z1496,Z1496⟩,⟨Z2447,Z5745,Z2447,Z2447⟩,⟨(R Z3233 u64 64),(R Z6972 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,(R (R Z7283 u44 44) u46 46),(R u65 Z33 65)⟩,⟨Z945,(R Z4519 u107 107),Z945,Z945⟩,⟨(R u4 Z1834 4),(R Z5362 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2722 53),(R Z6166 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z264,Z3761,(R Z7556 u64 64),Z264⟩,⟨Z1120,Z4706,Z1120,Z1120⟩,⟨Z1986,(R Z5472 u106 106),Z1986,Z1986⟩,⟨(R Z2880 u64 64),Z6486,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z531,(R Z4066 u15 15),Z7675,Z531⟩,⟨Z1341,(R (R Z5003 u15 15) u107 107),Z1341,Z1341⟩,⟨Z2207,(R Z5653 u106 106),Z2207,Z2207⟩,⟨(R u121 Z2977 121),(R Z6694 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4296 u90 90),(R Z7791 u46 46),(R u78 Z700 78)⟩,⟨(R u23 Z1564 23),(R Z5128 u106 106),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5784 u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3292,Z7003,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3615,Z7400,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4556 u106 106) u107 107),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),(R (R Z5382 u90 90) u107 107),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2744 117),(R Z6310 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3803,(R Z7584 u46 46),(R u4 Z340 4)⟩,⟨(R u23 Z1141 23),(R (R Z4912 u15 15) u107 107),(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨Z2021,Z5499,Z2021,Z2021⟩,⟨Z2902,(R Z6519 u46 46),Z2902,Z2902⟩⟩,⟨⟨(R u68 Z581 68),(R Z4107 u15 15),(R Z7694 u30 30),(R u68 Z581 68)⟩,⟨Z1375,(R (R Z5025 u15 15) u107 107),Z1375,Z1375⟩,⟨(R Z2319 u46 46),(R Z5678 u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u60 Z3061 60),Z6812,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z745,Z4340,(R Z7827 u46 46),Z745⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5156 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2607,(R Z5816 u107 107),Z2607,Z2607⟩,⟨Z3353,Z7034,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3675,(R Z7451 u30 30),(R u68 Z167 68)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R Z4606 u107 107),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1928,(R Z5417 u90 90),Z1928,Z1928⟩,⟨(R u53 Z2761 53),Z6377,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3854,(R (R Z7626 u44 44) u64 64),(R u68 Z379 68)⟩,⟨(R u32 Z1193 32),(R (R Z4950 u15 15) u90 90),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u48 Z2050 48),Z5534,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2922 57),Z6577,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4154 u107 107),(R Z7719 u46 46),(R u78 Z629 78)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z5073 u90 90),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u78 Z2394 78),(R Z5709 u106 106),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6869 u44 44),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z785 78),(R Z4383 u106 106),(R (R (R Z7845 u44 44) u46 46) u64 64),(R u78 Z785 78)⟩,⟨Z1720,Z5188,Z1720,Z1720⟩,⟨Z2660,Z5923,Z2660,Z2660⟩,⟨Z3417,(R (R Z7136 u30 30) u64 64),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R Z7243 u44 44),(R u65 Z21 65)⟩,⟨Z888,(R Z4480 u107 107),Z888,Z888⟩,⟨Z1797,(R Z5335 u90 90),Z1797,Z1797⟩,⟨Z2696,Z6070,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z214 65),Z3721,(R Z7508 u46 46),(R u65 Z214 65)⟩,⟨Z1104,Z4680,Z1104,Z1104⟩,⟨Z1968,(R Z5455 u107 107),Z1968,Z1968⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z6453 u30 30),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨Z456,Z3883,Z7654,Z456⟩,⟨(R u121 Z1276 121),(R Z4975 u15 15),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2102 57),Z5564,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2945 121),(R Z6669 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4270 u90 90),(R (R (R Z7762 u30 30) u44 44) u64 64),(R u78 Z688 78)⟩,⟨(R u78 Z1534 78),Z5100,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2451 u112 112),(R (R Z5757 u106 106) u107 107),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3242,Z6979,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3575,(R (R Z7289 u46 46) u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z964 u87 87),Z4524,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1853 68),(R Z5367 u90 90),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2728 53),Z6182,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z277,Z3776,(R (R Z7563 u46 46) u64 64),Z277⟩,⟨Z1125,Z4716,Z1125,Z1125⟩,⟨Z2000,(R Z5477 u107 107),Z2000,Z2000⟩,⟨(R Z2885 u64 64),(R Z6493 u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4076 u15 15),(R Z7680 u44 44),(R Z544 u107 107)⟩,⟨Z1347,(R Z5008 u15 15),Z1347,Z1347⟩,⟨Z2215,Z5659,Z2215,Z2215⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z6710 u64 64),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4308 u90 90),(R Z7803 u44 44),(R u78 Z704 78)⟩,⟨Z1591,Z5137,Z1591,Z1591⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5791 u107 107),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7018 u46 46),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3620,(R Z7424 u30 30),(R u4 Z152 4)⟩,⟨(R u68 Z999 68),(R Z4572 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1900 117),(R Z5391 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2749 117),Z6326,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3826,(R Z7588 u30 30),(R u4 Z347 4)⟩,⟨(R u23 Z1149 23),(R Z4919 u15 15),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2026,Z5505,Z2026,Z2026⟩,⟨Z2906,(R Z6530 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z589 68),(R Z4116 u15 15),Z7699,(R u68 Z589 68)⟩,⟨Z1388,(R Z5032 u15 15),Z1388,Z1388⟩,⟨Z2323,Z5685,Z2323,Z2323⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6824 u44 44),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z749,Z4350,(R Z7832 u64 64),Z749⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5161 u107 107),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2611,Z5830,Z2611,Z2611⟩,⟨Z3372,(R Z7052 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3683,(R Z7463 u44 44),(R u68 Z171 68)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R Z4615 u107 107),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z1940,Z5423,Z1940,Z1940⟩,⟨(R u117 Z2781 117),(R Z6386 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3861,(R Z7632 u64 64),(R u1 Z395 1)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z4955 u15 15),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2060,Z5541,Z2060,Z2060⟩,⟨(R u57 Z2928 57),(R Z6610 u44 44),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4170,(R Z7724 u44 44),(R u78 Z634 78)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R Z5078 u90 90) u106 106),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u48 Z2403 48),(R Z5716 u106 106),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3196,(R (R Z6877 u44 44) u64 64),Z3196,Z3196⟩⟩,⟨⟨Z833,Z4392,(R (R Z7851 u46 46) u64 64),Z833⟩,⟨Z1734,(R Z5315 u90 90),Z1734,Z1734⟩,⟨Z2665,Z5970,Z2665,Z2665⟩,⟨Z3425,(R (R Z7166 u44 44) u64 64),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3534,(R Z7248 u30 30),(R u65 Z25 65)⟩,⟨(R Z911 u90 90),Z4500,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1815 u107 107),(R Z5352 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2705,(R Z6086 u46 46),Z2705,Z2705⟩⟩,⟨⟨Z228,Z3737,Z7520,Z228⟩,⟨Z1110,Z4690,Z1110,Z1110⟩,⟨Z1973,Z5462,Z1973,Z1973⟩,⟨(R u117 Z2833 117),Z6462,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z493,(R Z3911 u90 90),Z7661,Z493⟩,⟨(R Z1282 u90 90),(R (R Z4992 u15 15) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5575,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R (R Z6674 u44 44) u46 46),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4276 u90 90) u106 106),(R Z7781 u64 64),(R u78 Z692 78)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5105 u106 106),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R Z5763 u106 106),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3246,Z6985,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3589,(R Z7342 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z969 u87 87),Z4540,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1860 68),(R Z5372 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),(R Z6214 u44 44),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z322,Z3783,(R Z7574 u46 46),Z322⟩,⟨(R u23 Z1130 23),Z4731,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z2007,Z5483,Z2007,Z2007⟩,⟨Z2894,Z6502,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4086 u15 15) u107 107),(R (R Z7684 u46 46) u64 64),(R u4 Z551 4)⟩,⟨Z1361,(R (R Z5013 u15 15) u106 106),Z1361,Z1361⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R Z5666 u106 106),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨(R u57 Z3011 57),Z6725,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z737,(R Z4312 u90 90),(R Z7819 u46 46),Z737⟩,⟨(R (R Z1600 u87 87) u96 96),Z5146,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2576,(R Z5802 u107 107),Z2576,Z2576⟩,⟨Z3321,Z7025,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3641,Z7436,(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R Z4585 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),(R Z5396 u90 90),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2753,Z6342,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z361 68),Z3830,(R Z7601 u46 46),(R u68 Z361 68)⟩,⟨(R u23 Z1153 23),(R (R Z4940 u15 15) u90 90),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2030,(R Z5523 u107 107),Z2030,Z2030⟩,⟨Z2910,(R Z6546 u30 30),Z2910,Z2910⟩⟩,⟨⟨Z599,(R Z4126 u90 90),(R Z7704 u64 64),Z599⟩,⟨Z1392,(R Z5043 u15 15),Z1392,Z1392⟩,⟨Z2342,Z5696,Z2342,Z2342⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6833,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z753,Z4362,(R (R Z7836 u44 44) u64 64),Z753⟩,⟨(R u65 Z1692 65),Z5168,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z5837,Z2623,Z2623⟩,⟨Z3378,(R Z7108 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z175,Z3691,(R (R Z7479 u44 44) u46 46),Z175⟩,⟨(R u117 Z1059 117),(R Z4620 u107 107),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1949 u46 46),Z5429,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2785 117),Z6406,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3866,(R Z7638 u44 44),(R u1 Z404 1)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z4960 u15 15),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2072,(R Z5546 u106 106),Z2072,Z2072⟩,⟨(R u121 Z2932 121),(R Z6626 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z639,Z4176,(R Z7728 u46 46),Z639⟩,⟨(R Z1469 u30 30),(R Z5084 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u48 Z2409 48),(R Z5724 u107 107),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3200,Z6934,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z849 65),Z4413,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,(R Z5319 u90 90),Z1750,Z1750⟩,⟨(R u60 Z2671 60),Z5994,(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3443,Z7216,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R Z7228 u30 30),(R u1 Z5 1)⟩,⟨Z871,Z4420,Z871,Z871⟩,⟨(R Z1764 u106 106),(R Z5326 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u60 Z2680 60),(R Z6014 u46 46),(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u1 Z188 1),Z3710,Z7495,(R u1 Z188 1)⟩,⟨Z1088,Z4644,Z1088,Z1088⟩,⟨Z1959,Z5446,Z1959,Z1959⟩,⟨Z2806,Z6422,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z427 65),Z3876,(R Z7644 u30 30),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),(R Z4967 u15 15),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2081 u112 112),(R Z5554 u107 107),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2938 121),(R Z6650 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4188,(R Z7735 u30 30),(R u78 Z680 78)⟩,⟨Z1476,Z5091,Z1476,Z1476⟩,⟨Z2441,Z5731,Z2441,Z2441⟩,⟨Z3209,(R Z6967 u46 46),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,(R Z7277 u64 64),(R u65 Z30 65)⟩,⟨Z917,(R Z4513 u106 106),Z917,Z917⟩,⟨(R u4 Z1825 4),(R Z5358 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2717 u124 124),Z6145,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z254 u14 14),Z3758,(R Z7538 u64 64),(R Z254 u14 14)⟩,⟨Z1117,Z4702,Z1117,Z1117⟩,⟨Z1981,(R Z5468 u106 106),Z1981,Z1981⟩,⟨(R u117 Z2846 117),(R Z6477 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4059 u15 15) u90 90),(R Z7672 u64 64),(R Z519 u15 15)⟩,⟨(R Z1310 u30 30),(R Z5000 u15 15),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5582,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u57 Z2954 57),(R (R Z6686 u44 44) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4290 u90 90),(R Z7788 u44 44),(R u78 Z697 78)⟩,⟨(R u32 (R u23 Z1558 23) 32),Z5111,(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5779 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3260,(R Z6991 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3596,(R Z7389 u44 44),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),Z4550,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1874 53),(R (R Z5378 u90 90) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),Z6294,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z334,Z3792,Z7581,Z334⟩,⟨(R u23 Z1136 23),(R Z4909 u15 15),(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨Z2013,Z5495,Z2013,Z2013⟩,⟨Z2899,(R Z6515 u44 44),Z2899,Z2899⟩⟩,⟨⟨(R u68 Z574 68),(R Z4104 u15 15),(R Z7691 u30 30),(R u68 Z574 68)⟩,⟨Z1372,(R (R Z5020 u15 15) u106 106),Z1372,Z1372⟩,⟨Z2310,(R Z5672 u107 107),Z2310,Z2310⟩,⟨(R u121 Z3036 121),Z6781,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z742,(R Z4330 u106 106),(R Z7824 u44 44),Z742⟩,⟨(R u32 Z1612 32),(R Z5152 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2601,(R Z5810 u107 107),Z2601,Z2601⟩,⟨Z3341,(R (R Z7030 u44 44) u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3651,(R Z7447 u30 30),(R u68 Z164 68)⟩,⟨(R u68 Z1016 68),(R Z4598 u107 107),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1919,(R Z5411 u90 90),Z1919,Z1919⟩,⟨(R u53 Z2758 53),Z6358,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3837,(R Z7622 u64 64),(R u68 Z373 68)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R (R Z4946 u15 15) u90 90),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨(R u48 Z2044 48),Z5530,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2918 57),(R Z6562 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4142,Z7715,(R u78 Z626 78)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R Z5052 u15 15),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨Z2382,Z5704,Z2382,Z2382⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6850,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z758,Z4380,(R Z7842 u64 64),Z758⟩,⟨Z1706,Z5181,Z1706,Z1706⟩,⟨Z2648,Z5865,Z2648,Z2648⟩,⟨Z3386,(R Z7123 u44 44),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3500,(R Z7237 u64 64),(R u1 Z17 1)⟩,⟨Z882,(R Z4474 u106 106),Z882,Z882⟩,⟨Z1787,(R (R Z5331 u90 90) u107 107),Z1787,Z1787⟩,⟨Z2689,Z6058,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z208 65),Z3716,Z7503,(R u65 Z208 65)⟩,⟨(R Z1100 u30 30),Z4676,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1964,Z5452,Z1964,Z1964⟩,⟨(R u53 (R u23 Z2810 23) 53),Z6442,(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨Z436,Z3880,(R Z7649 u30 30),Z436⟩,⟨(R u57 Z1253 57),(R Z4971 u15 15),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2089 57),Z5560,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2942 121),Z6661,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4260 u90 90),(R (R Z7754 u30 30) u44 44),(R u78 Z685 78)⟩,⟨Z1497,Z5096,Z1497,Z1497⟩,⟨(R (R Z2448 u107 107) u112 112),Z5748,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨(R Z3234 u64 64),Z6973,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,(R Z7284 u44 44),(R u65 Z34 65)⟩,⟨Z947,(R Z4520 u107 107),Z947,Z947⟩,⟨(R u4 Z1837 4),(R (R Z5363 u90 90) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2724 53),Z6170,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3762,(R (R Z7557 u44 44) u46 46),(R u78 Z268 78)⟩,⟨Z1121,Z4707,Z1121,Z1121⟩,⟨Z1990,(R Z5473 u107 107),Z1990,Z1990⟩,⟨(R Z2881 u64 64),(R Z6489 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z540,(R Z4068 u15 15),(R Z7677 u64 64),Z540⟩,⟨Z1342,(R Z5004 u15 15),Z1342,Z1342⟩,⟨(R Z2210 u44 44),(R Z5654 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R Z6700 u46 46) u64 64),(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R (R Z2998 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4298 u90 90),(R (R Z7793 u46 46) u64 64),(R u78 Z701 78)⟩,⟨Z1566,(R Z5129 u107 107),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5785 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7005 u46 46),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3616,(R Z7410 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),(R Z4560 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1887 53),(R (R Z5386 u90 90) u107 107),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2745 117),Z6314,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3806,Z7585,(R u4 Z341 4)⟩,⟨(R u23 Z1143 23),(R Z4913 u15 15),(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨Z2022,Z5501,Z2022,Z2022⟩,⟨Z2903,Z6522,Z2903,Z2903⟩⟩,⟨⟨(R u68 Z583 68),(R Z4108 u15 15),(R Z7695 u30 30),(R u68 Z583 68)⟩,⟨Z1377,(R (R Z5027 u15 15) u107 107),Z1377,Z1377⟩,⟨(R Z2320 u46 46),(R Z5679 u107 107),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z6819 u30 30),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z746,Z4345,(R (R Z7829 u46 46) u64 64),Z746⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5157 u107 107),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2608,Z5824,Z2608,Z2608⟩,⟨Z3355,(R Z7035 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3677,(R (R Z7452 u30 30) u64 64),(R u68 Z168 68)⟩,⟨(R u53 Z1032 53),(R Z4608 u107 107),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1931,Z5419,Z1931,Z1931⟩,⟨(R u53 Z2762 53),Z6378,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z387,Z3858,(R Z7627 u46 46),Z387⟩,⟨(R u32 Z1197 32),(R (R Z4951 u15 15) u90 90),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2053,Z5537,Z2053,Z2053⟩,⟨(R u57 Z2925 57),(R Z6582 u44 44),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4156 u107 107),Z7720,(R u78 Z631 78)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z5074 u90 90),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5712 u106 106),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6873 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z786 78),(R Z4384 u106 106),(R (R Z7847 u44 44) u64 64),(R u78 Z786 78)⟩,⟨Z1723,Z5189,Z1723,Z1723⟩,⟨Z2661,Z5954,Z2661,Z2661⟩,⟨Z3418,(R Z7141 u46 46),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,(R Z7244 u46 46),(R u65 Z22 65)⟩,⟨Z891,Z4484,Z891,Z891⟩,⟨Z1803,(R Z5336 u90 90),Z1803,Z1803⟩,⟨Z2698,Z6077,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z218 65),Z3722,Z7510,(R u65 Z218 65)⟩,⟨Z1105,Z4686,Z1105,Z1105⟩,⟨Z1970,Z5456,Z1970,Z1970⟩,⟨(R u53 Z2820 53),(R Z6454 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3884,(R Z7655 u44 44),(R Z461 u14 14)⟩,⟨(R u121 Z1277 121),(R Z4977 u15 15),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),Z5565,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2946,(R Z6670 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z689 78),(R Z4271 u90 90),(R Z7775 u64 64),(R u78 Z689 78)⟩,⟨Z1535,Z5101,Z1535,Z1535⟩,⟨(R (R Z2452 u107 107) u112 112),(R (R Z5759 u106 106) u107 107),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3243,(R Z6981 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3577,(R Z7292 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z966 u87 87),Z4532,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1854 68),(R Z5368 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),Z6202,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z281,Z3778,(R Z7566 u64 64),Z281⟩,⟨Z1126,Z4718,Z1126,Z1126⟩,⟨Z2001,(R Z5479 u107 107),Z2001,Z2001⟩,⟨Z2891,(R Z6494 u30 30),Z2891,Z2891⟩⟩,⟨⟨(R Z545 u107 107),(R Z4078 u15 15),(R (R Z7681 u44 44) u64 64),(R Z545 u107 107)⟩,⟨Z1349,(R Z5010 u15 15),Z1349,Z1349⟩,⟨(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),Z5661,(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124)⟩,⟨(R u60 (R u57 Z3002 57) 60),Z6716,(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z733,(R Z4309 u90 90),(R (R Z7808 u44 44) u46 46),Z733⟩,⟨Z1592,Z5140,Z1592,Z1592⟩,⟨Z2560,(R Z5792 u107 107),Z2560,Z2560⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7021 u64 64),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3621,(R Z7429 u44 44),(R u4 Z154 4)⟩,⟨(R u68 Z1002 68),(R Z4574 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),(R Z5392 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2750 117),(R Z6330 u44 44),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3827,(R (R Z7592 u30 30) u44 44),(R u4 Z351 4)⟩,⟨(R u23 Z1150 23),(R Z4920 u15 15),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2027,Z5508,Z2027,Z2027⟩,⟨Z2907,(R Z6534 u30 30),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z590 68),(R Z4118 u15 15),(R Z7700 u44 44),(R u68 Z590 68)⟩,⟨Z1389,(R Z5034 u15 15),Z1389,Z1389⟩,⟨Z2325,Z5686,Z2325,Z2325⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6825 u46 46),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z750,Z4352,(R (R Z7833 u44 44) u46 46),Z750⟩,⟨(R u1 Z1663 1),(R Z5163 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z5831,Z2613,Z2613⟩,⟨Z3373,(R Z7077 u44 44),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3684,(R Z7467 u64 64),(R u68 Z172 68)⟩,⟨(R u53 Z1043 53),(R Z4616 u107 107),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1943,Z5425,Z1943,Z1943⟩,⟨(R u117 Z2782 117),Z6394,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3862,(R Z7633 u30 30),(R u1 Z396 1)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z4956 u15 15) u106 106),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2062,(R (R Z5542 u106 106) u107 107),Z2062,Z2062⟩,⟨(R u57 Z2929 57),(R Z6614 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4172,(R Z7725 u44 44),(R u78 Z635 78)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5079 u90 90) u107 107),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u48 Z2404 48),(R Z5717 u107 107),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3197,(R (R Z6880 u46 46) u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z840 65),Z4398,(R Z7852 u64 64),(R u65 Z840 65)⟩,⟨Z1735,(R Z5316 u90 90),Z1735,Z1735⟩,⟨Z2666,Z5974,Z2666,Z2666⟩,⟨Z3427,(R (R Z7169 u46 46) u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,(R (R Z7252 u30 30) u44 44),(R u65 Z26 65)⟩,⟨Z913,Z4509,Z913,Z913⟩,⟨(R Z1816 u107 107),(R (R Z5353 u90 90) u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2713 u124 124),(R Z6098 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R Z249 u14 14),Z3738,(R Z7521 u64 64),(R Z249 u14 14)⟩,⟨Z1113,Z4691,Z1113,Z1113⟩,⟨Z1974,Z5463,Z1974,Z1974⟩,⟨(R u117 Z2834 117),Z6469,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z509,Z3950,(R Z7663 u46 46),Z509⟩,⟨Z1291,(R (R Z4993 u15 15) u107 107),Z1291,Z1291⟩,⟨(R (R Z2158 u44 44) u46 46),Z5576,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z6677 u44 44),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4278 u90 90) u107 107),(R Z7782 u44 44),(R u78 Z693 78)⟩,⟨Z1553,(R Z5106 u107 107),Z1553,Z1553⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R Z5764 u106 106),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3247,Z6986,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3591,(R Z7348 u44 44),(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,Z4545,Z970,Z970⟩,⟨(R u68 Z1862 68),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),Z6250,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z328 u87 87),Z3784,Z7576,(R Z328 u87 87)⟩,⟨(R u23 Z1131 23),Z4732,(R u23 Z1131 23),(R u23 Z1131 23)⟩,⟨Z2008,Z5484,Z2008,Z2008⟩,⟨Z2895,Z6509,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4088 u15 15) u107 107),(R Z7686 u64 64),(R u4 Z554 4)⟩,⟨Z1363,(R (R Z5015 u15 15) u106 106),Z1363,Z1363⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z5667 u106 106),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨(R u57 Z3012 57),(R Z6726 u44 44),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z738,Z4314,Z7820,Z738⟩,⟨(R (R Z1601 u87 87) u96 96),Z5147,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2579,(R Z5803 u107 107),Z2579,Z2579⟩,⟨Z3323,(R Z7026 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3642,(R Z7439 u44 44),(R u68 Z160 68)⟩,⟨(R u68 Z1010 68),(R Z4586 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1911 117),(R Z5403 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2754 53),(R Z6346 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3831,(R Z7604 u64 64),(R u68 Z365 68)⟩,⟨(R u23 Z1154 23),(R (R Z4941 u15 15) u90 90),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u48 Z2032 48),Z5524,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2911,(R (R Z6549 u30 30) u44 44),Z2911,Z2911⟩⟩,⟨⟨Z618,(R Z4128 u90 90),(R Z7708 u46 46),Z618⟩,⟨Z1393,(R Z5045 u15 15),Z1393,Z1393⟩,⟨Z2344,Z5697,Z2344,Z2344⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6834 u44 44),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z754,Z4364,(R Z7837 u46 46),Z754⟩,⟨(R u65 Z1694 65),Z5170,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z5856,Z2634,Z2634⟩,⟨Z3380,Z7109,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3692,(R (R Z7482 u44 44) u64 64),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),Z4626,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1951,Z5430,Z1951,Z1951⟩,⟨(R u117 Z2786 117),Z6407,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3868,(R Z7639 u46 46),(R u65 Z415 65)⟩,⟨(R Z1234 u96 96),(R Z4961 u15 15),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2077 u112 112),(R Z5547 u106 106),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z2933 121),Z6630,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z640,Z4182,(R (R Z7729 u46 46) u64 64),Z640⟩,⟨(R Z1470 u30 30),(R Z5086 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2412,Z5726,Z2412,Z2412⟩,⟨Z3205,(R Z6941 u44 44),Z3205,Z3205⟩⟩,⟨⟨(R u65 Z851 65),Z4414,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u106 106),(R Z5321 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u60 Z2674 60),Z5998,(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3445,(R Z7217 u30 30),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,Z7229,(R u1 Z9 1)⟩,⟨Z873,Z4469,Z873,Z873⟩,⟨Z1765,(R Z5328 u90 90),Z1765,Z1765⟩,⟨(R u60 Z2681 60),Z6018,(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R u1 Z193 1),Z3712,(R Z7500 u64 64),(R u1 Z193 1)⟩,⟨(R Z1097 u30 30),Z4646,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1961,Z5448,Z1961,Z1961⟩,⟨(R u53 Z2807 53),Z6425,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3877,(R Z7646 u30 30),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),(R Z4968 u15 15),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2082 u112 112),(R Z5555 u107 107),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2939 121),(R Z6653 u44 44),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4254 u90 90),(R (R Z7736 u30 30) u44 44),(R u78 Z681 78)⟩,⟨Z1485,(R Z5092 u106 106),Z1485,Z1485⟩,⟨Z2442,Z5739,Z2442,Z2442⟩,⟨Z3211,Z6968,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,(R Z7278 u44 44),(R u65 Z31 65)⟩,⟨(R u23 Z935 23),(R Z4514 u106 106),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u4 Z1828 4),(R Z5359 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2718 u124 124),(R Z6150 u44 44),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u78 Z262 78),Z3759,(R Z7551 u64 64),(R u78 Z262 78)⟩,⟨Z1118,Z4704,Z1118,Z1118⟩,⟨Z1982,(R Z5469 u106 106),Z1982,Z1982⟩,⟨Z2859,(R Z6478 u46 46),Z2859,Z2859⟩⟩,⟨⟨Z522,(R (R Z4060 u15 15) u90 90),(R Z7673 u44 44),Z522⟩,⟨(R Z1311 u30 30),(R Z5001 u15 15),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2204,Z5583,Z2204,Z2204⟩,⟨(R u57 Z2955 57),(R (R Z6687 u44 44) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4292 u90 90),(R Z7789 u44 44),(R u78 Z698 78)⟩,⟨(R u32 Z1560 32),Z5113,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5781 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3261,(R (R Z6996 u30 30) u44 44),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3613,(R (R Z7391 u44 44) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),Z4552,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),(R (R Z5380 u90 90) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),Z6298,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3793,Z7582,(R u4 Z335 4)⟩,⟨(R u23 Z1137 23),(R Z4910 u15 15),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2014,Z5497,Z2014,Z2014⟩,⟨Z2900,(R Z6517 u46 46),Z2900,Z2900⟩⟩,⟨⟨(R u68 Z577 68),(R Z4105 u15 15),(R (R Z7692 u30 30) u44 44),(R u68 Z577 68)⟩,⟨Z1373,(R (R Z5021 u15 15) u107 107),Z1373,Z1373⟩,⟨(R Z2316 u46 46),(R Z5674 u107 107),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 Z3038 121),(R Z6792 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z743,(R Z4332 u106 106),(R Z7825 u44 44),Z743⟩,⟨(R u32 Z1614 32),(R Z5153 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2602,(R Z5812 u107 107),Z2602,Z2602⟩,⟨Z3351,(R Z7031 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3672,(R (R Z7448 u30 30) u44 44),(R u68 Z165 68)⟩,⟨Z1018,(R Z4600 u107 107),Z1018,Z1018⟩,⟨Z1924,(R Z5413 u90 90),Z1924,Z1924⟩,⟨(R u53 Z2759 53),(R Z6362 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3840,(R (R Z7623 u44 44) u46 46),(R u68 Z377 68)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R (R Z4947 u15 15) u90 90),(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨(R u48 Z2045 48),Z5531,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z2920 57),(R (R Z6566 u30 30) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z627 78),Z4148,(R Z7717 u64 64),(R u78 Z627 78)⟩,⟨(R u32 Z1406 32),(R Z5053 u15 15),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u78 Z2383 78),Z5707,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3158,(R Z6852 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z4381 u106 106),(R (R Z7843 u44 44) u46 46),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1712,Z5182,Z1712,Z1712⟩,⟨Z2649,Z5868,Z2649,Z2649⟩,⟨Z3412,Z7125,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R Z7238 u30 30),(R u1 Z18 1)⟩,⟨Z885,(R Z4476 u106 106),Z885,Z885⟩,⟨Z1788,(R Z5332 u90 90),Z1788,Z1788⟩,⟨Z2693,(R Z6062 u30 30),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z212 65),Z3718,Z7506,(R u65 Z212 65)⟩,⟨(R Z1102 u30 30),Z4678,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1965,Z5453,Z1965,Z1965⟩,⟨(R u53 Z2817 53),(R Z6446 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z440,Z3881,(R Z7650 u30 30),Z440⟩,⟨(R u57 Z1254 57),(R Z4973 u15 15),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2095 57),Z5561,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),Z6662,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4266 u90 90),(R (R (R Z7759 u30 30) u44 44) u46 46),(R u78 Z686 78)⟩,⟨Z1498,Z5097,Z1498,Z1498⟩,⟨(R (R Z2449 u107 107) u112 112),Z5752,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨(R Z3235 u64 64),Z6976,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3572,(R Z7285 u44 44),Z35⟩,⟨Z952,Z4521,Z952,Z952⟩,⟨(R u68 Z1848 68),(R (R Z5364 u90 90) u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),Z6174,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3763,(R (R Z7560 u44 44) u64 64),(R u78 Z269 78)⟩,⟨Z1123,Z4708,Z1123,Z1123⟩,⟨Z1995,(R Z5475 u107 107),Z1995,Z1995⟩,⟨(R Z2883 u64 64),(R Z6490 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4073 u15 15),(R (R Z7678 u44 44) u46 46),(R Z541 u107 107)⟩,⟨Z1344,(R Z5006 u15 15),Z1344,Z1344⟩,⟨(R Z2212 u44 44),Z5655,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2999,(R Z6706 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z702 78),(R Z4300 u90 90),(R Z7795 u64 64),(R u78 Z702 78)⟩,⟨(R u23 Z1568 23),Z5130,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5788 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7008 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3617,(R Z7418 u44 44),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),(R Z4566 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1888 53),(R (R Z5388 u90 90) u107 107),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2747 117),Z6318,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3808,Z7586,(R u4 Z345 4)⟩,⟨(R u23 Z1146 23),(R Z4915 u15 15),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2024,Z5502,Z2024,Z2024⟩,⟨Z2904,Z6526,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z586 68),(R Z4114 u15 15),(R (R Z7696 u30 30) u64 64),(R u68 Z586 68)⟩,⟨Z1378,(R (R Z5028 u15 15) u107 107),Z1378,Z1378⟩,⟨Z2321,Z5681,Z2321,Z2321⟩,⟨(R (R u60 Z3074 60) u64 64),Z6820,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z747,Z4346,Z7830,Z747⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5159 u107 107),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2609,Z5826,Z2609,Z2609⟩,⟨Z3357,(R Z7036 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3680,(R Z7456 u44 44),(R u68 Z169 68)⟩,⟨(R u53 (R u23 Z1036 23) 53),(R Z4613 u107 107),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z1936,(R Z5421 u106 106),Z1936,Z1936⟩,⟨(R u53 Z2763 53),Z6379,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3859,(R (R Z7629 u46 46) u64 64),(R u1 Z389 1)⟩,⟨Z1221,(R Z4952 u15 15),Z1221,Z1221⟩,⟨Z2057,Z5538,Z2057,Z2057⟩,⟨(R u57 Z2926 57),Z6602,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4166,(R Z7722 u64 64),(R u78 Z632 78)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5076 u90 90),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2401,(R Z5713 u106 106),Z2401,Z2401⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z6874 u44 44) u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4386 u107 107),(R (R Z7848 u44 44) u64 64),(R (R Z809 u96 96) u112 112)⟩,⟨Z1726,Z5192,Z1726,Z1726⟩,⟨Z2662,Z5958,Z2662,Z2662⟩,⟨Z3422,(R Z7144 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3530,Z7245,(R u65 Z23 65)⟩,⟨Z897,Z4490,Z897,Z897⟩,⟨(R Z1813 u107 107),(R Z5338 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2699,Z6078,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z219 65),Z3733,(R Z7511 u64 64),(R u65 Z219 65)⟩,⟨Z1107,Z4688,Z1107,Z1107⟩,⟨Z1971,Z5458,Z1971,Z1971⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z6456 u30 30),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R Z462 u14 14),Z3885,(R Z7656 u46 46),(R Z462 u14 14)⟩,⟨(R u121 Z1279 121),(R Z4978 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),Z5572,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z6672 u64 64),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4272 u90 90),(R Z7777 u44 44),(R u78 Z690 78)⟩,⟨(R u78 Z1536 78),Z5103,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 Z2463 48),(R (R Z5760 u106 106) u107 107),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3244,Z6983,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3578,(R Z7302 u44 44),(R u4 (R u1 Z39 1) 4)⟩,⟨Z967,Z4536,Z967,Z967⟩,⟨(R u68 Z1857 68),(R Z5369 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2731 53),Z6206,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3780,Z7567,(R Z303 u15 15)⟩,⟨Z1127,Z4720,Z1127,Z1127⟩,⟨Z2004,(R Z5480 u107 107),Z2004,Z2004⟩,⟨Z2892,(R Z6495 u30 30),Z2892,Z2892⟩⟩,⟨⟨Z546,(R Z4080 u15 15),(R Z7682 u46 46),Z546⟩,⟨Z1353,(R Z5011 u15 15),Z1353,Z1353⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R Z5663 u106 106) u107 107),(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,⟨(R u60 (R u57 Z3003 57) 60),Z6719,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨Z734,(R Z4310 u90 90),(R Z7809 u44 44),Z734⟩,⟨Z1595,Z5142,Z1595,Z1595⟩,⟨Z2572,(R Z5794 u107 107),Z2572,Z2572⟩,⟨Z3317,(R Z7023 u46 46),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3633,(R Z7433 u64 64),(R u4 Z156 4)⟩,⟨(R u68 Z1004 68),(R Z4576 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1905 117),(R Z5393 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2751 117),(R Z6334 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3828,(R (R Z7593 u30 30) u46 46),(R u4 Z352 4)⟩,⟨(R u23 Z1151 23),(R (R Z4937 u15 15) u90 90),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2028,Z5521,Z2028,Z2028⟩,⟨Z2908,(R Z6538 u30 30),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z592 68),(R Z4120 u15 15),(R Z7701 u46 46),(R u68 Z592 68)⟩,⟨Z1390,(R Z5035 u15 15),Z1390,Z1390⟩,⟨Z2330,Z5693,Z2330,Z2330⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6828 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z751,Z4354,(R Z7834 u44 44),Z751⟩,⟨Z1680,(R Z5164 u107 107),Z1680,Z1680⟩,⟨Z2618,Z5833,Z2618,Z2618⟩,⟨Z3375,(R Z7081 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3689,(R Z7474 u44 44),(R u68 Z173 68)⟩,⟨(R u117 Z1056 117),(R Z4618 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1945 u46 46),Z5426,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2783 117),(R Z6398 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3863,Z7634,(R u1 Z398 1)⟩,⟨(R Z1231 u87 87),(R (R Z4957 u15 15) u107 107),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2066,(R Z5543 u106 106),Z2066,Z2066⟩,⟨(R u121 Z2930 121),Z6618,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z637,Z4174,(R (R Z7726 u44 44) u64 64),Z637⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R Z5080 u90 90),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨(R u48 Z2406 48),(R Z5721 u107 107),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3198,Z6895,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z843 65),Z4406,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1739,(R (R Z5317 u90 90) u106 106),Z1739,Z1739⟩,⟨Z2667,Z5986,Z2667,Z2667⟩,⟨Z3430,(R Z7197 u44 44),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3538,Z7259,(R u65 Z27 65)⟩,⟨(R Z914 u90 90),Z4510,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1817 u107 107),(R (R Z5354 u90 90) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2714 u124 124),Z6126,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R Z250 u14 14),Z3739,(R (R Z7526 u30 30) u44 44),(R Z250 u14 14)⟩,⟨Z1114,Z4692,Z1114,Z1114⟩,⟨Z1975,(R (R Z5464 u106 106) u107 107),Z1975,Z1975⟩,⟨(R u117 Z2835 117),Z6470,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4052 u15 15),(R Z7666 u64 64),(R Z514 u15 15)⟩,⟨Z1296,(R Z4994 u15 15),Z1296,Z1296⟩,⟨(R (R Z2159 u44 44) u46 46),Z5577,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u57 Z2951 57),(R Z6678 u44 44),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4282 u90 90),(R Z7783 u46 46),(R u78 Z694 78)⟩,⟨(R u32 Z1554 32),Z5107,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),(R Z5766 u106 106),(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3256,(R Z6987 u44 44),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3593,(R Z7366 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),Z4546,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),(R (R Z5374 u90 90) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),Z6258,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z329,Z3786,(R Z7577 u64 64),Z329⟩,⟨(R u23 Z1132 23),(R (R Z4905 u15 15) u90 90),(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z2010,Z5486,Z2010,Z2010⟩,⟨Z2896,Z6510,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z557 4),(R Z4090 u15 15),(R Z7687 u64 64),(R u4 Z557 4)⟩,⟨Z1364,(R (R Z5016 u15 15) u106 106),Z1364,Z1364⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z5668 u106 106),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R u57 Z3013 57),(R Z6730 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z739,Z4316,Z7821,Z739⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R Z5148 u106 106) u107 107),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2581,(R Z5805 u107 107),Z2581,Z2581⟩,⟨Z3331,(R (R Z7027 u44 44) u46 46),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3644,Z7442,(R u68 Z161 68)⟩,⟨(R u68 Z1012 68),(R Z4587 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1913 117),(R Z5404 u90 90),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2755 53),(R Z6348 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3832,(R Z7617 u64 64),(R u68 Z366 68)⟩,⟨Z1182,(R (R (R Z4942 u15 15) u90 90) u106 106),Z1182,Z1182⟩,⟨Z2033,Z5526,Z2033,Z2033⟩,⟨(R u57 Z2914 57),(R (R Z6550 u30 30) u44 44),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z619,Z4130,(R Z7711 u64 64),Z619⟩,⟨Z1394,(R Z5046 u15 15),Z1394,Z1394⟩,⟨Z2345,Z5700,Z2345,Z2345⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6838 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z755,Z4366,(R (R Z7839 u46 46) u64 64),Z755⟩,⟨(R u65 Z1698 65),Z5171,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z5859,Z2635,Z2635⟩,⟨Z3382,Z7112,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3696,(R (R Z7485 u46 46) u64 64),(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),Z4628,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1952,Z5443,Z1952,Z1952⟩,⟨(R u117 Z2787 117),(R Z6410 u30 30),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3873,Z7641,(R u65 Z421 65)⟩,⟨Z1235,(R Z4962 u15 15),Z1235,Z1235⟩,⟨(R Z2078 u112 112),(R Z5549 u106 106),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2934 121),(R Z6634 u44 44),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z641,Z4185,Z7730,Z641⟩,⟨(R Z1471 u30 30),(R Z5087 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2413,Z5727,Z2413,Z2413⟩,⟨Z3206,(R Z6945 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z854 65),Z4415,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,(R Z5322 u90 90),Z1761,Z1761⟩,⟨(R u60 Z2675 60),Z6002,(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3446,Z7221,Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3493,(R Z7233 u44 44),(R u1 Z12 1)⟩,⟨Z875,Z4471,Z875,Z875⟩,⟨Z1771,(R Z5329 u90 90),Z1771,Z1771⟩,⟨(R u60 Z2683 60),(R Z6026 u64 64),(R u60 Z2683 60),(R u60 Z2683 60)⟩⟩,⟨⟨(R u65 Z202 65),Z3713,Z7501,(R u65 Z202 65)⟩,⟨(R Z1098 u30 30),Z4648,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1962,Z5449,Z1962,Z1962⟩,⟨(R u53 Z2808 53),Z6426,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3878,(R (R Z7647 u30 30) u44 44),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R (R Z4969 u15 15) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R Z5557 u107 107),Z2083,Z2083⟩,⟨(R u121 Z2940 121),(R Z6654 u44 44),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4256 u90 90),(R (R Z7749 u30 30) u44 44),(R u78 Z682 78)⟩,⟨Z1495,(R Z5093 u107 107),Z1495,Z1495⟩,⟨Z2443,Z5742,Z2443,Z2443⟩,⟨(R Z3232 u64 64),(R Z6970 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R Z7282 u64 64),(R u65 Z32 65)⟩,⟨Z941,(R Z4516 u106 106),Z941,Z941⟩,⟨(R u4 Z1831 4),(R Z5361 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),Z6162,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3760,(R Z7552 u44 44),(R u78 Z263 78)⟩,⟨Z1119,Z4705,Z1119,Z1119⟩,⟨Z1984,(R Z5471 u106 106),Z1984,Z1984⟩,⟨Z2878,(R Z6480 u46 46),Z2878,Z2878⟩⟩,⟨⟨Z525,(R Z4064 u15 15),(R Z7674 u46 46),Z525⟩,⟨(R Z1313 u30 30),(R (R Z5002 u15 15) u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2206,Z5586,Z2206,Z2206⟩,⟨(R u57 Z2956 57),(R (R Z6688 u44 44) u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4294 u90 90),(R (R Z7790 u44 44) u64 64),(R u78 Z699 78)⟩,⟨(R u32 (R u23 Z1562 23) 32),Z5114,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5782 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3263,(R (R Z7000 u30 30) u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3614,(R (R Z7394 u46 46) u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4554 u106 106) u107 107),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1883 53),(R (R Z5381 u90 90) u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2743 117),Z6302,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3801,(R Z7583 u44 44),(R u4 Z339 4)⟩,⟨(R u23 Z1140 23),(R (R Z4911 u15 15) u106 106),(R u23 Z1140 23),(R u23 Z1140 23)⟩,⟨Z2016,Z5498,Z2016,Z2016⟩,⟨Z2901,(R Z6518 u46 46),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z580 68),(R Z4106 u15 15),(R (R Z7693 u30 30) u46 46),(R u68 Z580 68)⟩,⟨Z1374,(R (R Z5023 u15 15) u107 107),Z1374,Z1374⟩,⟨(R Z2318 u46 46),(R Z5676 u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 Z3040 121),Z6800,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z744,(R Z4336 u107 107),(R (R Z7826 u44 44) u64 64),Z744⟩,⟨(R u32 Z1623 32),(R Z5155 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2605,(R Z5813 u107 107),Z2605,Z2605⟩,⟨Z3352,(R (R Z7033 u46 46) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3674,(R Z7450 u30 30),(R u68 Z166 68)⟩,⟨Z1023,(R Z4604 u107 107),Z1023,Z1023⟩,⟨Z1925,(R Z5414 u90 90),Z1925,Z1925⟩,⟨(R u53 Z2760 53),Z6370,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3841,(R Z7624 u44 44),(R u68 Z378 68)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R (R Z4948 u15 15) u90 90),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨(R u48 Z2047 48),(R Z5533 u107 107),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2921 57),Z6570,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4152 u106 106),(R Z7718 u44 44),(R u78 Z628 78)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z5056 u15 15),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u78 Z2384 78),(R (R Z5708 u106 106) u107 107),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6868 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z4382 u106 106),(R (R Z7844 u44 44) u46 46),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1718,Z5186,Z1718,Z1718⟩,⟨Z2658,Z5871,Z2658,Z2658⟩,⟨Z3413,(R (R Z7132 u30 30) u44 44),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z7242,(R u65 Z20 65)⟩,⟨Z887,(R Z4478 u107 107),Z887,Z887⟩,⟨Z1790,(R Z5334 u90 90),Z1790,Z1790⟩,⟨Z2695,Z6066,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z213 65),Z3719,(R Z7507 u44 44),(R u65 Z213 65)⟩,⟨Z1103,Z4679,Z1103,Z1103⟩,⟨Z1966,(R Z5454 u106 106),Z1966,Z1966⟩,⟨(R u53 Z2818 53),Z6450,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z450,Z3882,(R (R Z7651 u30 30) u64 64),Z450⟩,⟨(R u121 Z1274 121),(R Z4974 u15 15),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),Z5562,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2944 121),Z6666,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4268 u90 90),(R (R Z7760 u30 30) u44 44),(R u78 Z687 78)⟩,⟨Z1499,Z5098,Z1499,Z1499⟩,⟨(R (R Z2450 u107 107) u112 112),(R (R Z5753 u106 106) u107 107),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3237,(R Z6978 u46 46),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3574,(R (R Z7286 u44 44) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z958,Z4523,Z958,Z958⟩,⟨(R u68 Z1851 68),(R Z5365 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),Z6178,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3775,(R Z7561 u46 46),(R u78 Z274 78)⟩,⟨Z1124,Z4714,Z1124,Z1124⟩,⟨Z1998,(R Z5476 u107 107),Z1998,Z1998⟩,⟨(R Z2884 u64 64),(R Z6492 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4074 u15 15),(R Z7679 u44 44),(R Z543 u107 107)⟩,⟨Z1346,(R Z5007 u15 15),Z1346,Z1346⟩,⟨(R Z2213 u44 44),Z5657,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z6708 u64 64),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4306 u90 90),(R Z7796 u64 64),(R u78 Z703 78)⟩,⟨(R u23 Z1571 23),Z5136,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5790 u107 107),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7010,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3619,(R Z7422 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),(R Z4570 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1891 53),(R (R Z5389 u90 90) u107 107),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2748 117),Z6322,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3823,(R Z7587 u64 64),(R u4 Z346 4)⟩,⟨(R u23 Z1147 23),(R Z4917 u15 15),(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨Z2025,Z5504,Z2025,Z2025⟩,⟨Z2905,(R Z6529 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z587 68),(R Z4115 u15 15),Z7698,(R u68 Z587 68)⟩,⟨Z1384,(R Z5030 u15 15),Z1384,Z1384⟩,⟨Z2322,Z5683,Z2322,Z2322⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6823,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z748,Z4347,(R Z7831 u64 64),Z748⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5160 u107 107),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2610,Z5827,Z2610,Z2610⟩,⟨Z3359,(R Z7048 u44 44),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3682,(R Z7457 u46 46),(R u68 Z170 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z4614 u107 107),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1937,(R Z5422 u107 107),Z1937,Z1937⟩,⟨(R u117 Z2780 117),(R Z6382 u44 44),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3860,(R Z7631 u64 64),(R u1 Z392 1)⟩,⟨Z1224,(R Z4954 u15 15),Z1224,Z1224⟩,⟨Z2059,Z5540,Z2059,Z2059⟩,⟨(R u57 Z2927 57),Z6606,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4168,(R (R Z7723 u44 44) u46 46),(R u78 Z633 78)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z5077 u90 90),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u48 Z2402 48),(R Z5715 u106 106),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z6875 u44 44),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4388 u107 107),(R (R Z7850 u46 46) u64 64),(R u1 Z814 1)⟩,⟨Z1729,(R Z5313 u90 90),Z1729,Z1729⟩,⟨Z2663,Z5962,Z2663,Z2663⟩,⟨Z3424,(R (R Z7163 u44 44) u46 46),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,(R Z7247 u64 64),(R u65 Z24 65)⟩,⟨Z903,Z4498,Z903,Z903⟩,⟨Z1814,(R Z5339 u90 90),Z1814,Z1814⟩,⟨Z2704,(R Z6082 u44 44),Z2704,Z2704⟩⟩,⟨⟨Z225,Z3735,(R Z7517 u44 44),Z225⟩,⟨Z1108,Z4689,Z1108,Z1108⟩,⟨Z1972,Z5460,Z1972,Z1972⟩,⟨(R u53 (R u23 Z2822 23) 53),Z6458,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3886,(R Z7659 u64 64),(R (R Z490 u90 90) u106 106)⟩,⟨(R u121 Z1280 121),(R Z4991 u15 15),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5573,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R (R Z6673 u44 44) u46 46),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4274 u90 90) u106 106),(R Z7778 u46 46),(R u78 Z691 78)⟩,⟨(R u78 Z1546 78),Z5104,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R Z5762 u106 106),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3245,Z6984,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3579,Z7334,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z968 u87 87),Z4538,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u68 Z1859 68),(R Z5371 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),Z6210,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z316,Z3782,Z7569,Z316⟩,⟨Z1128,Z4730,Z1128,Z1128⟩,⟨Z2005,Z5482,Z2005,Z2005⟩,⟨Z2893,Z6498,Z2893,Z2893⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4084 u15 15) u106 106),(R Z7683 u46 46),(R u4 Z548 4)⟩,⟨Z1358,(R (R (R Z5012 u15 15) u106 106) u107 107),Z1358,Z1358⟩,⟨(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),(R Z5664 u106 106),(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124)⟩,⟨(R u57 Z3010 57),Z6720,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z736,(R Z4311 u90 90),(R (R Z7811 u44 44) u64 64),Z736⟩,⟨Z1598,Z5144,Z1598,Z1598⟩,⟨Z2573,(R Z5795 u107 107),Z2573,Z2573⟩,⟨Z3319,Z7024,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3637,(R Z7434 u30 30),(R u4 Z157 4)⟩,⟨(R u68 Z1006 68),(R Z4584 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),(R Z5395 u90 90),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),Z6338,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3829,Z7599,(R u4 Z353 4)⟩,⟨(R u23 Z1152 23),(R (R Z4938 u15 15) u90 90),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2029,(R Z5522 u106 106),Z2029,Z2029⟩,⟨Z2909,(R Z6542 u30 30),Z2909,Z2909⟩⟩,⟨⟨Z595,(R Z4125 u90 90),Z7702,Z595⟩,⟨Z1391,(R Z5042 u15 15),Z1391,Z1391⟩,⟨Z2334,Z5694,Z2334,Z2334⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6831,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z752,Z4356,(R Z7835 u44 44),Z752⟩,⟨(R u65 Z1689 65),Z5166,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2621,Z5834,Z2621,Z2621⟩,⟨Z3376,Z7087,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3690,(R Z7478 u64 64),(R u68 Z174 68)⟩,⟨(R u117 Z1058 117),(R Z4619 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1948 u46 46),Z5427,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2784 117),Z6402,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3864,Z7637,(R u1 Z401 1)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z4958 u15 15),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2068,(R Z5545 u106 106),Z2068,Z2068⟩,⟨(R u121 Z2931 121),Z6622,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z638,Z4175,(R Z7727 u46 46),Z638⟩,⟨Z1447,(R Z5082 u90 90),Z1447,Z1447⟩,⟨(R u48 Z2407 48),(R Z5723 u107 107),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3199,Z6933,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z845 65),Z4408,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R (R Z5318 u90 90) u107 107),Z1744,Z1744⟩,⟨(R u60 Z2668 60),(R Z5990 u30 30),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3441,(R Z7201 u64 64),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3539,(R Z7261 u46 46),(R u65 Z28 65)⟩,⟨(R Z915 u90 90),Z4511,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1818,(R Z5355 u90 90),Z1818,Z1818⟩,⟨Z2715,(R Z6130 u30 30),Z2715,Z2715⟩⟩,⟨⟨Z251,Z3741,(R (R Z7530 u30 30) u64 64),Z251⟩,⟨Z1115,Z4694,Z1115,Z1115⟩,⟨Z1976,(R Z5465 u106 106),Z1976,Z1976⟩,⟨(R u117 Z2843 117),Z6471,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4057 u15 15) u90 90),(R Z7668 u44 44),(R Z515 u15 15)⟩,⟨Z1302,(R Z4996 u15 15),Z1302,Z1302⟩,⟨(R Z2160 u44 44),Z5579,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u57 Z2952 57),(R Z6682 u44 44),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4284 u90 90),(R Z7786 u64 64),(R u78 Z695 78)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z5109,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z5767 u106 106),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3258,(R Z6988 u46 46),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z88,Z3594,(R Z7383 u44 44),Z88⟩,⟨(R u4 Z976 4),Z4547,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),(R (R Z5376 u90 90) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),Z6262,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z330 u87 87),Z3787,(R Z7578 u30 30),(R Z330 u87 87)⟩,⟨(R u23 Z1134 23),(R Z4906 u15 15),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2011,Z5487,Z2011,Z2011⟩,⟨Z2897,(R Z6513 u44 44),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z560 4),(R Z4092 u15 15),(R Z7688 u30 30),(R u4 Z560 4)⟩,⟨Z1368,(R (R Z5017 u15 15) u106 106),Z1368,Z1368⟩,⟨Z2295,(R Z5670 u106 106),Z2295,Z2295⟩,⟨(R u57 Z3014 57),Z6737,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z740,Z4324,(R Z7822 u64 64),Z740⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5149 u106 106),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2582,(R Z5806 u107 107),Z2582,Z2582⟩,⟨Z3337,(R Z7028 u44 44),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3645,(R Z7443 u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z1013 68),(R Z4588 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1914 117),(R Z5407 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2756 53),Z6350,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3833,(R Z7618 u44 44),(R u68 Z367 68)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R (R (R Z4943 u15 15) u90 90) u107 107),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨(R u48 Z2035 48),Z5527,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2916 57),(R (R Z6554 u30 30) u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4132,Z7712,(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1395 32),(R Z5049 u15 15),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2346,Z5701,Z2346,Z2346⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6843 u30 30) u44 44),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z756,Z4368,Z7840,Z756⟩,⟨(R u65 Z1700 65),Z5178,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,Z5862,Z2639,Z2639⟩,⟨Z3384,(R Z7113 u44 44),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3707,(R Z7487 u64 64),(R u1 Z186 1)⟩,⟨(R Z1070 u87 87),Z4632,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1954,(R Z5444 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2788 117),Z6414,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3874,(R Z7642 u64 64),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z4964 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2079,(R Z5550 u106 106),Z2079,Z2079⟩,⟨(R u121 Z2936 121),Z6642,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z651,Z4186,(R Z7731 u64 64),Z651⟩,⟨(R Z1472 u30 30),Z5088,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2415,Z5728,Z2415,Z2415⟩,⟨Z3207,Z6953,Z3207,Z3207⟩⟩,⟨⟨Z859,Z4416,Z859,Z859⟩,⟨(R Z1762 u106 106),(R Z5323 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u60 Z2677 60),Z6006,(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3477,(R Z7223 u46 46),Z3477,Z3477⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37945 ok37945)
