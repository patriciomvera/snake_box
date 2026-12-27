import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s32616 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440941) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 8043591158634331406380) (lf 12013838499) (lf 12013838499)) (node (lf 105015844192414) (lf 1022435874480783408) (lf 105015844192414) (lf 105015844192414)) (node (lf 1859747) (lf 792723700679311396) (lf 1859747) (lf 1859747))) (node (node (lf 1646745) (lf 3490139) (lf 1646745) (lf 1646745)) (node (lf 483371) (lf 9371864823832450269238) (lf 483371) (lf 483371)) (node (lf 5436416069) (lf 1044959922079203408) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 846777891189915704) (lf 2056429) (lf 2056429))) (node (node (lf 1812111379) (lf 16912728197) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 1144052858447970394) (lf 12550840499) (lf 12550840499)) (node (lf 52232238784527) (lf 7305586271203111387150) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056437) (lf 114355518275664) (lf 2056437) (lf 2056437))) (node (node (lf 1270064574753816586) (lf 138552827486294) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1515577) (lf 124804636835862) (lf 1515577) (lf 1515577)) (node (lf 103367511405016791359471638) (lf 1153025968144105492) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17249067261))) (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 1135020367338389548) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441185969646010400) (lf 1022431476971077688) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 9003056068993060733092) (lf 1153022670817132582) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13624369291) (lf 3539301) (lf 13624369291) (lf 13624369291)) (node (lf 90673421238059478307602444) (lf 8412634134196832010298) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663051) (lf 5903597691702104670220) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 936849883737489464) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182836929063844724740) (lf 1144008871808172039) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11363464596172608782372) (lf 1022420478901846028) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1071970524325265550) (lf 1153018271159943182) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 138554908639412)) (node (node (lf 120409073901723) (lf 1144040757645852677) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 1022408385615937568) (lf 1531963) (lf 1531963)) (node (lf 729175) (lf 1153024868766679062) (lf 729175) (lf 729175)) (lf 3211529))) (node (node (node (lf 1613957) (lf 3195205) (lf 1613957) (lf 1613957)) (node (lf 127005875298467) (lf 8043618184630142189620) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840311491) (lf 1022431477239513148) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 7231970450385677025328) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9961593089371192508422) (lf 3359091) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8707709976289488486564) (lf 1135033562417643578) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698504387) (lf 1153011673955860492) (lf 14698504387) (lf 14698504387)) (node (lf 1040495) (lf 8560226102284798001212) (lf 1040495) (lf 1040495))) (node (node (lf 118208171532435) (lf 1144013270325116980) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702322458773) (lf 1022431474152505358) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712273) (lf 7969930266636251168782) (lf 1712273) (lf 1712273)) (lf 16577650871)) (node (node (lf 103364428988556) (lf 963869286907691060) (lf 103364428988556) (lf 103364428988556)) (node (lf 9224227824150619963546) (lf 846766896543399972) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825607806998102042) (lf 6936714450018637217824) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3178773))) (node (node (node (lf 335897) (lf 3178833) (lf 335897) (lf 335897)) (node (lf 7046897705) (lf 1135024765921837108) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821735768226848774) (lf 1022431477776384068) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638241449) (lf 8560181059691454447664) (lf 15638241449) (lf 15638241449))) (node (node (lf 3288604689) (lf 3416479) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 8412679181188222074958) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 882782498953134092) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638077617) (lf 1153030369411907652) (lf 15638077617) (lf 15638077617))) (node (node (lf 5972959257) (lf 138550947823621) (lf 5972959257) (lf 5972959257)) (node (lf 105015777091763) (lf 1022435872601735188) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241853461) (lf 6789140490831622602772) (lf 6241853461) (lf 6241853461)) (lf 9445872513900345131196)) (node (node (lf 1318945) (lf 963883580558852174) (lf 1318945) (lf 1318945)) (node (lf 16980091053) (lf 1022431475763118118) (lf 16980091053) (lf 16980091053)) (node (lf 14564335777) (lf 855771896305139744) (lf 14564335777) (lf 14564335777)) (lf 3211553)))) (node (node (node (node (lf 155655) (lf 3457327) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 9371756731943835041836) (lf 1351717) (lf 1351717)) (node (lf 139650796011678) (lf 124806381682736) (lf 139650796011678) (lf 139650796011678)) (node (lf 13134568226422340206660) (lf 828752497698340900) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 1006739467) (lf 3162463) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 8412679167994082541622) (lf 11611234443) (lf 11611234443)) (node (lf 7047094345) (lf 1044959922616074328) (lf 7047094345) (lf 7047094345)) (node (lf 2056431) (lf 855785090578890808) (lf 2056431) (lf 2056431))) (node (node (lf 10403094675) (lf 810742499986800684) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 1144052859253276774) (lf 12282388643) (lf 12282388643)) (node (lf 100949364644900102929465358) (lf 6493974567954688507918) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023651) (lf 1153049061915164752) (lf 2023651) (lf 2023651))) (node (node (lf 10671579275) (lf 138553095569413) (lf 10671579275) (lf 10671579275)) (node (lf 466999) (lf 1022408385213284378) (lf 466999) (lf 466999)) (node (lf 135804250415303) (lf 6789122477532624715798) (lf 135804250415303) (lf 135804250415303)) (lf 3187075))) (node (node (node (lf 1597579) (lf 3506491) (lf 1597579) (lf 1597579)) (node (lf 6641602578041397330052) (lf 9371927868729675431980) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4765294659) (lf 124806918553656) (lf 4765294659) (lf 4765294659)) (node (lf 65427989127239) (lf 1153025969352065062) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 9887797105876965343236) (lf 3457383) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 95119232770189) (lf 8043708259921224646714) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996939) (lf 639588119208902668) (lf 5167996939) (lf 5167996939)) (node (lf 1941677) (lf 1153040264211398712) (lf 1941677) (lf 1941677))) (node (node (lf 810731505810817156) (lf 837768495797583924) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740197) (lf 1022431474018287628) (lf 101716973740197) (lf 101716973740197)) (node (lf 1513254010252492816) (lf 828740403070435342) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 974903)) (node (node (lf 12684894363) (lf 139654889250942) (lf 12684894363) (lf 12684894363)) (node (lf 34638576115739) (lf 1022420480244023328) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564384969) (lf 82469681070102) (lf 14564384969) (lf 14564384969)) (lf 3326217))) (node (node (node (lf 581639) (lf 3162439) (lf 581639) (lf 581639)) (node (lf 1035927981128999046) (lf 9371783757939645825076) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1026930679425286276) (lf 103360737558588) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 846773493143404592) (lf 1908841) (lf 1908841))) (node (node (lf 7600770206283894702214) (lf 3506547) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707709976289488437388) (lf 8412643151291691417676) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132727140427) (lf 792710506539778060) (lf 51132727140427) (lf 51132727140427)) (node (lf 1958095) (lf 1044938474623041596) (lf 1958095) (lf 1958095))) (node (node (lf 7895918115861830975622) (lf 138550679355399) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 140754333843470) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107619411) (lf 972855591146553358) (lf 6107619411) (lf 6107619411)) (lf 206716105719896)) (node (node (lf 105014166282395) (lf 1026920781202620470) (lf 105014166282395) (lf 105014166282395)) (node (lf 4094124085) (lf 1022425978070679588) (lf 4094124085) (lf 4094124085)) (node (lf 1126020317460381850) (lf 6789194540624220913696) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3326229))) (node (node (node (lf 1187975) (lf 3342673) (lf 1187975) (lf 1187975)) (node (lf 15637749927) (lf 1135032462503346228) (lf 15637749927) (lf 15637749927)) (node (lf 118211393151171) (lf 1044959921273897028) (lf 118211393151171) (lf 118211393151171)) (node (lf 893003) (lf 1153035865627951152) (lf 893003) (lf 893003))) (node (node (lf 10805715087) (lf 3441023) (lf 10805715087) (lf 10805715087)) (node (lf 11879686313) (lf 1135032464248176718) (lf 11879686313) (lf 11879686313)) (node (lf 114912724033677) (lf 7969930265536739541004) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071986469257216176) (lf 140750642446404) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 12416393367) (lf 1144016568994218042) (lf 12416393367) (lf 12416393367)) (node (lf 135802505339063) (lf 140752723279892) (lf 135802505339063) (lf 135802505339063)) (node (lf 1531274456747098132) (lf 1153018271562596372) (lf 1531274456747098132) (lf 1531274456747098132)) (lf 2089087)) (node (node (lf 1319071) (lf 981902377114878038) (lf 1319071) (lf 1319071)) (node (lf 516155) (lf 1044959919260631078) (lf 516155) (lf 516155)) (node (lf 14497218720) (lf 8560172043696106668064) (lf 14497218720) (lf 14497218720)) (lf 3326241)))) (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 7527109346167288709164) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228325425) (lf 140749300523056) (lf 4228325425) (lf 4228325425)) (node (lf 130307766132933) (lf 1153024869706203172) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 5033385995) (lf 3318163) (lf 5033385995) (lf 5033385995)) (node (lf 1417261) (lf 1135026965079343158) (lf 1417261) (lf 1417261)) (node (lf 14564270279) (lf 16845095004) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 882806688343162936) (lf 1859755) (lf 1859755))) (node (node (lf 12013723795) (lf 1026915281966759980) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 1022399588180606988) (lf 1482805) (lf 1482805)) (node (lf 131405666967751) (lf 6789140487533087719438) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056371) (lf 17180639324) (lf 2056371) (lf 2056371))) (node (node (lf 14698111123) (lf 1035953267547095140) (lf 14698111123) (lf 14698111123)) (node (lf 101717107974313) (lf 1022421579353014298) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116066455) (lf 792716003963699222) (lf 135804116066455) (lf 135804116066455)) (lf 3293443))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 9371981911925203976236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161584323) (lf 140749837393976) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 140748629180454) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11610988683) (lf 3359083) (lf 11610988683) (lf 11610988683)) (node (lf 130304007577765) (lf 8486466146488078221370) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107521035) (lf 7969660049559096819724) (lf 6107521035) (lf 6107521035)) (node (lf 16980484301) (lf 140749837156408) (lf 16980484301) (lf 16980484301))) (node (node (lf 84023517546404981246148614) (lf 981883680853491719) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 1044959917515800588) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027448521) (lf 855762000700489742) (lf 14027448521) (lf 14027448521)) (lf 7986798679)) (node (node (lf 10805747853) (lf 981879287370694700) (lf 10805747853) (lf 10805747853)) (node (lf 94905178124558541550600218) (lf 1022431475360464928) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52233044189211) (lf 6936768489915630878746) (lf 52233044189211) (lf 52233044189211)) (lf 3260685))) (node (node (node (lf 1630343) (lf 3293511) (lf 1630343) (lf 1630343)) (node (lf 3288670247) (lf 8412634130898297126964) (lf 3288670247) (lf 3288670247)) (node (lf 56629748359235) (lf 140752723607612) (lf 56629748359235) (lf 56629748359235)) (node (lf 7047258185) (lf 855780692398161968) (lf 7047258185) (lf 7047258185))) (node (node (lf 1187857) (lf 3408249) (lf 1187857) (lf 1187857)) (node (lf 7449485351) (lf 1135024767532449868) (lf 7449485351) (lf 7449485351)) (node (lf 51132727140421) (lf 7969822179145682452492) (lf 51132727140421) (lf 51132727140421)) (node (lf 17248936145) (lf 1153049060572987452) (lf 17248936145) (lf 17248936145))) (node (node (lf 1677910037) (lf 918836587625283642) (lf 1677910037) (lf 1677910037)) (node (lf 31339772796951) (lf 1022407285298987028) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134419) (lf 140747018584078) (lf 14430134419) (lf 14430134419)) (lf 1040507)) (node (node (lf 87421577519247) (lf 1026922980225876026) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665325) (lf 1044959919126413348) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232909938767) (lf 1153018272367902752) (lf 52232909938767) (lf 52232909938767)) (lf 3277079))) (node (node (node (lf 1187973) (lf 3473749) (lf 1187973) (lf 1187973)) (node (lf 12416589993) (lf 1144052855897833524) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 1022435875957178438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 96763332231216) (lf 909355) (lf 909355))) (node (node (lf 11879456909) (lf 126452897726469) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 8486529212276024311894) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 1153035863212032012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007735) (lf 1153035867104346182) (lf 1007735) (lf 1007735))) (node (node (lf 14563877013) (lf 138552156397644) (lf 14563877013) (lf 14563877013)) (node (lf 100617327796375) (lf 1022408384944848918) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232775721031) (lf 828743701471100948) (lf 52232775721031) (lf 52232775721031)) (lf 14093884496544365527102)) (node (node (lf 1319057) (lf 138553096126554) (lf 1319057) (lf 1319057)) (node (lf 1040447) (lf 828759096714264624) (lf 1040447) (lf 1040447)) (node (lf 140751985574048) (lf 972865486751203360) (lf 140751985574048) (lf 140751985574048)) (lf 3260709)))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 1138821) (lf 1138821)) (node (lf 99517145063587) (lf 9371783753541599313964) (lf 99517145063587) (lf 99517145063587)) (node (lf 4094107681) (lf 855785090914435128) (lf 4094107681) (lf 4094107681)) (node (lf 134705543946405) (lf 6936768496512700645414) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 13624254603) (lf 3391845) (lf 13624254603) (lf 13624254603)) (node (lf 33538124849165) (lf 1135033562149208118) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012101) (lf 127558583386206) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 7969885253729721565240) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7748434236364146507923) (lf 138550008913964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 1022408384273760268) (lf 33538930286613) (lf 33538930286613)) (node (lf 936862535504150670) (lf 747675609643401230) (lf 936862535504150670) (lf 936862535504150670)) (lf 9224480056518695862450)) (node (node (lf 102815008776339) (lf 138553767026788) (lf 102815008776339) (lf 102815008776339)) (node (lf 101717040857240) (lf 1022435873004388378) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076770979996205891734) (lf 7305739397988488773654) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3514795))) (node (node (node (lf 565253) (lf 3547567) (lf 565253) (lf 565253)) (node (lf 6912663591) (lf 8412535051706494795828) (lf 6912663591) (lf 6912663591)) (node (lf 1613893) (lf 1022424880169648188) (lf 1613893) (lf 1613893)) (node (lf 135805324288167) (lf 7969822198936891752496) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13758734477) (lf 3506539) (lf 13758734477) (lf 13758734477)) (node (lf 103915460010125) (lf 9371927876426256826426) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 675616916227932172) (lf 13758980235) (lf 13758980235)) (node (lf 8523735143) (lf 882808887232200764) (lf 8523735143) (lf 8523735143))) (node (node (lf 100615985504407) (lf 138550545121285) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702591025317) (lf 1022413881966198798) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 1153029266276384782) (lf 14027432137) (lf 14027432137)) (lf 17114783959)) (node (node (lf 846764701211852940) (lf 819754098831573044) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 103916399648939) (lf 1044959918857977888) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961290) (lf 828747000140202010) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211535))) (node (node (node (lf 204805) (lf 3457357) (lf 204805) (lf 204805)) (node (lf 3825541157) (lf 8043708256622689763380) (lf 3825541157) (lf 3825541157)) (node (lf 56630687948871) (lf 1022431477373730878) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608659625) (lf 882802290162434096) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5435957263) (lf 3506553) (lf 5435957263) (lf 5435957263)) (node (lf 11142328850567661961254) (lf 8486529206778466173004) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 51132458639373) (lf 1153022669072302092) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248919729) (lf 936853182272372798) (lf 17248919729) (lf 17248919729))) (node (node (lf 2214797333) (lf 981886982408585274) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730989123407855654) (lf 846758100450377748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241853523) (lf 6051252713483388846100) (lf 6241853523) (lf 6241853523)) (lf 2089211)) (node (node (lf 720663361889681550) (lf 963882481047224396) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 16980091067) (lf 1022420480646676518) (lf 16980091067) (lf 16980091067)) (node (lf 1576312102422495310) (lf 828750298675085344) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3195163))) (node (node (node (lf 1253521) (lf 3359067) (lf 1253521) (lf 1253521)) (node (lf 1400875) (lf 9371783759039157452854) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 140752723689542) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 1153049059767681072) (lf 614443) (lf 614443))) (node (node (lf 14027202705) (lf 119857371365381) (lf 14027202705) (lf 14027202705)) (node (lf 3959840803) (lf 8486529214475047567450) (lf 3959840803) (lf 3959840803)) (node (lf 1695823) (lf 1044912086343974924) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 140750776664134) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 138552290631758) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 1022424877619511318) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65427317907527) (lf 7969840197942238478356) (lf 65427317907527) (lf 65427317907527)) (lf 1153061709118619838)) (node (node (lf 3422855203) (lf 1144039660281905252) (lf 3422855203) (lf 3422855203)) (node (lf 8523341879) (lf 1022421580829409328) (lf 8523341879) (lf 8523341879)) (node (lf 811043) (lf 140748226543648) (lf 811043) (lf 811043)) (lf 3211559))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 8412526040109193527340) (lf 11476983971) (lf 11476983971)) (node (lf 139650796044470) (lf 96763667775536) (lf 139650796044470) (lf 139650796044470)) (node (lf 1876069) (lf 1153018272636338212) (lf 1876069) (lf 1876069))) (node (node (lf 1646761) (lf 3539291) (lf 1646761) (lf 1646761)) (node (lf 3959775267) (lf 8043708257722201391158) (lf 3959775267) (lf 3959775267)) (node (lf 5973286981) (lf 140752723771472) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 846777891324133432) (lf 1941707) (lf 1941707))) (node (node (lf 1812127763) (lf 16912728071) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 1135033565236215908) (lf 12148170915) (lf 12148170915)) (node (lf 52232104501263) (lf 675618015739559950) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007267) (lf 1044949469739319376) (lf 2007267) (lf 2007267))) (node (node (lf 1270064576834265106) (lf 138552827101191) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 3825655861) (lf 124804636852246) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038389123694614) (lf 7969930269934786052116) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2105599))) (node (node (node (lf 1597575) (lf 3391803) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 9371873825534146887724) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441185969645944864) (lf 101161714286648) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9003074083391570215076) (lf 8560136018197622521894) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7453250302387237781643) (lf 3359079) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 8486421110491804434490) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302231115) (lf 6493893502061884063756) (lf 5302231115) (lf 5302231115)) (node (lf 1941733) (lf 936849883871707192) (lf 1941733) (lf 1941733))) (node (node (lf 10268876947) (lf 1144008872412823596) (lf 10268876947) (lf 10268876947)) (node (lf 11363464596172608782356) (lf 1022421578413490188) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1712209) (lf 6936804512115580141582) (lf 1712209) (lf 1712209)) (lf 1040503)) (node (node (lf 8043618172539877081226) (lf 1144040758115811430) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638710399003) (lf 1022413883174158368) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973401673) (lf 855766398747000854) (lf 5973401673) (lf 5973401673)) (lf 3227913))) (node (node (node (lf 122887) (lf 3227973) (lf 122887) (lf 122887)) (node (lf 819747502366670982) (lf 8412553066105004310580) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 125907840344261) (lf 972880880249536572) (lf 125907840344261) (lf 125907840344261)) (node (lf 8781695141208057757862) (lf 7305757426680649449520) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 113810124972175) (lf 3391859) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707655931444491223180) (lf 9371981919621785370682) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504331) (lf 6789149493632830849036) (lf 14698504331) (lf 14698504331)) (node (lf 909391) (lf 1153035866433257532) (lf 909391) (lf 909391))) (node (node (lf 118209782145171) (lf 1144013270459334708) (lf 118209782145171) (lf 118209782145171)) (node (lf 6936804533563976614036) (lf 1022435872199081998) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 936826794127523854) (lf 1728595) (lf 1728595)) (lf 7986815065)) (node (node (lf 103364831641740) (lf 981883685417205812) (lf 103364831641740) (lf 103364831641740)) (node (lf 9224218816401005428890) (lf 1022420480512458788) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 137453652033738) (lf 1153011675298037792) (lf 137453652033738) (lf 137453652033738)) (lf 3195157))) (node (node (node (lf 598041) (lf 3211601) (lf 598041) (lf 598041)) (node (lf 11342766245) (lf 8412697181293080428596) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768159698950) (lf 1022435875822960708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1049465172316979368) (lf 1153030368069730352) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5436088337) (lf 3359103) (lf 5436088337) (lf 5436088337)) (node (lf 401453) (lf 1135024767666667598) (lf 401453) (lf 401453)) (node (lf 114912724082829) (lf 1153029266142167052) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248690353) (lf 1153035866970128452) (lf 17248690353) (lf 17248690353))) (node (node (lf 5973155865) (lf 138550948438074) (lf 5973155865) (lf 5973155865)) (node (lf 101717107957911) (lf 124804502618132) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973254165) (lf 738671708923527188) (lf 5973254165) (lf 5973254165)) (lf 1153060609606975676)) (node (node (lf 158331889188880) (lf 981897979068366926) (lf 158331889188880) (lf 158331889188880)) (node (lf 1135011022429913260) (lf 1022435873809694758) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 17248755873) (lf 1153025968949411872) (lf 17248755873) (lf 17248755873)) (lf 3244321)))) (node (node (node (node (lf 155659) (lf 3162419) (lf 155659) (lf 155659)) (node (lf 55528894275619) (lf 8412535047308448284716) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228358201) (lf 1044959919931719728) (lf 4228358201) (lf 4228358201)) (node (lf 13134568226422340206628) (lf 1153022670682914852) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 1812045835) (lf 3211615) (lf 1812045835) (lf 1812045835)) (node (lf 12550758563) (lf 1135024766056054838) (lf 12550758563) (lf 12550758563)) (node (lf 7047159881) (lf 140751984681048) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 1153025970560024632) (lf 1958091) (lf 1958091))) (node (node (lf 12013707411) (lf 837764097616855084) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 138001326563388) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644899552838074382) (lf 6789122473134578204686) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023635) (lf 140751984623704) (lf 2023635) (lf 2023635))) (node (node (lf 12550660251) (lf 138553095569415) (lf 12550660251) (lf 12550660251)) (node (lf 466997) (lf 1022413882771505178) (lf 466997) (lf 466997)) (node (lf 119311441649815) (lf 6789140491931134230550) (lf 119311441649815) (lf 119311441649815)) (lf 3195139))) (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 1135032461966475308) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97322144410151951708749891) (lf 1044959920468590648) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731273252903) (lf 1153029267886997542) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017446539126980612) (lf 3260777) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 8412643141396086767674) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214723) (lf 8559928838321111941132) (lf 5302214723) (lf 5302214723)) (node (lf 16980484325) (lf 101161378742328) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 918833288956182580) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 1022435872064864268) (lf 101716973740181) (lf 101716973740181)) (node (lf 1513254010118275088) (lf 8560117990604973473806) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 8523800679)) (node (node (lf 10403094669) (lf 139654889193479) (lf 10403094669) (lf 10403094669)) (node (lf 32439015923739) (lf 1022421579755667488) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384921) (lf 140747555438614) (lf 14564384921) (lf 14564384921)) (lf 3178765))) (node (node (node (lf 1171591) (lf 3211591) (lf 1171591) (lf 1171591)) (node (lf 1035927981061849222) (lf 7600977391653600460852) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026932878448541828) (lf 1044938474623098940) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274597) (lf 846773493277622320) (lf 7047274597) (lf 7047274597))) (node (node (lf 927820697673220230) (lf 3539315) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3288686607) (lf 8486430127586663841868) (lf 3288686607) (lf 3288686607)) (node (lf 44535388921869) (lf 1153018271025725452) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718439) (lf 140750105575484) (lf 17114718439) (lf 17114718439))) (node (node (lf 7896026202252887867526) (lf 138550680018998) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857884217955877012) (lf 1022399588717477908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107586627) (lf 1153040261392826382) (lf 6107586627) (lf 6107586627)) (lf 206716105719864)) (node (node (lf 88521357582479) (lf 138550680207414) (lf 88521357582479) (lf 88521357582479)) (node (lf 4094124077) (lf 1022431475628900388) (lf 4094124077) (lf 4094124077)) (node (lf 1126020317460381850) (lf 6936768493214165762080) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162391))) (node (node (node (lf 1253511) (lf 3375445) (lf 1253511) (lf 1253511)) (node (lf 11879653541) (lf 9371972909123995729972) (lf 11879653541) (lf 11879653541)) (node (lf 127008023109831) (lf 140752723673156) (lf 127008023109831) (lf 127008023109831)) (node (lf 892971) (lf 972874282710007856) (lf 892971) (lf 892971))) (node (node (lf 11879456911) (lf 3473791) (lf 11879456911) (lf 11879456911)) (node (lf 11879686289) (lf 1135033563759820878) (lf 11879686289) (lf 11879686289)) (node (lf 130306155323533) (lf 936825694481678348) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153052362329948336) (lf 140750642462788) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14563877015) (lf 963882479503720524) (lf 14563877015) (lf 14563877015)) (node (lf 101717107859607) (lf 1022401787874983958) (lf 101717107859607) (lf 101717107859607)) (node (lf 1531272257321074708) (lf 7231952420594004721684) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 14093884496544902529118)) (node (node (lf 10805829785) (lf 1026938373388664918) (lf 10805829785) (lf 10805829785)) (node (lf 8523341883) (lf 140752723427366) (lf 8523341883) (lf 8523341883)) (node (lf 17181638816) (lf 891800693458386976) (lf 17181638816) (lf 17181638816)) (lf 3178789)))) (node (node (node (node (lf 548883) (lf 3473717) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 8043618180232095678508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228325409) (lf 140754334122032) (lf 4228325409) (lf 4228325409)) (node (lf 134705812644037) (lf 1153030367264423972) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 9597722763) (lf 3342687) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350181) (lf 8486529194683838267446) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638012103) (lf 127558583386204) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 8560172056890246201400) (lf 2056395) (lf 2056395))) (node (node (lf 14161207443) (lf 1035922479140667397) (lf 14161207443) (lf 14161207443)) (node (lf 31339638579221) (lf 1022401787203895308) (lf 31339638579221) (lf 31339638579221)) (node (lf 114912858267791) (lf 1153011674090078222) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859795) (lf 140753058463836) (lf 1859795) (lf 1859795))) (node (node (lf 12550627467) (lf 138553766739973) (lf 12550627467) (lf 12550627467)) (node (lf 101717107974297) (lf 1022424877887946778) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108004270019068102) (lf 792716004097916950) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3326211))) (node (node (node (lf 106501) (lf 3440961) (lf 106501) (lf 106501)) (node (lf 1368103) (lf 1144052855360962604) (lf 1368103) (lf 1368103)) (node (lf 13624729795) (lf 855787289937690684) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 6936804530807277813808) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13758472331) (lf 3391851) (lf 13758472331) (lf 13758472331)) (node (lf 103915728511117) (lf 1135024766324490298) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893214411) (lf 666609716838957068) (lf 13893214411) (lf 13893214411)) (node (lf 16980484269) (lf 855787289467928636) (lf 16980484269) (lf 16980484269))) (node (node (lf 10256777044238889312262) (lf 981883683873701940) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103916265447573) (lf 140752723214348) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712335) (lf 1153025967741452302) (lf 1712335) (lf 1712335)) (lf 7986798647)) (node (node (lf 12684894357) (lf 1026915283644481580) (lf 12684894357) (lf 12684894357)) (node (lf 94905178115550791936065562) (lf 1022435873407041568) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 51133398278171) (lf 7010555466210603302938) (lf 51133398278171) (lf 51133398278171)) (lf 3293453))) (node (node (node (lf 139271) (lf 3342663) (lf 139271) (lf 139271)) (node (lf 3825541159) (lf 8486421107193269551156) (lf 3825541159) (lf 3825541159)) (node (lf 56630151028807) (lf 140750105829436) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047258153) (lf 8560145030894435418160) (lf 7047258153) (lf 7047258153))) (node (node (lf 1140973581) (lf 3424633) (lf 1140973581) (lf 1140973581)) (node (lf 4228259855) (lf 9371909871923351961676) (lf 4228259855) (lf 4228259855)) (node (lf 44535388872717) (lf 828739303424589836) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936113) (lf 882809986743828542) (lf 17248936113) (lf 17248936113))) (node (node (lf 2214797335) (lf 927843786880041018) (lf 2214797335) (lf 2214797335)) (node (lf 31339772698647) (lf 1022408384810631188) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569923) (lf 1153049057485979662) (lf 14698569923) (lf 14698569923)) (lf 1007707)) (node (node (lf 105014032031895) (lf 1035930179480633402) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685107381) (lf 140752723410980) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451415) (lf 6936804522011184791584) (lf 69825364451415) (lf 69825364451415)) (lf 3293463))) (node (node (node (lf 1253509) (lf 3490133) (lf 1253509) (lf 1253509)) (node (lf 15637815465) (lf 8412553067204515938358) (lf 15637815465) (lf 15637815465)) (node (lf 8486466157489772093574) (lf 124807858061382) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811083) (lf 1044931877553274928) (lf 811083) (lf 811083))) (node (node (lf 14026940557) (lf 98966650789940) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 1135032464785047638) (lf 3959857203) (lf 3959857203)) (node (lf 1062963875027697804) (lf 972854491634925580) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974947) (lf 972886377472131142) (lf 974947) (lf 974947))) (node (node (lf 12416458905) (lf 138552156414028) (lf 12416458905) (lf 12416458905)) (node (lf 105015642742935) (lf 1022413882503069718) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317923927) (lf 8560117993903508357140) (lf 65427317923927) (lf 65427317923927)) (lf 115457101795695841518534718)) (node (node (lf 1335331) (lf 1144034162723766362) (lf 1335331) (lf 1335331)) (node (lf 4228341815) (lf 846773493613166640) (lf 4228341815) (lf 4228341815)) (node (lf 827491) (lf 87967239208992) (lf 827491) (lf 827491)) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 7896125292435443646508) (lf 99517413499043) (lf 99517413499043)) (node (lf 4094042145) (lf 1022421581366280248) (lf 4094042145) (lf 4094042145)) (node (lf 9003074085041039229124) (lf 792724800056721446) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10403045515) (lf 3424613) (lf 10403045515) (lf 10403045515)) (node (lf 90671650296583557193433100) (lf 9371981917422762115126) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564335817) (lf 17180680286) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 891813887597920312) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 138550008184839) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 1022413881831981068) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781587041621250719886) (lf 1153012773601722382) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16980549861)) (node (node (lf 120407194820755) (lf 138553900974085) (lf 120407194820755) (lf 120407194820755)) (node (lf 833265998702641304) (lf 124804905271322) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1108004270018969750) (lf 7969822184643240591382) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3547567))) (node (node (node (lf 1155205) (lf 3359043) (lf 1155205) (lf 1155205)) (node (lf 88859811120682653817520134) (lf 1135007173735530548) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6778560579) (lf 891816086956720188) (lf 6778560579) (lf 6778560579)) (node (lf 128108608413863) (lf 828759094633889840) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046280383705464964) (lf 3539307) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 8486529196882861523002) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198019) (lf 6493974566855176880140) (lf 13893198019) (lf 13893198019)) (node (lf 7449927759) (lf 882808887366418492) (lf 7449927759) (lf 7449927759))) (node (node (lf 118208171548823) (lf 138550545784884) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025301) (lf 846754801915494414) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712333) (lf 7969885230639977381902) (lf 1712333) (lf 1712333)) (lf 17114783927)) (node (node (lf 87971266199692) (lf 837768497341087796) (lf 87971266199692) (lf 87971266199692)) (node (lf 105015911211163) (lf 140752723378208) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825608357357961242) (lf 1153022670011826202) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244303))) (node (node (node (lf 204817) (lf 3490125) (lf 204817) (lf 204817)) (node (lf 7046766629) (lf 8412643138097551884340) (lf 7046766629) (lf 7046766629)) (node (lf 98530627489893313900199942) (lf 138001460723774) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257865) (lf 882802290296651824) (lf 15638257865) (lf 15638257865))) (node (node (lf 2214731789) (lf 3539321) (lf 2214731789) (lf 2214731789)) (node (lf 11142328850567661961230) (lf 1135032464113958988) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 100344827939109294114947140) (lf 846753702068322316) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906513073) (lf 104459913625662) (lf 15906513073) (lf 15906513073))) (node (node (lf 3825410069) (lf 1026922978548154426) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 1022424877485293588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973368853) (lf 6789122476433113088020) (lf 5973368853) (lf 5973368853)) (lf 2056411)) (node (node (lf 855771900802187414) (lf 981896879556739148) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12685058221) (lf 1022421580158320678) (lf 12685058221) (lf 12685058221)) (node (lf 1576329145188302926) (lf 1153022670414479392) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3244315))) (node (node (node (lf 1384593) (lf 3391835) (lf 1384593) (lf 1384593)) (node (lf 368683) (lf 7896125297933001785398) (lf 368683) (lf 368683)) (node (lf 5436416071) (lf 1022435876628267088) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 7010609525898806263864) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7674638256168252850316) (lf 119857371365383) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959840787) (lf 1135032465053483098) (lf 3959840787) (lf 3959840787)) (node (lf 52232238784583) (lf 140746884349964) (lf 52232238784583) (lf 52232238784583)) (node (lf 679987) (lf 140750776680518) (lf 679987) (lf 679987))) (node (node (lf 50031738707987) (lf 1026938369496236039) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651925142) (lf 1022425977131155478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641372183) (lf 846758099980615700) (lf 52232641372183) (lf 52232641372183)) (lf 1153061709118554302)) (node (node (lf 3422871587) (lf 138553901432934) (lf 3422871587) (lf 3422871587)) (node (lf 105015911309471) (lf 1022424879364341808) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876195) (lf 1153012775078117412) (lf 1876195) (lf 1876195)) (lf 3309863))))) (node (node (node (node (node (lf 548869) (lf 3522861) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 8486313016404165951532) (lf 12013854883) (lf 12013854883)) (node (lf 1144019321196298398) (lf 124806381666352) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 59930430971941) (lf 7231952429390097743908) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 7379454317793767374980) (lf 3195229) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11611234467) (lf 8412643139197063512118) (lf 11611234467) (lf 11611234467)) (node (lf 7047028805) (lf 124809066020952) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 1153024871048380472) (lf 1941675) (lf 1941675))) (node (node (lf 3422773267) (lf 16912728199) (lf 3422773267) (lf 3422773267)) (node (lf 12148170899) (lf 9371981942711529554020) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465414) (lf 1153003977508569102) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007251) (lf 140751447752784) (lf 2007251) (lf 2007251))) (node (node (lf 1270064576834265098) (lf 138552827502678) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 31339772813353) (lf 1044959918186889238) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748167) (lf 8560226080294565445652) (lf 119311441748167) (lf 119311441748167)) (lf 2105597))) (node (node (node (lf 1204363) (lf 3440955) (lf 1204363) (lf 1204363)) (node (lf 125906229469349) (lf 1135024765384966188) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441185969377509408) (lf 124806918537272) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1892455) (lf 1153024869840420902) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3408231) (lf 1155085) (lf 1155085)) (node (lf 103915728511147) (lf 1135019268766269498) (lf 103915728511147) (lf 103915728511147)) (node (lf 5167996995) (lf 6789041407241773760524) (lf 5167996995) (lf 5167996995)) (node (lf 2072813) (lf 972878680756518968) (lf 2072813) (lf 2072813))) (node (node (lf 12147925139) (lf 819754097153851444) (lf 12147925139) (lf 12147925139)) (node (lf 11363446580124630417428) (lf 1022424876948422668) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12396576851988690042896) (lf 7305739393590442262542) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 974951)) (node (node (lf 10805797013) (lf 1144040758250029158) (lf 10805797013) (lf 10805797013)) (node (lf 33539064487963) (lf 1022418281220735008) (lf 33539064487963) (lf 33539064487963)) (node (lf 729161) (lf 891795195900248086) (lf 729161) (lf 729161)) (lf 3260681))) (node (node (node (lf 188423) (lf 3293509) (lf 188423) (lf 188423)) (node (lf 1035920284480454790) (lf 8486340042399976734772) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 918844288368394372) (lf 103360737542204) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076843046387410583718) (lf 7674692308155511570480) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 113810124955787) (lf 3424627) (lf 113810124955787) (lf 113810124955787)) (node (lf 8707709976289488486540) (lf 1144052856300486714) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8043708269824413548682) (lf 7674593209172499939340) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958119) (lf 972880879779774524) (lf 1958119) (lf 1958119))) (node (node (lf 118209782210711) (lf 138550679355397) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424759972) (lf 124804099964942) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 712787) (lf 8560226076996030562318) (lf 712787) (lf 712787)) (lf 7986815033)) (node (node (lf 88521357615255) (lf 138550545989684) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224227823600260169882) (lf 1022421580024102948) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 137453652033690) (lf 6789149504627947126816) (lf 137453652033690) (lf 137453652033690)) (lf 3277077))) (node (node (node (lf 598057) (lf 3244369) (lf 598057) (lf 598057)) (node (lf 11879653543) (lf 1135026964945125428) (lf 11879653543) (lf 11879653543)) (node (lf 118211393167559) (lf 124807723843652) (lf 118211393167559) (lf 118211393167559)) (node (lf 909421) (lf 936845485690978352) (lf 909421) (lf 909421))) (node (node (lf 5436219409) (lf 3383707) (lf 5436219409) (lf 5436219409)) (node (lf 401449) (lf 8486484171881704013902) (lf 401449) (lf 401449)) (node (lf 112713566560397) (lf 7674737324360576057356) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153052362330144976) (lf 107758448508996) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10268893333) (lf 138550947823623) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091751) (lf 124804502634516) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241689621) (lf 8560027921910960783380) (lf 6241689621) (lf 6241689621)) (lf 1153060609606910140)) (node (node (lf 10805829785) (lf 138552290820174) (lf 10805829785) (lf 10805829785)) (node (lf 1564735) (lf 124805710577702) (lf 1564735) (lf 1564735)) (node (lf 17248690337) (lf 7305793446681575456800) (lf 17248690337) (lf 17248690337)) (lf 3277089)))) (node (node (node (node (lf 286731) (lf 3375413) (lf 286731) (lf 286731)) (node (lf 29140078370853) (lf 1135007173198659628) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228358193) (lf 140749300326448) (lf 4228358193) (lf 4228358193)) (node (lf 13134550210374361710628) (lf 846766896073637924) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 2885787659) (lf 3244383) (lf 2885787659) (lf 2885787659)) (node (lf 12550758539) (lf 8412697182392592056374) (lf 12550758539) (lf 12550758539)) (node (lf 13490512069) (lf 140752723837016) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 7969876246530466807864) (lf 1958059) (lf 1958059))) (node (node (lf 14161191059) (lf 963864887317676076) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 1022395190134030348) (lf 12550824099) (lf 12550824099)) (node (lf 114912858300615) (lf 720654012013346830) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023603) (lf 140751984640088) (lf 2023603) (lf 2023603))) (node (node (lf 14698143899) (lf 138553095938138) (lf 14698143899) (lf 14698143899)) (node (lf 466985) (lf 1022418280818081818) (lf 466985) (lf 466985)) (node (lf 135804250415255) (lf 6936714444521079078934) (lf 135804250415255) (lf 135804250415255)) (lf 3227907))) (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 9371972904725949218860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13356277955) (lf 140749837197368) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 972868785286086694) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887797121270128132100) (lf 3309929) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103915728511141) (lf 8486430117691059191866) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107553867) (lf 1152999579327774732) (lf 6107553867) (lf 6107553867)) (node (lf 15906676941) (lf 140749837140024) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256632912558071889926) (lf 963869285364187188) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103915996995733) (lf 124803965747212) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027448525) (lf 1153022669206519822) (lf 14027448525) (lf 14027448525)) (lf 8523800663)) (node (node (lf 12684845205) (lf 139654889267326) (lf 12684845205) (lf 12684845205)) (node (lf 94905178124558541550665770) (lf 1022424878290599968) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311374549144) (lf 140747555454998) (lf 119311374549144) (lf 119311374549144)) (lf 3195149))) (node (node (node (lf 1237127) (lf 3227975) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 7896125296833490157620) (lf 1384489) (lf 1384489)) (node (lf 1026932878649892996) (lf 1044959920737026108) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047274569) (lf 8560136023695180660784) (lf 7047274569) (lf 7047274569))) (node (node (lf 927828394321764486) (lf 3252619) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4228259879) (lf 1135020369485873228) (lf 4228259879) (lf 4228259879)) (node (lf 42336231399437) (lf 7231952416195958210572) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 1044938474623057980) (lf 16040911055) (lf 16040911055))) (node (node (lf 7896026205551489900678) (lf 1144014369836744758) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857885867424645268) (lf 1022401787740766228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698602707) (lf 140747018567694) (lf 14698602707) (lf 14698602707)) (lf 206716105588792)) (node (node (lf 105014166282391) (lf 1144014371514466358) (lf 105014166282391) (lf 105014166282391)) (node (lf 33539064504365) (lf 124805576359972) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241869901) (lf 792721501521838112) (lf 6241869901) (lf 6241869901)) (lf 3211543))) (node (node (node (lf 1384583) (lf 3391829) (lf 1384583) (lf 1384583)) (node (lf 12416524453) (lf 1135033562014990388) (lf 12416524453) (lf 12416524453)) (node (lf 7896134315035445444742) (lf 140750642700356) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909411) (lf 972874282844225584) (lf 909411) (lf 909411))) (node (node (lf 14026940559) (lf 3506559) (lf 14026940559) (lf 14026940559)) (node (lf 97318323159184) (lf 1144052857642664014) (lf 97318323159184) (lf 97318323159184)) (node (lf 1062963875027697860) (lf 936825694615896076) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1153052362061512880) (lf 1153049061109858372) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 10805780629) (lf 1035940071326973957) (lf 10805780629) (lf 10805780629)) (node (lf 135802102669479) (lf 1022405086409916438) (lf 135802102669479) (lf 135802102669479)) (node (lf 1531274456344330260) (lf 7674674278363839266836) (lf 1531274456344330260) (lf 1531274456344330260)) (lf 14093884496544902529086)) (node (node (lf 10805829777) (lf 138552827691094) (lf 10805829777) (lf 10805829777)) (node (lf 516151) (lf 828759095103651888) (lf 516151) (lf 516151)) (node (lf 17181573280) (lf 8560181050895361425440) (lf 17181573280) (lf 17181573280)) (lf 3195173)))) (node (node (node (node (lf 548899) (lf 3506485) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 8412553061706957799468) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228259873) (lf 846777891659677752) (lf 4228259873) (lf 4228259873)) (node (lf 134705812644005) (lf 140748494962724) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10403029131) (lf 3514795) (lf 10403029131) (lf 10403029131)) (node (lf 26941055082509) (lf 1135032462637563958) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 17180680284) (lf 14027399365) (lf 14027399365)) (node (lf 2056363) (lf 1153029269094957112) (lf 2056363) (lf 2056363))) (node (node (lf 12013756563) (lf 1035922481221517356) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 1022405085738827788) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405666967695) (lf 6789149494732342476814) (lf 131405666967695) (lf 131405666967695)) (lf 1859763)) (node (node (lf 14698111115) (lf 138553767010404) (lf 14698111115) (lf 14698111115)) (node (lf 833265998702641304) (lf 1022425977399590938) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 972895731106496662) (lf 1153018271696814102) (lf 972895731106496662) (lf 972895731106496662)) (lf 3416479))) (node (node (node (lf 172037) (lf 3473729) (lf 172037) (lf 172037)) (node (lf 3691323431) (lf 7600878312461798129716) (lf 3691323431) (lf 3691323431)) (node (lf 14161600707) (lf 1022421581634715708) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 7010591507102250238000) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11611021453) (lf 3441003) (lf 11611021453) (lf 11611021453)) (node (lf 130304812916909) (lf 8486484160886587736122) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980291) (lf 8559955859918876213260) (lf 13758980291) (lf 13758980291)) (node (lf 15906480301) (lf 1153025970828460092) (lf 15906480301) (lf 15906480301))) (node (node (lf 10256777044238822162438) (lf 1026919680013271092) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134702859493557) (lf 1022398488803180558) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027448465) (lf 7305793436785970806798) (lf 14027448465) (lf 14027448465)) (lf 7986667575)) (node (node (lf 12684894349) (lf 138550009118764) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124557991190806554) (lf 124805307924512) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398212635) (lf 792718202986954778) (lf 51133398212635) (lf 51133398212635)) (lf 3326221))) (node (node (node (lf 204807) (lf 3375437) (lf 204807) (lf 204807)) (node (lf 7046766631) (lf 1135019268363616308) (lf 7046766631) (lf 7046766631)) (node (lf 56630151012419) (lf 140754334220348) (lf 56630151012419) (lf 56630151012419)) (node (lf 13282128667113555558440) (lf 1153025970023153712) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 2214731791) (lf 3449251) (lf 2214731791) (lf 2214731791)) (node (lf 4228177935) (lf 8412697194487219961932) (lf 4228177935) (lf 4228177935)) (node (lf 59929625501773) (lf 828739303558807564) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040730801) (lf 1153029269497610302) (lf 16040730801) (lf 16040730801))) (node (node (lf 3825410071) (lf 963872583764852794) (lf 3825410071) (lf 3825410071)) (node (lf 34638307680295) (lf 1022413882368851988) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698569875) (lf 5903633724897170210836) (lf 14698569875) (lf 14698569875)) (lf 1007675)) (node (node (lf 105014032031887) (lf 138550948642874) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 1022418281623388198) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451407) (lf 7305739403486046912544) (lf 69825364451407) (lf 69825364451407)) (lf 3326231))) (node (node (node (lf 1384581) (lf 3539285) (lf 1384581) (lf 1384581)) (node (lf 15637881001) (lf 8486340043499488362550) (lf 15637881001) (lf 15637881001)) (node (lf 8486466157489704943750) (lf 124807858077766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811051) (lf 140749300269104) (lf 811051) (lf 811051))) (node (node (lf 11879587985) (lf 113260301967438) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 1135033564296691798) (lf 3959873587) (lf 3959873587)) (node (lf 1062962225558880396) (lf 8560262104693537964044) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974931) (lf 108857960136774) (lf 974931) (lf 974931))) (node (node (lf 14563942553) (lf 981897977524863054) (lf 14563942553) (lf 14563942553)) (node (lf 135802505322647) (lf 1022418280549646358) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232775720983) (lf 1153022669609173012) (lf 52232775720983) (lf 52232775720983)) (lf 140204310388927)) (node (node (lf 2617548835) (lf 1035953269224816740) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705591) (lf 1022420481317765168) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 1044923081460252704) (lf 843875) (lf 843875)) (lf 3326245)))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1138823) (lf 1138823)) (node (lf 125905692565667) (lf 1135019267826745388) (lf 125905692565667) (lf 125905692565667)) (node (lf 3825606689) (lf 1022424879901212728) (lf 3825606689) (lf 3825606689)) (node (lf 9003074085041039229092) (lf 1153018272770555942) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476787339) (lf 3457381) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 1144052856032051254) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638077641) (lf 17181728862) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 1153030368606601272) (lf 7315693645) (lf 7315693645))) (node (node (lf 3556941843) (lf 138550008930348) (lf 3556941843) (lf 3556941843)) (node (lf 33538661720085) (lf 1022418279878557708) (lf 33538661720085) (lf 33538661720085)) (node (lf 1071971074416656526) (lf 6936768483318561112078) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16980549813)) (node (node (lf 102815008776331) (lf 138553900974087) (lf 102815008776331) (lf 102815008776331)) (node (lf 101717040758936) (lf 124804905287706) (lf 101717040758936) (lf 101717040758936)) (node (lf 1108003719927611542) (lf 828744801116946454) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3383707))) (node (node (node (lf 1220741) (lf 3490115) (lf 1220741) (lf 1220741)) (node (lf 100616656707747) (lf 9371765743541136310324) (lf 100616656707747) (lf 100616656707747)) (node (lf 6778626117) (lf 1022425979681292348) (lf 6778626117) (lf 6778626117)) (node (lf 135805189808295) (lf 828759094768107568) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 130304812884109) (lf 1135032462905999418) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698537163) (lf 6789122472035066576908) (lf 14698537163) (lf 14698537163)) (node (lf 909415) (lf 1153029269363392572) (lf 909415) (lf 909415))) (node (node (lf 118209782161559) (lf 138550545121287) (lf 118209782161559) (lf 118209782161559)) (node (lf 103915996881045) (lf 1022421578547707918) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432081) (lf 8560181040999756775438) (lf 14027432081) (lf 14027432081)) (lf 16577781975)) (node (node (lf 103364831690900) (lf 918833290633904180) (lf 103364831690900) (lf 103364831690900)) (node (lf 9224227824150620029098) (lf 1022408385884373028) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357895706) (lf 1153024869035114522) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260687))) (node (node (node (lf 335889) (lf 3359055) (lf 335889) (lf 335889)) (node (lf 3825606697) (lf 1135020367875260468) (lf 3825606697) (lf 3825606697)) (node (lf 98531217785703672605851654) (lf 1044959920871243838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257833) (lf 8560172052492199690288) (lf 15638257833) (lf 15638257833))) (node (node (lf 3288473613) (lf 3187075) (lf 3288473613) (lf 3288473613)) (node (lf 11142328850567661928462) (lf 1135033563625603148) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 100344827885064449117683724) (lf 1153024868095590412) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17248886993) (lf 140750239793214) (lf 17248886993) (lf 17248886993))) (node (node (lf 5972893717) (lf 1035930177802911802) (lf 5972893717) (lf 5972893717)) (node (lf 93696104730989123407757334) (lf 1022425976996937748) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241804309) (lf 6936696429023057936404) (lf 6241804309) (lf 6241804309)) (lf 2056379)) (node (node (lf 855771900802187406) (lf 138552156602444) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 139100905971885) (lf 1022424878693253158) (lf 139100905971885) (lf 139100905971885)) (node (lf 1576329145188270158) (lf 846764697184600096) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3277083))) (node (node (node (lf 1646737) (lf 3440987) (lf 1646737) (lf 1646737)) (node (lf 3020251171) (lf 8412634131997808754742) (lf 3020251171) (lf 3020251171)) (node (lf 5973286983) (lf 124808529150032) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 7231970454783723536440) (lf 1958125) (lf 1958125))) (node (node (lf 1204243) (lf 119857371734106) (lf 1204243) (lf 1204243)) (node (lf 92484965266054652776169490) (lf 9371972930014716657754) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535523106831) (lf 7674512145478718750734) (lf 44535523106831) (lf 44535523106831)) (node (lf 13651140118577370775602) (lf 972891875030270032) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 50031738707979) (lf 1026938371845161046) (lf 50031738707979) (lf 50031738707979)) (node (lf 9076626847213796245654) (lf 1022431474689376278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151174) (lf 1153024868632461332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1148555360443678910)) (node (node (lf 11208532131) (lf 139654889455742) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866527) (lf 1022425978875985968) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892579) (lf 6789194542823244169252) (lf 1892579) (lf 1892579)) (lf 3326247))))) (node (node (node (node (node (lf 90119) (lf 3359023) (lf 90119) (lf 90119)) (node (lf 8338730055520019054755) (lf 1135006073687015468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139650796044446) (lf 138000521199664) (lf 139650796044446) (lf 139650796044446)) (node (lf 57731139018789) (lf 828752497564123172) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1138699) (lf 3342685) (lf 1138699) (lf 1138699)) (node (lf 12550774955) (lf 1135020368009478198) (lf 12550774955) (lf 12550774955)) (node (lf 5973352521) (lf 124809066037336) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 855785090444673080) (lf 1958115) (lf 1958115))) (node (node (lf 10134659219) (lf 810742499852582956) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 1144052859119059044) (lf 12550856883) (lf 12550856883)) (node (lf 100949364581849158054887438) (lf 1153006176531857422) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2007219) (lf 140751447769168) (lf 2007219) (lf 2007219))) (node (node (lf 10671579283) (lf 1035947767908483077) (lf 10671579283) (lf 10671579283)) (node (lf 3825655861) (lf 1022405086678351898) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 140747421237268) (lf 119311441748119) (lf 119311441748119)) (lf 3162371))) (node (node (node (lf 1335435) (lf 3473723) (lf 1335435) (lf 1335435)) (node (lf 125906229502117) (lf 1135026964408254508) (lf 125906229502117) (lf 125906229502117)) (node (lf 1597507) (lf 101161714303032) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 855775194840023078) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9887652990688889487364) (lf 3424615) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 9371864826031473524794) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107537483) (lf 7969633027961332547596) (lf 6107537483) (lf 6107537483)) (node (lf 1941709) (lf 972878680890736696) (lf 1941709) (lf 1941709))) (node (node (lf 12147957909) (lf 837768495663366196) (lf 12147957909) (lf 12147957909)) (node (lf 11363464594523139899412) (lf 1022425976460066828) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12396576851988690042896) (lf 7674674275065304383502) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 974935)) (node (node (lf 10805797005) (lf 139654889193477) (lf 10805797005) (lf 10805797005)) (node (lf 33539064422427) (lf 846764697520144416) (lf 33539064422427) (lf 33539064422427)) (node (lf 729113) (lf 936831192174034966) (lf 729113) (lf 729113)) (lf 3293449))) (node (node (node (lf 319495) (lf 3342661) (lf 319495) (lf 319495)) (node (lf 8486322021408760414342) (lf 1135009372758818868) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412634141899923931268) (lf 124807186972732) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 7969840213335401267248) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 711647915559436422) (lf 3473779) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8707709974640019669132) (lf 8043708269816829296716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 6936768482219049484300) (lf 1679437) (lf 1679437)) (node (lf 2089199) (lf 1153040264479834172) (lf 2089199) (lf 2089199))) (node (node (lf 6715326495144419672198) (lf 138550680002614) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424759956) (lf 140752723230734) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 745555) (lf 1153035863346249742) (lf 745555) (lf 745555)) (lf 7047159865)) (node (node (lf 88521357615247) (lf 1144013272002838580) (lf 88521357615247) (lf 88521357615247)) (node (lf 1548349) (lf 1022424878559035428) (lf 1548349) (lf 1548349)) (node (lf 137453651968154) (lf 1153012774809681952) (lf 137453651968154) (lf 137453651968154)) (lf 3293461))) (node (node (node (lf 79791760605869320014184452) (lf 3260753) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 9371927873127721943092) (lf 12416524455) (lf 12416524455)) (node (lf 127008023060679) (lf 124807723860036) (lf 127008023060679) (lf 127008023060679)) (node (lf 893027) (lf 936845485825196080) (lf 893027) (lf 893027))) (node (node (lf 9731956877) (lf 3408255) (lf 9731956877) (lf 9731956877)) (node (lf 401425) (lf 1135026966689955918) (lf 401425) (lf 401425)) (node (lf 130306155323589) (lf 7969885229540465754124) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153052362330144944) (lf 1044942872669552708) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10805780631) (lf 138550948454458) (lf 10805780631) (lf 10805780631)) (node (lf 105015777091735) (lf 1044959918052671508) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531274456747098180) (lf 6936768486617095995412) (lf 1531274456747098180) (lf 1531274456747098180)) (lf 1139548161054703804)) (node (node (lf 10805829777) (lf 1144027565653999694) (lf 10805829777) (lf 10805829777)) (node (lf 4228341815) (lf 124805710594086) (lf 4228341815) (lf 4228341815)) (node (lf 17181638864) (lf 882793494069411872) (lf 17181638864) (lf 17181638864)) (lf 3293473)))) (node (node (node (node (lf 548875) (lf 3391797) (lf 548875) (lf 548875)) (node (lf 55528894308389) (lf 9371765739143089799212) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228358177) (lf 140752723509296) (lf 4228358177) (lf 4228358177)) (node (lf 13134568224772871192612) (lf 846766896207855652) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1812062219) (lf 3277151) (lf 1812062219) (lf 1812062219)) (node (lf 837764100167843978) (lf 8486484158687564480566) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027399367) (lf 15234482268) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 882806688208945208) (lf 1859787) (lf 1859787))) (node (node (lf 10403111059) (lf 981879285827190828) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 1022398488668962828) (lf 12550824083) (lf 12550824083)) (node (lf 114912858300559) (lf 1153009475066789902) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056419) (lf 127550328914012) (lf 2056419) (lf 2056419))) (node (node (lf 12550627475) (lf 1035953265466703877) (lf 12550627475) (lf 12550627475)) (node (lf 466969) (lf 846761398985261082) (lf 466969) (lf 466969)) (node (lf 118211661586583) (lf 6936768487716607623190) (lf 118211661586583) (lf 118211661586583)) (lf 3260675))) (node (node (node (lf 1597603) (lf 3375425) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 1135033561478119468) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624713411) (lf 140752723574840) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 91265774092326) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9887797121270329483268) (lf 3342697) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318390243469) (lf 1135020368277913658) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107521091) (lf 6789068428839538032652) (lf 6107521091) (lf 6107521091)) (node (lf 15906676909) (lf 1044936275599802424) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777027746147745798) (lf 981883680853491717) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 99517816152213) (lf 124803965763596) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027448525) (lf 1153024868229808142) (lf 14027448525) (lf 14027448525)) (lf 8523800631)) (node (node (lf 12684845197) (lf 810742501530304556) (lf 12684845197) (lf 12684845197)) (node (lf 94905178124558541550665754) (lf 1022425977802244128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 6789194537325686030362) (lf 1794139) (lf 1794139)) (lf 3244301))) (node (node (node (lf 1368199) (lf 3260743) (lf 1368199) (lf 1368199)) (node (lf 2751782949) (lf 8043699249423435006004) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 140750105632828) (lf 1630279) (lf 1630279)) (node (lf 7047274537) (lf 1153024870511509552) (lf 7047274537) (lf 7047274537))) (node (node (lf 927828394254614662) (lf 3375481) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288653839) (lf 8486466156383682871372) (lf 3288653839) (lf 3288653839)) (node (lf 51132458688525) (lf 7305739392490930634764) (lf 51132458688525) (lf 51132458688525)) (node (lf 17114718415) (lf 140750105591868) (lf 17114718415) (lf 17114718415))) (node (node (lf 1253401) (lf 1144014369970962486) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 1022405086275698708) (lf 1499191) (lf 1499191)) (node (lf 14430134467) (lf 1044913185855619086) (lf 14430134467) (lf 14430134467)) (lf 206715166064696)) (node (node (lf 105014166282383) (lf 918836589168787514) (lf 105014166282383) (lf 105014166282383)) (node (lf 4094074925) (lf 124805576376356) (lf 4094074925) (lf 4094074925)) (node (lf 191321265094732) (lf 792721501656055840) (lf 191321265094732) (lf 191321265094732)) (lf 3227927))) (node (node (node (lf 1646727) (lf 3424597) (lf 1646727) (lf 1646727)) (node (lf 15637749925) (lf 9371981916323250487348) (lf 15637749925) (lf 15637749925)) (node (lf 8486430125394151096454) (lf 1022431477910601798) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 1153040263674527792) (lf 909387) (lf 909387))) (node (node (lf 10805715085) (lf 3539327) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 1135026967226826838) (lf 1466419) (lf 1466419)) (node (lf 936861435992506508) (lf 8560226075896518934540) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153051262549885104) (lf 7969930297422576746566) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 12416393365) (lf 1035940073541779532) (lf 12416393365) (lf 12416393365)) (node (lf 135802102669463) (lf 1022407285433204758) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 7969822183543728963604) (lf 1761367) (lf 1761367)) (lf 14093884496544902398014)) (node (node (lf 1319065) (lf 1144031963700510806) (lf 1319065) (lf 1319065)) (node (lf 8523341879) (lf 1022418282294476848) (lf 8523341879) (lf 8523341879)) (node (lf 140751985574048) (lf 936836689732173856) (lf 140751985574048) (lf 140751985574048)) (lf 3227941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 1135009372221947948) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094107697) (lf 1022420481854636088) (lf 4094107697) (lf 4094107697)) (node (lf 128108474179749) (lf 1153049058962374692) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11476770955) (lf 3375461) (lf 11476770955) (lf 11476770955)) (node (lf 33538393350157) (lf 9371972910223507357750) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270277) (lf 17181728860) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 7674737348549831868472) (lf 1663147) (lf 1663147))) (node (node (lf 14161240211) (lf 138550008184837) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286629) (lf 1022407284762116108) (lf 33538930286629) (lf 33538930286629)) (node (lf 1071971074416656582) (lf 7305658328797149446158) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1728691)) (node (node (lf 14698373275) (lf 138553766739975) (lf 14698373275) (lf 14698373275)) (node (lf 101717040857256) (lf 1022431474957811738) (lf 101717040857256) (lf 101717040857256)) (node (lf 1108004270019068054) (lf 6936804516513626652694) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3482023))) (node (node (node (lf 303109) (lf 3522881) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 8043600170231632674868) (lf 56628540153895) (lf 56628540153895)) (node (lf 8338874188302428700867) (lf 882808887701962812) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288199) (lf 7231952435987167510576) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 13758505101) (lf 3457387) (lf 13758505101) (lf 13758505101)) (node (lf 130304007577741) (lf 1135026965347778618) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698520779) (lf 6789077436038792790028) (lf 14698520779) (lf 14698520779)) (node (lf 1957999) (lf 7969876248729490063420) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834835) (lf 1035926877187244037) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973625493) (lf 1022405085873045518) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448465) (lf 8560172033800502018062) (lf 14027448465) (lf 14027448465)) (lf 17114783975)) (node (node (lf 12684796045) (lf 1144008873956327468) (lf 12684796045) (lf 12684796045)) (node (lf 105016045559963) (lf 124805307940896) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909840411) (lf 1153018271965249562) (lf 52232909840411) (lf 52232909840411)) (lf 3162383))) (node (node (node (lf 335879) (lf 3440973) (lf 335879) (lf 335879)) (node (lf 3288670245) (lf 9371864822732938641460) (lf 3288670245) (lf 3288670245)) (node (lf 56630687883331) (lf 1022424880303865918) (lf 56630687883331) (lf 56630687883331)) (node (lf 15638257893) (lf 7674728336952530599984) (lf 15638257893) (lf 15638257893))) (node (node (lf 3288473615) (lf 3473785) (lf 3288473615) (lf 3288473615)) (node (lf 11142112670088564097038) (lf 1135026966555738188) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 51132727140365) (lf 8560117989505461846028) (lf 51132727140365) (lf 51132727140365)) (node (lf 17248919761) (lf 891817185998585918) (lf 17248919761) (lf 17248919761))) (node (node (lf 5972893719) (lf 963872583899070522) (lf 5972893719) (lf 5972893719)) (node (lf 34638307581975) (lf 1022418280415428628) (lf 34638307581975) (lf 34638307581975)) (node (lf 981902380672499858) (lf 6789077440436839301140) (lf 981902380672499858) (lf 981902380672499858)) (lf 2072827)) (node (node (lf 105014031999119) (lf 1144016570537721914) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685107373) (lf 846767996055027750) (lf 12685107373) (lf 12685107373)) (node (lf 69825364418639) (lf 828750298540867616) (lf 69825364418639) (lf 69825364418639)) (lf 3162395))) (node (node (node (lf 1646725) (lf 3424599) (lf 1646725) (lf 1646725)) (node (lf 8560118009301034123428) (lf 1135009372893036598) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 1044959921408114758) (lf 1646665) (lf 1646665)) (node (lf 1007659) (lf 140749300285488) (lf 1007659) (lf 1007659))) (node (node (lf 14027071633) (lf 117658348478550) (lf 14027071633) (lf 14027071633)) (node (lf 3691405331) (lf 1144052858179534934) (lf 3691405331) (lf 3691405331)) (node (lf 1062963875027648652) (lf 76972122931212) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974899) (lf 1044943972181180486) (lf 974899) (lf 974899))) (node (node (lf 14564139161) (lf 138552290615374) (lf 14564139161) (lf 14564139161)) (node (lf 135801968320663) (lf 846759199962005526) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 7231970434992514236436) (lf 48934106488855) (lf 48934106488855)) (lf 1153061709118619886)) (node (node (lf 2885984291) (lf 138553767215204) (lf 2885984291) (lf 2885984291)) (node (lf 8523341883) (lf 1130506872374657072) (lf 8523341883) (lf 8523341883)) (node (lf 811075) (lf 140748226527264) (lf 811075) (lf 811075)) (lf 3162407)))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 9371864818334892130348) (lf 125906229436579) (lf 125906229436579)) (node (lf 1441185969646010416) (lf 1022425979412856888) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 8707908163813707907236) (lf 8560118003799113007142) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13624270987) (lf 3506533) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 7896125300132025040954) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143177) (lf 140753059471464) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 7969930289725995352120) (lf 7315693613) (lf 7315693613))) (node (node (lf 3556974613) (lf 1144008872278605868) (lf 3556974613) (lf 3556974613)) (node (lf 93089501971846011145191444) (lf 846753702403866636) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1071971074416623758) (lf 792711605917188110) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16443547829)) (node (node (lf 120407194820747) (lf 138553901244518) (lf 120407194820747) (lf 120407194820747)) (node (lf 101716906541208) (lf 1022407286104293408) (lf 101716906541208) (lf 101716906541208)) (node (lf 1777753) (lf 1153022669743390742) (lf 1777753) (lf 1777753)) (lf 3178761))) (node (node (node (lf 1351813) (lf 3178821) (lf 1351813) (lf 1351813)) (node (lf 127005875314855) (lf 7527109350565335220276) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681079912863791333380) (lf 936852083230507068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 1153022671488221232) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5301739535) (lf 3482023) (lf 5301739535) (lf 5301739535)) (node (lf 6936768500368374268044) (lf 9371972912422530613306) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893197963) (lf 738667311011233804) (lf 13893197963) (lf 13893197963)) (node (lf 8523735119) (lf 1153030368875036732) (lf 8523735119) (lf 8523735119))) (node (node (lf 100615985488019) (lf 138550545801268) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702859460773) (lf 1022424877082640398) (lf 134702859460773) (lf 134702859460773)) (node (lf 1712329) (lf 1153030365788028942) (lf 1712329) (lf 1712329)) (lf 16577781943)) (node (node (lf 103364831690892) (lf 927840489888661556) (lf 103364831690892) (lf 103364831690892)) (node (lf 9224227824150620029082) (lf 1022418281489170468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584816600607743361050) (lf 6789140497428692369440) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326223))) (node (node (node (lf 598033) (lf 3457359) (lf 598033) (lf 598033)) (node (lf 7046832169) (lf 9371873829932193398836) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821732469624815622) (lf 1022425980218163268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 1153029268558086192) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435957261) (lf 3219847) (lf 5435957261) (lf 5435957261)) (node (lf 11142328850567259275278) (lf 1144052857508446284) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 100344827939107644646129676) (lf 855760901188861964) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248886961) (lf 8560181070686570725444) (lf 17248886961) (lf 17248886961))) (node (node (lf 3825475609) (lf 1035930177937129530) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730988573316399126) (lf 1022431474555158548) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241853509) (lf 720657310548230164) (lf 6241853509) (lf 6241853509)) (lf 1153060609606975724)) (node (node (lf 855771900802154638) (lf 1144026466142371916) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 16980091061) (lf 1022425978204897318) (lf 16980091061) (lf 16980091061)) (node (lf 17248755921) (lf 1153024869437767712) (lf 17248755921) (lf 17248755921)) (lf 3178785))) (node (node (node (lf 1384601) (lf 3473755) (lf 1384601) (lf 1384601)) (node (lf 3959791659) (lf 1135019268497834038) (lf 3959791659) (lf 3959791659)) (node (lf 7047028807) (lf 124808529166416) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 7305757431078695960632) (lf 1941731) (lf 1941731))) (node (node (lf 1543675923) (lf 16912728069) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 1135033564565127258) (lf 12282405043) (lf 12282405043)) (node (lf 61029271347279) (lf 1153002877996924942) (lf 61029271347279) (lf 61029271347279)) (node (lf 2023669) (lf 8560262142076933308496) (lf 2023669) (lf 2023669))) (node (node (lf 1270046982567772170) (lf 138552827101189) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9076653868811560468630) (lf 1022435872735952918) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 855765299235373076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249067261)) (node (node (lf 11476967587) (lf 7527082324569524437036) (lf 11476967587) (lf 11476967587)) (node (lf 140200551833759) (lf 1022431476434206768) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859779) (lf 6936768495413189017636) (lf 1859779) (lf 1859779)) (lf 3375405))))))
set_option maxRecDepth 524288 in
private def p32616 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28c7ca50719c3238cc1a98d8ea0df377c742841d1c9d41b60168025098941ae0e181bd012a02ea317c6b90c5d1436286843308dd41a604f80c8a0cf27942eb89eca0cb1a7c108829ca0c71d4c3a88b00a0c301442ca4eed839e17ba714cd33059e38a2715ce2b1dd9417e25f80c5014541762488497086d416e0bb8394a0b31b24259851c86ff4154015810f048a0dfa82bc06d004208b282ac04d009e0dfa829c8e3112d20862fa86bd0e6608e4317479d8f3a2082401c8bf100541467088d7d06363a12827c6c90a66147a826cf1b0841412e1408fd49e570a0479542a5854a1a62824c23305c20b62823c6c90a661baa822c6c50dcd410e17182111c0516ee2a485d30b75217e45f885ea083174c3b54ee18b0a1c62715ce2b0c563b8281fc2f3064140f67ec9032a0770c041e9834aa0730c8444ec89d117e204a81bc27f07963f5281ac89b11aa2002812c2e3204940ce178838306b140c634686ea906f20dc37e883911953cbe79786fc900f23944034be9849e2fa280bd01700cd40be0339017015d40b636485330dc940ae038807505d940a63628640a04f3d14417502584f60b62811c8bf11391e260218788a0431ae431647a3919a1e8c03347e990d2078c41687e8a03f14a47facff500cd3fe60338ff9042540760b48084a037162c0ef47cb91ba1f2a800c1732001230e47088c30df940660f1900fa01e1f3a3e1c8df0f85405e80387a0a02b03fc0974f6782d6051a3d6cf670f59404e2a08084903b235440e48c591aa231437e480f91c2203a808c7df0f6f23743db500f919a1f8a7f3d00f1fce2bba807c5d30bae2b9a806c3eb07de29da805c5cd15bd4026431900791be1eb2802c14506f9400e0ba900181ea02127ffc3cb07922474113893e9ffb03dc0424ffb816a0b12570c5d30baa2b827fcc7ed0f413fde033852b1feb1e8c46688649fe70bac0424ff184e20bb23f7c8cd0fdd3fbe3ac875d080d3fb607680849fd73c6c20f4fe982ee02127f3c5d515c53f960aa81630afd3f8e0c58f2787ae3c9a7f0c30f061a3e6a7efc82b1072220a43bc8d510ed3f7607c80849fb720e44154fd9903e22a645f88a89eff1d541fa8f7e9faf0b8c16d476d8ea21db437b83ac9fab1d541f38f7e90bb239442e4fd38e561ae43b54fd181d603227e7c68f0e2617227e6c4590c593f2e138839e9f930b8c2114fc7896613b27e2c49901093e7e3ae8f1707863c64186830f1f3d3f0e3ef87d791ba1f5a3d2c7a500cd3c5e3ae869705160a3478b4fc18a9215fa7dfc63b0cc51e763ce87fe9f7b1a9c37248b7916e19ea7ddc6c70eed3ee63b187050b853e7639c87768b971d7438b830d061e3e742e54fad83163eb27dac6b51f693ede14383d71f6b02e4162487991ca21e23b8c7510ee13ece35f87709f631b1c3bd4faf8e5e1dba7d6c75d060e0fec1df459b84e60bb22cac59b0e1616527d5c6c10ea21cbc1fc876c9f5312fc25d80309f4f1d4439586b90ed918c62fa86309f4b17f4366846b0e7a191a7c6c4b31f1922c63ce88b10cf53e8e3548de9048922062fe860104891e663cc88809f43238443d4f9f89863e7626080309f3712e425a80309f331dac3cac79510f53e5e45388e89f2b17fc30080309f271d441f887709f231cb42eb876a90b322fc42c4f8f8d621d923c4c7890f6e03027c6c6b509d53e2e2a385cd0b713e263a8876c9f0f17ec38d86ab0c393e162fd86af09d53e0e3a0814506f51e5e3a88796914f2354453480985020b621ccc3990cf51e5e13d83f10ee623ac3cb880905c60b627c0c0b9058d3dfe17a83ac8ed71d443b54f7d82ee0e7a7bdc7510ee63dd416e4f79917e20227bbc75105020fdc16f87731eeb202445f88ea9ee7041c0944243809e090a3d2c8bd0f493dc6185871902260dea7b7c42d08dd18d6027863504893db6020809909ca02ea1a6c03f04c607f4116434386861c1c1a64f6b809e09941214f6986d20e727b3c8df0fc106162a685c48307061400581829ecb043408587189ec70c041de4f61828e1d040a44f5f85fe0dea7aec03d02de02127abc63b09263d5a7adc1fd045537b60288433096611b26f4c26504c60b026f2cde51bda11e46f44de588fe12146f244eb8eba0a1c34c42bb80760aec27580ba9eaf013c7ab4f59809e099c0424f57848e00bc2384f5580a2124c0424f53834a06a41a54f51836206d41a547ed91be1fb27a7c263009e07f41234007809e09941244001801e001c000806708b61e7c424c8dd10913d3629c80849e9707a42f54f498eae1aac38d87609e8f12740424f2f918a235441248b98eb63cba0cfc85b0cf61e6445c419b8336067c0184f4591ca20827a1c75105ea1cbc1da8f2d0ed91e563ca88e69e8311a40184f3f8ea20fdc36082810ee23cb41d84f298be61a7c7944f3d828a165a79dc8790a8e10f43ce886b0acd186e2fd861a9e731d0438c4f378eb612dc2e44f358ea21afc256876b0dea16e23cdc79b106d3cce22080309e631d6c2a68f2f897a170a792c75b1e493cb6473882391c2208a795c2f307593ca6108860e9e4f0a1c1e04f25897a3c8e2a685ca9e431d44360827b0eda22ce33d88e7073323844594397873201fc1cb4f1f87161d3278ec2e30d820fc420f876d1e3720bc471c8e511c53c662e4871707853c5e2e485530aaa00c278ac73b0ef9) (ReplayFast.packedGroup 6 0x3dda887c89b0e9944363d187baa2170bd41d7510982d6053237ec8170df9441e1338248a20b1a341de510385c6107a880c173073943fe1e882c4a1fb0c041a350b587ae42d287dc167028d43262a290c8a1f3089c87bc6af0c453e7e0cb8f9ea1eb12dc86f50f387c21d9a878c3cb04fe0ec27fac3010e31149e7fa8526a1df0e2c19150ed8f3223b43b740cf813a033a875c2871ec543a610d82c0a1cf12dc2e150e588d6145a871c4310889438639b86cb0eed437e35a80b909e5437641c88648b73238c2dc866f0ed5436e8118608a1b31924227863ea1af192486ac59f0e9122464488654a1a710b423650d1887a159c26d885910e1433e2a485a1200143361348242a1973e842dc50c98b4215f2863c6ab0e361d7a862c7492187225446750c18d5a110c30d50bf9186239a85ec381068942663559098a00310f480050bb8136031a85cc5230a0942de325874aa16b0a1c1e150b387a60f0a858c271072942be2be887710f942b604d80cea157192c7d7c69d1f5d40062e69001114542a629685eca14f089c1a250a591ce3e8445150a3887a3ba2850c029018d427e3c587b8a13b04c484dc7cb0f25426638d861aa12f026c06450958d061d7a849c52d212312cc28b508f8c1242362b38873113d422e07680cca1131b3c7ce5087887a3baa83ec68b0eed41ee22484f0a05f09ac11850218a8e405625685b8a003159c437887c9f9b043c0a34fb98a9a170a7d7c43d0c113e8e14083b49f1717ec30d861f0e021c7c1358699054608a27c0c6cf0eed3dee43b857c9eef09ec45745198d1614627a1c42d08e13cf632587489e6b1e1c3c94f2b8b421d22451c4a711453c76024907c9e3300cc81748e5809641ea1bfc30b06fd23860278fa291bf1b047bd48dd8ea23c7246ac7311f99234e3ad8fb88f2f1b043cb48cd8d823dda465c75d1e3123262ea8f34918f0fd47a1462f8bea18ba460c7411e7922fe3aa8f2a917b011480a48bb8bea408245bc271200116ee3a885ba916b1ad47c048ab8ea23eba451c7531f150ec63aa83b08c1317cc3044121806a0482316c5f50c59085601b8214842f00dc10b4213806e084a21fc039087d02ae01980aa815b00cc05640a78066029a054c033015102be01980ae82630114098412f808a04ba09ac045026904ce0228132825b011409640c18086030211dc04704751176024845c88bf012422f445b8092116a231c04908c5118602484608edf1d443b7486d91c221b244cc8e11131202e472880a8f4f23943d3489591ca228a40cc8e510311e3e45e878e8fe322f43f847b1917a1ec2433c8bd11551ef645e87bc909f22f4433484d917a213a3c6c8cd0f19210e46688428f9f23343e74839919a213240bc839102d201641c8804885722542154873912a21ca42dc89510b522be45f88b691372354469481191aa2042437c8d510dd224e46a889a905b20b44494887905a221a423c82d108d22b641688ae90d320b44344853905a214a448c89111591fee44887fa8fe722443f9478b91be1e2a442c8df1109210646f88408fb3237c3ec42fd91ba0bf23c3c8dd0f0d222646e88888fef23743fb46fd91961bf241ec8c90df920ee46386fc9017230437e467b917619ea3d4c8b50cf510ae41e842a8f4f20ec21542fd90160bf2033c7a900cd1e863d380668f3f1e8403347938f3e019a00bc793002d1e3e3c780168f231e4400b478d8f1a005a3c5c78b002d421621e869d09be029416390838412183a415c82b107223bc3b9487b91ce238443d85c09f671d447d943ad8eaa0eb21dac75507690ebe3aa83ae87671d541d947738ea21dca2dec7530b7917063a985c08b731d4c2dc45bf8ea616fa305c5f30c1518362f9860c8c1f17cc307450d80a21432834c04b20d141762ff905c9ecf01347b34fd180963f42814c5fd2051416629790589f6f1ad47db4f278eba3c9a7f1c75d1fc53ec63ac8fb09f771d647dd4f9d8eb23e727b0c04d1ec118d61328634a103098c1214f73807a3dca7b7c0511edd3e3e3ab8f8e9f231afc7c84f238eb63c8a0c2c75b03093d8e3ae8f629eb7098c7ad4f5784d23d5a15dc0f3057509160278244848f013c123424b809e092a238c05108e111d6028847488df0144237446d80a211b2239c05108e51de63ac87788ef71d643bd47778eb21dda3bec7590ef93c563ac8f148493013c124422b807e08aa2e3c75b0b8d17163ad85c4878b1d741e245c38eb6170a2e4c75b0b911d8e3ab8762840f180410344378bfe10da065c04b0195033e02580ce8c8f17f43234149809a05220a5c04d02950536026814c819b012c06640c78096031a064c04b019102ee01d80ba825300f40944147809a051a30ec5fb0c3918862fd86208c8b17f432246438bfa190a320c5fd0c8118fe2fe863e845300fc1144231807e08c2116c03f045908be01f822e888f0104223444580821112225c041089511260208448889b010422643bd8eba0ef21dfc75d077d0f063ae83c087871d741e1461f8bf6187a311c5fb0c451d9e3ab87668ecb1d5c3b247618eae1d823afc7570ebd415e01f90569f9f1d6c7e74881809e2202660c297052633023c3c787002d41fe27c8528a0fb11ec80f507b818e027404f8698a0f311c42ff84350e3141de38c8119014541d6348828d05161c64839c54f0aa200c2051c6910d1e)) (q (ReplayFast.packedGroup 6 0x52c040846d24c714cc2f745918b1e164438c497b808e346c4bd8371040a498c8bb8d2ca4c710747b58d2092f709941338d21083a34b2310cd4b008e346c0248d3f16923d0c69c92631e9e3d5c68986211aa6181c2d0897aa4c701341bb837120f2123c2f7526184ce091a7b9c1651ee5497e0fe8228a4bb0c1c39f837aa4b70c3414583bca19b191c866863ea4b31a3434286610dd1495e35684410c45495635a82c699b7336c70782951c95494607490ba8db71b6c36a86988b9706842e59250a4a712dc2e3525183423c5c1e245cb8e2e172a927c5490b81443e1f788ab0712443c4745223887a488a926c7bd0fb9492e35283d522711bbe2e0879911da3e42376c6ef0cfa1bb2924c6a70a761b9246ac5f511a9491e0b381488e6b0bc439a880aa48b11ac8a092430b3a191c7b382690056090a2e5c5c90986172a921c46b0e7a164a820c72d208149067ed88ef1f11484e34f838b0422484a91fc26b05d948f623581450b29430e3a490c30c5948ee1828f65069548e67c48671075948de408889b118a0c8c2ad874ca07f0e2c81f52358cea0eac46152338d7e46a2918c6570d8a1b920f5c1eb0b5617ba917c6c71f3948b6267829ea4571d1c2b3522991621ffa41dc8af107545b68b68f888dfb466c17886fca44f438c222842d0b254896811887ea447182426d922190b6227a118c26f0461487e24c844ca43b0bc4405521b87d646a290cc38907ce40dc813d027083d485e17f8718a42b09fc1d650bd8e7e1c627e3c52d1f8d182e47588e92046226c305874b041242f2909c60b0e96226446850dba1b6235a908c305024a0d1a907c2c9058a086c1448030a41b04ac7af50838872420a789c62b1e25482e0bc83b49e6f153479b51178d5e445a904c5ff08ee17ec63a844908f2319a8ecd1d90889481e0a592058226044438c520388b61efe42987bea403009c8ffc0e923fb072c06344f782d6162c0a444ef89ee1a0c27747e981c61fa429251fb861a0a2c1e151f982d2099c1b5839aa3ef1f2c09651f58066037c3c951f38c22139c22346378c6e162423851f18d0a1a5c27951ef866e04a28f6c49f0cc6188c3518662a3d71c7c311451f90a61f5228cc5190a3d29e61f883e907da29e28f4c08320f5479e33e868b09e5479641784208f13023c3c451e388fe1e8a8f0c6b323bf1c743b351dd804602128edc30b060a0e6a8c6c0e723194766296846ca3af03b428980caa3ab0804116434184de00ac7b2834123a7185411651d18242002c05351cf8f8e084a8e6c36f06c61c623d9c7f30f65472e30b8448a3931ef444751c7813a032a8e2c5b10fb5470e00580a8a3831f2c45e51bf842e46f611d87f70fd51f1e3f987c6a3770d4c0fa823aa36702248d951b9a00e1ee28a8d1510151455e0909157025d46de18d81210f8a1ec43f880a9001a085a8d9c0c123661ee23edc103030204bc3e787daa36b184c22451b3a00e02a28d8c1810fae1eaa8d7c09301ce03223b6c8e31e8a1db28d6c831105e208c471876ca3571c54384837ca3531d548d388af104e23ac3b651a78de61be48d2cf891e5a0eb28d1c4bd0b913d0683991730b2605047a051a184d608b28cfc34706964676136822aa3370bc41c18320a3331eec3e7812ea32f07d410b823b0c0618943314fc580823f12009c7a500ce1f4442981310026116a8cac48701c6407a8c9c6170899464652383cb140d463e1e783c9142d463604980baa317030c20351618966437a0e7c52f0d921a9c0e786e904ea12cc28b851d22c213cc0738f5502e617a28c4c86d11a1461e391874b11ae233c81188e30c1219947c44f2f9e5e22fa8c2c7290e4e2a2a8c1c80b119d3fbe3a581ff8dee0eb20e7c6c90a5e12cc28e86a703fe073c7f75181820604b28bfc16f06660e7a8b2c08f018107fe259852f0d9217f42fd81ff04ea198c249851683ff1c242fe86010a5e1a9c25991610d921ba413881ff20b2012c8b180c503ae145c8b98f4322c907fe84884b303fe14728bec16f069507fe384870f0bfa12cc07581ff018e3d0c04984f097c731c45f1862b19113fbe0758fef11c945ee138917981720bb28bbc1690739073e0e785e8a2eb20b43ea5173a0e6165a8b8c72b1f4e3e5c45d516f823200c28b3c28105b541ee040839c9e8712347a141ff84e20144259916108d2119404281690b2e1c1438b871303fe459c83d516d913623a28b5c1f5042545a6157822aa2cf1a6428e82a722c507fe02885fb0c3a1a6438c81ff0a3a02748395165817213c28b1c0eb05d94586020803b09e1457e14383c0a2bb059c0a640cd81d203328adc6cd0482191a8acc12122af1f0c3e651558d0a0f0a8a9c25b0f4944be34e912ea2a31ec43e2514f85e60f241d7514d894e137a8a5c0df0a5640240555149821e05228a3c38305e20d6a8a2c28707ae0ef28a1c68d07894506366873d08d618fa89fc2110c1544f617888c4a2771b043b851398e3a1d8289bc725118944d638f8718a267036c057513184220c82897c43d0c1d44b6113834aa2571024894c3d32221449e1c4874ca24b3ea434c50a78e3e429a891d075078544163bc877b0e1a4412890c52d0966439636690e4a23f1c7c30d511d812600c288dc5a10afd44660b28146a22f089c30e511584720b62889c73d0c813f667ec8358a2230c041df4f778d86) (ReplayFast.packedGroup 6 0xe4c2a891cb1c82158c72392ab893e16b28bbcbf517ee0d046b3824d005608b430b8e4122ee05dc2b18e46a2ef09341cf4111849a2fd45fb811122ee38cc1b5836f1c3209541278e4d266637fa8bbc11122ee2fd45fb825304b2098470c8dff1c9a0ddc9554111849a4cdc719816902220e5299cc01f003612547fe5337849a00ac129933584863862955d2cf240945de088838d1c6504468bb8e4d022209345fa8bf725560dac39f8e192666093c6ff52ab82d209341ce5177849a09541308e191c660dac8bb4111849a00ac0888e4d04aa098470c92ab1c6504460838d67049a2fd45fb8111240a1c7c331849f0932391c2b18e408223041c088824d0dfe0d1c0b4836f07394cce089802b240a0ca48e95331848e386289ac2ff2269109e0168427029215bc22d532f885a123422251c981b214042d880c12392176a996c1a71b614cae0778cc701d2347404480f71c8a06949938db10f56040c3eb8180a64f4c9c724532981be134c0545327836206946638db101be135c992c08b01514bfe43288631072401c97f932388f6116a990c153203204ba98fc27501094c760e29148a637125c042531981124c5e06980c0a62b05dc1ce5313892211b2988c429261f15ec22d530d820e075c0a4530b8bbe393a984c36906c21c62983c26f1ea94c16367877aa607178c727530184ea0e7a97fc00f01514bf6129824f1c660cdc6ff51e38092478a19cc01b003e021200cc019003a0212194c33906521c6297dc47b09f614928e8d00723a14be626c80a8a5ef10bc22352f5865208b2979c2750cc54bc6094832b06761c62977c6cd0c81025e04b80990d314bb630b8446a5d7140406052e981c6036468551cb8932472a92fc26324bd4b9e27e80c0a5cb0dcc7b552e380f6020c05d802908894b86214862b08b94b7e0ea90ba8157022426980aaa5bb05ac8a452db807603bc04252d98a1e145434c52a78a3212cc28b92a723cd4b5e1e483e9117d1db61f5827f0ed947861ee91e0a5ab10c4225500ba0162c02969c6a320591ece2bb812e89c703cc2718099017502b605687b322d54b46080831b02410a8614a80aa85370a6c33582a0a59f18541a652cd83ea011c3cf87ed05c6084a965c04708fe18ac3d087fb04754b26017802b089202040945153806e055c022848b22a54b1e0a98103203204b2962c10f1ecd4b0e12781f5042d4b0613a826d0c394afe03c807d0b593d1e07c8f46a57b00e424187a4914b4ae42098c349133226445252bba5762fd420e8c16a577106420d8beea57310642078c1aa56f026c7ca52b18d224ac295ac04d009e46aa5a0c0d516814ace471876ea5630b1c94f82c4a1e71acc38190f2a55f0c640ad8120a53b054407f812c97d34a74634848119012ef65de8be917a14ab618e916aa5570dac12352a981ce4a9e04980c6a54b00fc01d82c6a547036c950c08b014d4a7e2fd8601234145f61cb917d07392ef612d825517794a76244848518c13fe60fa8ff8a537036c0718b28a3a31f0c8e85299866e49ba94bc09301954a563e8812ea52701ec03c839ea5230204041839ea51f16c45c0528d814e4a2e3d681e2a51317ec2fe82750cc602041cf526f8bf6180493752879e8a2032942c51308dd4a0e3038baca503054c097527f8e121c4c2cb527d893e198a93dc5fb0c0209bc116508f8d3a10f48474c8d98d6158c64652798bf617fc224503d8e660fb44108239207949de17482750dcd49a601e9268a4eb2f445b3831b18550ebe4738823075d49ce615841d181549c60bb808504e209b4161526f84da08b2607cbbb185e1074607526d98ea321c2bb8b82a4d709941225269821202547ca51178efe3eea7dfc3e1032b1c6c3b34191832a06440184f158d9e3c527b8c71f222d34ce2498fbe840b01141028d0496931abc30d497b82d6162c0a54205808e346c0248d3f040a2d241b58d2d1a6618f46a58f71092625ea7b8c71f008e346c02492691a7d34ce0248d3f1a6618f46a54d339ee633fc0248d3f0ac634e42468205009234fc6999264969308140248d3f1692162c6a58f7124d634e4932871f1a67184c6998d52a4d749ac67f80491a7e2d242c585631a9549ae7b880491a7e2d242c58d4b040a011c68d8f7306761c7c69692698e8e354c7dfc2691f7d499621684489ee3012469f8b490b16352c2468d390abe35325a4c0471a36012469f8f571aa62d246a58f710102020c3a3839d1a593dc65a48d4b009234fc0238d1b1eae354c7b8814b02d249927b8c205005a041c67f8d330e3e11242b18d389a67011c68d91f924c92d260248d3f02d611d2102c0491a7e081431ec16b0c43162c23ac4910b5908163108d0f02ce352c0238d1b009234fc5a48b4708ea081431d863d1aa648140a381cd1a663dc488092658e8e34b2102c0471a36012469f8b49168e0814016802b0222091c2c8808308e108160b380471a36012469f8b49168e052c0a38591039a081469982471ee309941338d21082234b223acd4b008e346c0248d3f009a2d245a3837306ee0dc41b58f710e32164469684350aae499483c8475091e12f4933c6c90a3949960238d1b009234fc31d897b8e8e354a310c0471a36012469f8b49168e07844bd85910c4249941b9836b1a66104c6965265809234fc5a3897b1692011c68d863d0e3210d4902859103c2))) (q (q (ReplayFast.packedGroup 6 0xe401b8e41239637fa838c49301fa044400981091b62041c6c782a91b9600b4085810d0c6e4c9c66380e302a6007c01587b70f9604b4097834f0ade34cc236907109f23d748b280e71a3918de23b848908f6393431b8e42a64f00cc97ec0e302a64bf231bcbf517ee12042438e410c6e391a154c01302da0aa499383388c6f46d431b8718a65713e42b7846ca64f04246d881071b1e4cac72491518b62392a154d1511c8a004c0158477268e391c24f8491092e39347218e41085204940d893271c92331c3d784d710860aa421f5347a2a2391400981071b1e476c0838d8f02ae4d1607e812f0f9a401c9935151802605b48a893391c8e39049a1c55f1c910b261a782c8a5174a2c0545331891e144c236401380264cfc723530b90a6019a8e0c495221b13a422250bda3821e4a164c6250c564cc2154c6030c0e08b46ff4013802639349858e4509120b246e580e30552390c24890bd1ace00d4088802d268a11b427c93471b1e043c0b58db106724d0c68e8043221a45929a3c0350222038c97e534581c6162c97e8d8ea687039c6e580e31ace00d408892fd1b1e043c0dc52fd808a0aee3d287e503c50aa685e80131c9a359c01a81112686391424d82a91b1e05ac19c80d123c61f8c9a242a9804a359c1648dcb2686391424d90bd01fa007c00d802b17ea2fdc9a380d101b64bf406a8085198e04b468e81770f9a38cc3e1812106220c6c6ff82bb04520aa496c9296a68f359c0098e4d08fe012485e803502224d1a9a1c0131c9a0b246e590bd1ace00d408880e323c61f8c1648dcb01c64d0a9a3c7930f9603f4096834f009204440098e4d08fe42f46b380350f4a1f1407e812106220e0c82d8e32a68b0b246e59343a17a078a164d0bd002639346b38111003e006c0ba91511c8a12249a18d8f008a4d1472182c925b6021466380d101d247d468e87b709fa02240605345a686363c02280131c9a4544722848902ea42f4088801f0036124496d8085198e034407491f51a3a1edc04492eb1c954d0e0ba801f00364d0c721849103e202129a1c10f1b62004c7268175217a359c01a8111003e006c0168f651c82125c96d8085198e034404591e30f5e02a49a0c4c7088942f66b3814f02a205740ad8d8f1c8e38cc85e9346a2a3126c9a150bd805a2fd45fb84972696481422485ad0e3e050c1cd42c9892e4d1a009cd67003e004c85e815902ba372c1648e46a17b004c8a893491bfe359c01a8111003e006c99f8e47093e0b246e590bd010a16b406880e701e615bc68e8e45203222f46c7810f0b1636c4721808f08f6443497351978fbe078a85ec01f0592372c24f811101fa00ac0b581771b1e38cc18d81210f821f143e587f70fe24d047219197217a0d3c12150bd81fa04843e087cb217a04c28cbce1920e2465a8edc5751c95004e6638d67002646de9998e46a2a301149a28d8e8027359c016849f1c92159472091b50892111430184c7093e4d246ff8d67022203f45fa8bf7269e363c0a8801302ea05dc6e58e3301b646da009cd6717ee2fd424f934f1b1e054426393491bfe009400f801b00560ce42d680d120e614f472280130e3204548ed8db11c66022c8a892d0802715bc6b38d8f02a201149a48035022200ac38685890e7a1d041a58e43048e392c82d847b20e213ec009534f82d64d36902934b8b1a16b2164c49f24750afe15f868505914d266b3802d23964d1e7b28e40a68b00ac0168049008e4d147218e190286124c31d8470a68b01240238e431a6638629a1c17501ee0ce29a0c0fd02564a04096856f069e3d5c83852fd869e04ac00f801b0056034497e8084a66b15bc2d652fd82ee090c83850bd8af6392a30cc51f08bd0d0639f86628223044471982611c9a09646ff82531c3209345fa8bf7217a04341a086ff0c3148ee0ba92daa17b00b40888e3304b237fc1308e4d239639046b38f658aca392230cc02b0486091418590bc8677185c3314111822209340168f65060a186419d8d6725fa0d2c8e5923aa5fb0cec6b386191eca0444126802d0e3e4cec91dce410ac64c54723433b8c323d941828111049a00ac5fa8bf7021a0cec97e87191c3218e41235177889639027b2c111072d34ce31d82468c330444126802b1c9a095499a4111804a007c00d802b005a2fd45fb86191bfe093c12d8e191c9a0db4088863b169241cc69991351eca05dc98041119c8618646ff824f1c320db412d8e4d06160d3c0888d8f00ca018412680fd004a007c00d802b005a2fd45fb8f6502ee127c99b856f20e604c438c87d1236a2134720842908be1894331913526013d9672386191bfe093c70c836d04b6393491d9177005a2fd45fb84990892184c7b2933fa666359a91dc6191bfe093c70c836d04b639340168bf517ee48ec38f833b1ace158c720933b8932112230cc02d0c320db43a08e1904aa393499b8e4726760cdc6b385632396390299dc24d005608b430b91779c82158c6b3816f26012d2624984708c332fdc5fa830b22ee2d2438c824d06523df4723802b049a08b430c8e412676158c6b3533b849a05bc1cf4b49869e04446c78061049a03f40158705021a15446b3812d0f9a1f0c9998e47267e4cec1148b4904594cfe0bb933d892e16b299dc31102414cce2b08e48a2ef4ccc8bb533782ee4aaa999cbf517ee0d046b3802d0652) (ReplayFast.packedGroup 6 0x42060fe90809edf12347b74f5b807e3d6a7bfc3f524823dfa459c5f511663e9a7fac3051fe93f867cd8fe1031e0f0a9a8c3890e95409e1f4902725ad4d3e1f0877f0ec9495e1f0876483cb079c0f28084a183197c86051398e3e089c45a925705120a140188305024a0d2a1eec3dd22714d36997863e8b7b17542de4fdf9fbe0eca9a5c73f0c8d3fa61388fe8a69309ac11453458b1a052a9a1c8c310360d6299fc3651ed54cce222863708914cb624380e50f254cae24d85aca64f42d4176531b8d621d9a779c3c91de50cee24c833aa607074485d52ff83a2425a97ec08300fa0abc8b4802701754af639e8644a43308a488f822aa3bb07d410a51db8c7611ba8c9c4992325473e30b822ca36f14ec2a091dd088946d635486e8a2a303ac85d510d8cfa1a3416047e78fe61f9a85ec04101e613a40428023088d18462738611089941c607680ca8c4303cc3104f4784e63d1a319c4c7265d1446319851108dd3ff6274932e9feb0c0c0184f65805e08aa77ec6c909661a9c34c4ef385e64b5c94383229c9b059c7fe4e478eba3fd2722c3cb2431390e18183051f51390685a84eb1c67064c0c78f949c3303ac4724dff8946136a4f7c5ff0bfa1c4c384859313cf123c23746f393de279c2e889f28de31edc3e580c1001604b233dc6f30de219ea6f6ca7113fa2a745628dcb87f644a20cac6ab032936c647787709b1f08741034d6781d2425a463c281118d34766a48efd09fa3bca5fbc6c50c7d2fd64718f908f9f120421484fb261d1ece97d84fb25fd04460b48367028d005628c8f43265e37b4366851c80271114997842f0a2d0016002808300fe00542b780130f9d005600a8e470027004c6c78107267d005600a81111c85188627480ba8223004c31e8d8e802b004c6c7800500fe020c0168bf517ee005423e847908fe391c7208e4d236a4d3200ac0131b1e041c6b380050f6638641338e3304c637fc18d8621021e36c40418111005a4b443e087c510921fc47258d1d08b600542148e45042d3476002807b004a13e42818d1d1b9603223d9c00500f600943d98d1d1b96031a722ce410c0611226e5c0131b1e072c0098d8f021e041c0de47b38f66140c7254cc781aa0aea3d9c0131b1e012431081071ace00d408887b3002a116c424879301aa03646e58e452666178472347b3809218840098d8f020e359c01a810f1b62001408887b308c2116c31584291c9a390413782751bfe38cc18d8cc70f4a1f149684cc78c42004c6c781071ace001403d811101fa009406c80d31c8a331c27480bb02420a448e747b38026363c0878db1011e012431081071ace00d40028083022203f4016884b10921e2c3c9842901b2034c7208e45221a331a310c0131b1e041c6b3810f1b62001403f807b01060094031805b02ba056c7238e3304ce188413a8e191c86393431585ad0ade050472580c71a3a023c28180c10f7e1182009c013000a020c2b7807f0f661f3e2d68e468f67476c009465989ae045e04486588027045c72381570026372c3d98d67021206c46d88e49198e022c8a887da8f67045c8db465981a602a208bc0131b9617840098dcb1c8a045c0ab93031c8d18de356861c822f045c6b38013268a372a154c4292645045e002807b022e0aa406f80d9198e4a5c68e42c989f64c8a154c117008a22f43e8803502220b243d28e41000a020c016848908f63934721846f0cb24cea08bc035008a0014088802d0f661fc408b82c90f4a39042448e4d04d209bc13a8e191bfe38cc0fa831b042e180c99d41178026372c06f8cc7265a13e407e812f0faa20b47258e49022b16c42ec4013808a04440168153002636c408b81150212359c01a82a91c8a038c31b90bc8f671f4445e42a9802636c40848d6702a603f494087cb0fbe3d947208005010600b422284e9198e036c0f1401382a603f494087d1109a0aa468e87b31c8a004c02f87cf09f2144c7258e4308b6003c8e28e488f9f001403d802501951ece07e80e326410b2601c84810f490aa606a801381fa4c82002c2a91b96004c0028e4702e21f3c1648d1d020e363c07e9335021b035499040058f9e0aa46e582c91a3a004c0838d8f021236c40028e4301aa054c07e802d03c64c843ef856f0f6e11b427c9164800b0aa46e582c91a3a03540028e450026041c6c78153008a044407e87b308fa1f443d292bd0066390466380f302191f3e1548dcb0592347406a80051c8a004c0838d8f02a6011408880fd091e126c24a8e431c8e39043d992bd0fa10b260028e45002603b40868e4100364d0c723401b803e006c0b8849b010904360028e45002612540918338800b0aa46e58013020e363c086810b022203f401680e30c6e4c9c66392fd0072390400280e70592391c8ed93208593007c00d81712635001697e800520e2393401680130216043431b82a91b96038c0838d8f02a604246d880fd005634749958e4325ce13f43dd88390f9e1174164812ca6574bf401c8e41005a123422292fd0072390424680fd0026041c6c782a91b9600b4085810d0c6e038c0a984c70fd24cac99053478922021297ec1110026041c6c782a91b9600b4085810d0c6e4bf2973c08f25cd41c601680130216043431b82a91b96038c0838d8f02a6011408880fd268e1e4c3e59071025e390c2b787b31c8e05c49555347805a)) (q (ReplayFast.packedGroup 6 0x203c54e8f8327262bda407c72922790c8e9bf83c5153a0bbc1f68729083e306441b420d879e0b8c1c583e507f637b454e88330e520bc44078811103a226c3a6874b06460d6c108820d206616842d288bd047222443e9455ba7561e143c1881914e21bf451983cf05c60e2c4fe81e90ab62fb471a83ed153a0c1c7c18af70b4238e42ef8e9897db1e0c3c289ad1352172c58081e9072e4dfc342868d051a2fb47b981da97db0e5c1a7929303d22fb46da81bb1b9a02ec29d86e91cca4c040718169258e36425f6c1e90b9a2b7c29d86e9260205dc2f4455b94e20e2c1fd8ded153a0e5c419882f0e520bc45f68bf11022226c3a683230ab6202a842c6490cae4d9a7c5caf71ed71cf481446fd8f061e1440c8a71071626b44d483d71f3e418c5808547275642d479391fb05de1c3418383e5153a1ca437e86d30dbe3dac3208b090bea4eca37ec78327563c9c85a8307081207a43c28a9d0e5220641cb83d7135a26a47cf8b010a8e418c538838b26c23edc1048adf0b9a375c37e841b1c751bf660a86fc9c3f1b0c810850105b537b61f283fb083e0e2454e4daf80fe01e41764819a10a0c0418887830f0a26b44d483a107a63e7c8318b01275642d489483c323f60f94342868d0d2e0a346d786df0dc64f0408d812500624efc1fd8ded1ed60e2440c84ed085a11043218b071612192c11c8e1e90331e0c3c2872903d21b8c36f86970d1a1a14519854715be173425386a11f1615b4438886b10e6206446c93c50e9a145c2d0846915ed4f1657691c703b204ac7bb86f906b53e2e21c843d1f162c1a9e1c0f101754f061a1834704d61c7c1154daf8f061e1418093ab216a28cc17183d3135a26a47cf8b01210a0c441d08ded071236ba9dfc7850f0627f29d5c7830f0a4eaa9dec1ab058d4ec62e68343068e082438f93b0a6cf1d2c3928b08a10b1e0c3c29085275644a2875c5a115ed42163c18785210a43ac1fd89fca26b1a8445750eb87a60c043c184092776062c0f483c30d0a1a341468ff1037a06fc09380bb073a14ec13a86e8a10b1e0c3c2908302f20f443548287135a26a43ae818f032e4d9c9b98b0106d22b7c25385cd0b7e21fc8118859210a2c1c87c8f71226a197c8714df19be615846f84e8d821e0442217c42f098935be75285610aca3a326b5cd6b0abe35ba738c0b9038539b61e890ea9cb739c4736855f1cb54eee03d807907394e161c49384a77317142e387170d2e0f0a9dbc38b14c94ed64fd823913954ece11c9342a7632c1c9d6c43d275a16fe2a385bea75f408c42c90848b7f129c2df53ada44a183a9d5c18b13f94e7e5838adf25aa4e7a9d4c68b09d9203e1c1919b101e107a9d3c8a1100a4d7a9d2c42f08954e8e138839ca743125c224539f887a173472c539d8f36236a9cdc43909d936be6d78e3b0b6238f29ccc1c301e241aa799c6ad0c363ccc30e5397885e11129cac409077d4e4e39385a10e99203e4078830a7233e842df4ea782d6052274cd37f03ba076c3468697051a04e431e85ad0a2e01f40654d9b9d4e366c2bd8e98a71f028404a84f29d4b3a946b885631d1d4e36026804b03bd46268c48748a7170fb44e5538989ae1eca9c3c7530a8e230a9c2c38b14754e0e9a981baa703062c9bf4f33843e3cca9bfc30707f60f12865d0410a92174c86588e6903f0d6416c8f79103d412636286e9209240a29bec6a926e243a614290e8a6f7030c28c5379820e05229bbc0b903d206fa9bac12b03b14dce354853b017222d4279821b1f354dc62a981910aab17142e38555098600c22a9c5530982170a9a8c72926a14dbe01f8075007a01cc1ce8342a2fb45f41a2536d8436081a9b5c73f028a11ac872859d22b615447d4536983c217a29b3c40908064d960c59083860242d27a6c53b017247c42779083116914f629e8f4ca6c704940de53618d520a1c160535f879e0b8c13d90649fb308e47ec88218c9620826f4c2870d5237a29aec49308d945862969160a6b715348735255860e0f0a8d0c6b524aa468416248d38eca1a0c4695359a4520a7a9abc18d0b91404e29f9012a42b0bcc1e69214a6ab1e3c3ee8180a69f0e1c394874aa64f0c1c99351238eba448a459c751116546de02091b68f67037c3d940ad849e02b2965c25525954bc60b792f0a21f1c8c88751d9891e47628cac161232941d63ae9074a0f3014483c4f7f8e5e3dfa813c3c9204d44e61ed91388edb0f2c3b6410d82060432990c1032641472604791c8a46b054c0f146778cee48d28f6c27523d9469e33691a6a68b1a949a750bd892a42f2726c04d1c994b460ad92d0a5cf036497342a181ba0a82975c0d925d54b8624292e0a26b17ec89a40ab81b202aa956c24f255949de3549276914b0e0445251b381a646ca85bc725216d1e9e2fb87a6885717dc2154fbf8d5a3efa986c16b26890cee137833aa3b7124c8ed51cf84de473a308c49d0c2147ce24e91f28a23124c28851df87be477a8e9c26f23a54bd613692f4a5db0594986505b84ea416a958c49925d934ce1348d32a2d7093c8b551ef8cfe4ac246ac16f23dd1aee35d88d4a4631a8c918515b8e7e456a8b4c26b22d118be395862e917b054445e48bb8e5622ea8e3c0eb238d08160218204a4cb1234932535381ce4a5a78ac3ff1e29490624b9278a1f31c7c87c50d3891a434a286c48f0a19) (q (ReplayFast.packedGroup 6 0x132e1068783279e0fa456f836914661a8413f83cb023e20ec3aa883d1602201458388a10c921b7432b8b090bea1af47298803115e392414f84cb1cc9394e41393d89c931a84401922d115d300e20f939d210922864d689a927c1201656f86a10c0610f460186490dba487c3048e571cb2228426b88049807180c4d689a91d1e2c243258e531cba101c9d292d526ad20f61068783279e2b7c1b48a330d4209fc1e5811f10761d542e684a71c92300c4fe81e9107a2c1c351871f26da39cc36e865716121af439288af11ae379e86a85e8907b2b7c2e68603087a4e7c72c93a50896113482e93d51cd50da61ed87830d52047c56f883b05fe26b44d4820d279e1d541408369107a1b7c3718f71160e4f5c2f9843d0d3a2c047478b090d7a192c3048ec91d824efc44b483d87b62b7c4d689a91c9202d42e68b0716024dc421e802f22ed0da61068783279e0a041f483db023e2b7c41d89ad13521d541b486d30dbe1b8c7b88b07087a1a743d4883d16023e2c30490231bce235c37b8f2b0e922bdc2cf854d030a4dc42e185e90436069c71a4de78c12225c7a28de71e56482c57b4f8b935a26a47c54de78be61d5446b88d1119e408c4118609076a1d140bc880b030a151457b483d87021a7421e82ff0a8e173441e83a50b7e4ec443e811b10de15b241ec5cd0a8e10f42f98755247a1d1c3a2856710e620f23d4cadf0d3a10f44d689a90f522c046f388d7204618247c5c64b16123a3e39f8c069bcf26b44d49393216e2bdc5848741180f40a412093708f532b7c34e843d0be617342538c0716121af485b889b0f51301e39f90290c7e09049978ed3267e3a3a1b4c20d0f064f3c1f486a9023e2b7c41d82ff135a02d458383690832379a1b4c6a905fe26b405a83db27a22b7c583843d0d5226b44d485cd273e39446028e3b180e39641b483910726487c1949013221a1ba241dc783041a4f3c54e8e4514660f9c17a872907121d54201828110762c049be86df1ee22c1c2f98fd916123e2c2a293dc9f171ca44059343119e08cc9c98f8a9077269c4d585470b9a129c728883b0dbe3dc4583411f8f0a047a81fc18d0b89047e3c1811f1de70b8c51942d19612446c468411f8f061aa48a98adf135a26a410693cf05a23acc1e4838b05c20fa496b8ef305ce0b9441388251e8a047c811886f1022226c417903f272610841048af727ce2c1c842861f0c3a10e438293eb1602170c2a9868b27c94fae2a385cd0ace27f49f4c59f11814f9e4d389ab087a1a7430486510575454e3c1820d279e0b448a98eb2a7cb1aa48da853f26e2111410e861ea2a7454c54e42d18f0a0b429f1c54d0e314f8638f86a327bf187410f9370a7bb2bdc0c2818d13f94f4e0f485e8a29b17348a642d18f0626b416882ff05c20b8c51986a907b602d49e993d727a14f6e304889720463d149ecc8d707623cac0bc818515ed4f5e56f8b07087a173475c89fd274a112c96a844d20ba3b149eac8c121d54f4e3c182e105a20bfc4d682e314661aa405a8b07041a4f3c20d8de79bce4f469be8b00a417482c0c24de795be1a7421e85cd1bce48f430483a5112e21e42df40b587b61c7c87c8f71044e103485392c109320afc05a8f5ca47b129c2e6854705021d542f9843d0d3a182444b889f101622c443987250e4e1b0c2b389fd16122bdc576859f2479379e56f86491ee22c1c21e864b16121b1439f91b50c7e17949978de69d671e1453842d18f0a08343c1840305c24f3c3aa8adf153a0fa41c4872905ea0a041718a3307b64df458085cd05a23aca9bec3db135a26a49be42d185c628cc54e85470b9a129c74383b905a2440458382751ee14f3e3c28ac4a79b05140ed53cb861600c29e4c73f0c891d3e2af874ea78f0f2481f53c5889213ba9b6c27f078e192430e820906620a7471d88010ffe1d1c4378f451cd64db42f186fb1b9a104c1d653c1a3d610e48c453bf899222c29d9c6b123bd4eb621c811b0ad9462630e83490c92046c8c44f2b8e4e3caa9d5c0e3258d4db630d8e73087248aa8c4d1890ad54d9e0c69252900b201414f4fdf9fbe16fa980c7311189465696b85f50e4a48dc412515387160f2474c83e70842107c070872905e64b5c7798825023e204440e889b03c640fc1ad93510e9a454c3f2513d8c7a1462896c23307020de288dc5f50e4a4e1a41dc729071217cc34e843d1186202c9a1883b1062234442a82350d8610943a6919509b50b462f9869d26860b4441d4e39860638e22b4c5a10ad13f5608481289d4b19d41da4e998e520f24179838b0eaa20cc4189237104619d47ea4e7b892e11122dfc5cd0b7d35be1ed86b5017222d495281bf0382089c10d85e5024a437c27784b51f3601bc2244d6b9ade35ac7524e39850a4db271ac6830d2e0b1a6f6c03f00760afa6dac1a30212070a5f8c0b70166031a436d1eb10da18725f6c7272235224629c844890db126422248378a5a206625984f28dfb27542adc3cb1369103638f912c8773106c2068de0864717349d6420d8f0a1e0c40c8a710dfa28cc1e782e3071626b44d493ab0ab61b6436f8daf1f964efc0f4820d0b96418c580854706460a2c9a483b907da2a741838f8315ee1c9c2d0874d11ae2344401886d26be2c1c30f861d08721bfc2b58379023609940dd80f105d90ee61c5841f1cf6306441983b91136) (ReplayFast.packedGroup 6 0x12cc278539d892a1132402c0ff02a22012813c2e3204d4e3e9c79126a737062c4d9538f919e4876394921ca7071d5417a87292306449a9bec2ff024e0e4c1a34dff892e11320cfc19f1bfd4db64388566a6af010401f862290db17ec436533f87fa447a999c1e1037121b672383010a9e448c4368193043e41ca980c3fd1fc5449e3949126a003151c80052e582f2494a945c53b21e915a62a2856897db15145f6523d896e13ca304c7490abe1822916c1430aa204626b7c0b923e235ba915cfaf087a48aa910c233205144de2fa9136a43f16847958eb30acd40163a09004a417089c8f593ad081946561fd81e903164f32881c3ed22054156384830707f64dfc0ce905503323e528c4c74120e945de0c58408a2a73dc436f80b4a10b1694842511f831644a2860c6a3223d42ce210841f01c2097c15d50858b4e0aea82ec1bf2023150405d500989e6224644884f49fdf1a3c38c45cb87f6172a7ecc1dd03b63dcc9c14fb587b64dda7c5c6cd0c7d3cce1ed90a68df319d437c83ac9e3b1e1c3d54e3b88a238ea77bc607087d3bce24482ba9ca7394c0544ee7860242ca764c7050b913b0621e8dfe9d67192421c861a9d331224292478981b214943c488609d1f1b0c4574e73809e01443234e6b8d2e0b0a3f3c7e7042d399e2d387da9ccb05e49e64e6187124e4a72ec3d71b21395e0b8847488a311447284e53a0121492724c3d71f3d387e0fe82449bcf065c929461f8d5e187a6d9c597046604ac1ae4d93832e06126c8c1972771228680881e29077022c06d928a906b104420e8de0902b0bf43f54805a2b204b2400c035007215b23d4c865108610fa3c8c5dd111221823a7d2650a2d1bde2fa93008da71fec3c846b782f2083625e85c6823f21cc40a40058f0a1e0c10693cf000a3acc1b48783000a3acc08f820d279e14ec353880105c21ba477980b921be47c427782c3096a472a228c4131b9904de1f48281076103ee38f90c0800b228441d811f0f061a9c29d820d279e20145198e45153a0bfc07d84b726b613b42798af7087202dc2a287270b42114432480050da63fc4176826504d604dc58392650c96190c5844451a6b62bdc2d087270a8a12dc27980a509da10e47228a9d05fe0a041f487550d6e394c1c088030e9e0a6c5838209026f1c7c8c4400595ee1a9c4d689a90dd21b143648b091e8600145768b0708b2192c73040fb8f06228410693cf023e0fa414088051466391454e82ff10761a9c29d8755160203ec36986df026e11440bc89fd03d21bdc401874f160e1c7c30e8209053602943d4474fa04617cc3a78df509424e6a37bc82711ae0eb437b8de6905f167c2f446b785020fa420f88331062226c4118fee88a3391454e828107d2131c1d889fd104e20947a288031ef2226c4178f2b083e2bdc1c08741028a0df411982d905ae199436191b3053d04de2a38a331c8a2a7417f828107d21a9c29d845102f227f40f4813707021d1c3a288350d6d300e39f9048906b1c7c9e0822505da02dc3d4c1bf067a06ea35bcb070c961ea458441379466107c41a88331006226c09b93930e3e2bdc30e8145044a458c0ec44518a8e391454e82ff05020fa44d689a90762209c4128f45100621bc417841f08460e043a3874503c227f409b871f2782186c104821f08720a6c2b580a5023613cc0dd81871f3504de583869f0c960a7c58480a50e7e18fc93284ee81f72c047228a9d05021a9c29d8755026e03ec4fe81e908a239946e680e3258e36440a28139255617a2228c9fd02fa05ec3248e45153a0fa429d85b10b6a1adc1c6838f08a23cac57b81451b9e399c9d58d9288a3192414083e90d4e269c4d5875511ae234446d8f791152208c3cd83ad08461be437b82f90e9e2c1c32b8b090d7a18b48b380d503c61f7c3f1878708a21e8a3a7d0230d3e37d47bb84391f8e2bb235bc649083e300c41a8833160e408c44d874f1be903ee32482ff05020fa44d689a90762209c4128f451ef2226c4178f2b083e108c57b838103c21d0435b81450bd20df42d585a9046609a416b8085017a02dc07d46b78e82101c6d98f5f271e050c0d141378d4e26b44d486e90d161adc36286c923ce13b45848aed014a17d42568005160e1a7c9ac4005816602dc17f871f218211049998f33043e08940928005067209140d78331026e0df43858118900b14ec4d689a907b62012450c11f0f0622847794df58d3e1822450c2e10a7620f61ed80b923e23ed241dc11f0f0614ec4d689a9041a4f3c1e383c907963acc5198805817247c46b79373030e27f2400c3c905e60e2c3aa86c5232a2c223d4c73f205208fc12082ed01d6077497281d88db348848a6411f8f0a047a1b4c38b204d047e3c1820d279e0da4759838b023e409a265c3c907160f9c74c841e86d31e0c56f836914661a8410693cf04fe0f2c08f883b135a26a41f484cb0db21b4c36f86e30f522c044008b070e3e4f7a400c6df15be10f47c593da8f5336bc1f48adf14661a8413f83cb0eaa151c2e689fd0f522c1c38f861d0c3608241128439053a0bb4400807d10de438c2b393eb21d51ea60f48adf0b9a1a844d3843d0f520e341c788050c123b9c7818df5112e4cbc0718879100e3bdc70f8f1c900b10f42f984a70b9a151c35089ad1352192c3a38b090ace1cfc31f88710bd23ddc23a936b15d9))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec41688359000a48bc40f83b515dd20c61ac800505a21b1c4188a050eee1c2c7d883a1069e40fc2004a0587960f241688359000a48bc40f838914ca289c57785450b424e0c2f98c2d19162bec99b8f709063151c1688359000a3ec464a83a1069e07a4200481f85a2199e3bf86a50ebe1bfc88b44cb81fe455a168c4cb05a20d6400283b48997132c16883f906b22c02265c2d106b200141da84cb05c60b441fc8359000a0e241a78c1889970b441fc8359000a3914265866685a30d641f383890e520bd41e383c90796281453889a9135a28cc35482d116024dc44188e3921d22bb411982e105021b0c40f42d187ce0e241ac872905ea1d542a382d1160e17cc9c393432706234411985a126a242dc57b86491ed62c22168cf710c92195c1689350940b001450243b587ce1ca417a83b5104643b4885854328c132561f382f50bd6167c893938311a219d464a8c9b104650a21dac389076930663338a2906220e5c1f08e84940b0f1c1e483cb0eca1d8c359871d14110fe61ac80050a8e0f9c1c4872905ea0fe2418c4bd06b200141f3838905ea3cc410685c302f2150c3858f8115ee4e4c2d088d12706208c752466794520f7453343f9a1da0ed641888d10842449c0f0947086b71cf4a2f43598e520fe4474881d07ea0bd4394838906b208cc4738823206e0ed41ad889b28c64f7c9a88649032a199c37f871d1406192c8148a048ccf0d6ca3186a50ecd0d7e352835e8c1f0f2419043b586b61acca31835f8f0a1d921adc8e7104623a444d82f528260d6c60c8389206e4e4c474889b11ce1ca4512938726a217cc324945286b7504c17a872907ea23a440e835f11ce208c44d88eb204615bc1c4903706b63064188938726a2449c33a86670bee17e432485a7076a05f40bd812f0f9a1e2c01c860f122d30661fa82f50e520e24a0988e70ed20e841a78397270e100c60c541391d2226ca3d94131cc22bbaa09d47b11d2226ca31876907420d3c1c4840328fe07a4a09547fa72627b2a3dc8e7104623a444d881d07ea1ca417a947f071240dc1ac8a2704664f7c9a88a650c923dc457d90b728f551fe0c28179118d51f6364851aa8f73dac57f51358d7e44d29d6c6c527594496364912486bf011c022835ea8f317cc34e9474a8ef1a2c27a54758eaa1b0414088aea8e71c743b154718b3e17aaa37c4a71e414f7644d93dca8db07bc25e86c90a663cc428b84750bcd51ae2d693a98d4e14ec24f849727524922852d0a50ee54f86a2d85d527c112fe8c693c3097e1472a34c5330bd90f7635983dca8cf113c45d54658d4a1e14823460f806e24e43078f711325518e1e3872905ea4692a30c1790b89517e235859ca8bb1564756545b8d7e17543b950958b8a171c3829094a8b31afc2eb8772a8af51440bb85eaa8ab1a0c34586e6a8a73dc457954518bd64cac2f642b185460ac434c46438d8a190aa27c65b0e7a1b14233863ea89b14ec2f6544b9ee60762463c6c1118d076e0c3814103b5512605984b909e5510e3568f9b288600c22c0c44f0b01511e39e8596a88b05940a55413831a504aa21c44109d9510614382eca86750cc3af543f8d8a1cf432b863e9133208444c90aaa87b1d741e187151df950de00f9436a8771aa437354198d8a5062a1cc12900fe08b22bec6c50af950de0358128a86b09c47ae443788d210da1fcc3f927d550ce38285c2a4ef09b48869276a86308e4412881d06b150be0c6820ca85b05a40a554198d465062a15c281282d50a62d883b4a84f0c3c1df542587b2364289ac4a32269508e1348248a84340d48324f8b8e7e3e2a90fc545243d507e9438326a83b1b1439f857c9d6716842a2886f11363acc2b5541b85e61c8c8d2c3f70d820a048d24eb39d663caa7a2cf45112d506632b86e6a82f1b0c25188b09d1f12b47474f7b9ef623a2a0ac6a30c35504e0df820d26a6077291cc8e31e8a48e2317c64b0c5d435e8a090d72485502e35c8630a1b30fdc9f5457d8e4e16842a28877113615f486c8f2aa797065c85a430986124f2a9d2c18d03094b569d292d50b913c8ea058f9d031a3c8aa08c0d503c5503e324852320913c8e3458f22a81b45d42ec540b88024f42a04c6a50efe1d7aa03c38b0e464f929ffc6a127fd50163bf90c68df3208c37c8398a22b09ec1719114a8071a5c2e45401807e00f41a553ff8d7e128c8d453fd9e8a48529bcc16526f14fee1ad812b0b2d4336235873d0d9a43329fcc3f127d54fde852876ea7eb1b047cc534d8d8a4d329f9c73d22453e667cc88a2a4171abc90550cf8ba6433a9a6c657269a186a9f8c2fb05f21e1c3f58212a2ef45dc85a53ef832e4e529f6c5d520414f3e2a383890e461d449c3934311a208cc9e79350a76315149d853d587b23eb2959d2b3119d4ec69ea90ed8eaa208c9d845bb8ba643b42dd53eb8d823e229f3c73f20514f961e788dca7c31e5480a53df87d61c8c3a8838b05e60f248d3923727bb20944749238a2373e9c88d88e6a34f19d48d34dcb8316372a9edd35303b14f6613282eca7af02dc27953d591a24e4a9e8c7390ef14f3e3249028a79b226c79553c187b21d9278bc1971e2d4efe39d83ff0ef14ee605b82eca757151439393aaa7631be446153ad8cae1ba29d5c89b10ee1684906d20d27254d563538836a41b0e04906857e895712ac9aa539f8a5e) (ReplayFast.packedGroup 6 0x4fee39182770e0a1bfc32587490b3e165a9d8c3eb0edd22ae1f788aaa75b0fac0ff53ab8d823e4a90fc4b30d9214ec353921ea6e70d6c23590e522b6050c7d443f98ada0fe42b341ff8ee21dbc33881fe833f10f40cf533f85023a3a98fc53b0be149163c18fbaa43f145c93284eca41b198c376518b817214ec9bb91f1030e4dca2b6c547087a17342b651598e0a1bfc2ce512981fe05448ac50db8baa3eca36cc43d0db244ba86bc705207d42a638290d6a14b1b349225099a1060a1c0c793729ff711a42ce4fb585c22022560c769000a2b02776c7070e0a0f4c0cb940307852b0e05c86b522152b0637f8fba932f1bfc43b889b2419265607480c693271afc2ea876a8f0339b40e990828c8b12b43c042778e3e1c7413b8b07000a27dc99f8abd277e44a213bc71f0e3a26644ca87070dfe1c8c56090990c8a4fe457488e9113609dc1fd83d303160f0c8fd8a95051a0e2489393930b3e3d0457942778e3a1c7c3b48ac121321c8c9fc88e71f4223a444d88eb11523de43228ae90d8207a45618afb07ca26644ca87050dfe2af420182811dda19244c98adb0b9a129c2df90cb02f22bcc0a288c1228216ac2d4859d03b2167c581844f017a462c3a692f522ce3f5c042838104660b84515822104ed264e29690db017a4162322c71d0e3e42645618afb0baa1c8c56083e50d7e429456d8547095a516c4738fa10b8205e47da8a2b11de1e6c474889b11d6217c7bc8993132e1c1c7fd80bf0c8a0b8c3cb83fb152a0e248938235210a1092322c71d0e3e1da456090990e0e0f9435f8ac315f6175425685470e46429456d945b11d63de442f88e71f4217040bc8ffb017e3ed451588ef0f3623a444d8993132e1bfc55e8403050214ec77690a9059e191412a850509120f2c20f838f1fed42a616c879721513bb638f871d0e0a1d24795859f1dd91916119844f0c9218ac3228b029ff714242918ffaa2530b4454a4ffba1b62af41e98ffaa1b70a048b38fd721530b8441e8a2aa1331c7c38e89f69ff742d41e18a2b04f23f5a776c8c115e52b0e38f871d0e0a2b0a5fad46d28d12b06360871d0e3e1c8c38286ff15822bcc2d08bf5221e1dac54a93ab11d12fd62e98afb158740fc4fb4ac18e3a1c7c5618abd05a22b0454a4ac3a252062c4fb4ac18e3a1c7c391870507d63e24474889b15820e043a6859f118227da560c71d0e3e1c1c7c189f6956b2fd44674ab18ed20012556cab7157a40045524aa39146489489749d38d56274a53ac517148b1244238495f8d523fea4aec53b09dd236624e931e91a30e2c3a546ab8d562a8c46893671569234686d8ab115821aac55185a10e4e07a49d98a451e3e0e2c46788e311a242a455648d19f22174400294571d611e0635f90ca8d57436c5588545158225744af85a111b229d455a85cd0ace10e421e8abb0d561c6c84c921f11a23e8445190150ba62ab456187811dd929d65608785222e2b0246cd0db15621c9c560886b11c6236455a91572759236643988d910d621e486d8ab10b42173445190150ba62ab45618f15224e29d29d6d3f915854e3e39693f8a5471e1486350dba1b62b0291bc78523371a943af50db8f0a436c8cd881f15861c8c9d281e9156a17547cc944d1545487617888c2a337466c55650a98f0a42a28cdc1e90a6617b43c28ac0a2ef1d34881c8cf11c64fe286dc6c1103e2b0a848c2651ff3080c1214eed9f021c2c38686ff1f621d6432f86570d4617ec3648533208e3fe407588e51dda188c0098f4321213fe628c851d09762d22776c6a3208e14cc32f86610bf603ac0eb81d51dda458c04281710546087408c91249f0f093c7fc4f2781b60aea724d0b70c96436a616c4151d1520ce353853b0dd1206e168881b106630b41ec8a4898633ebc21e86d8985b20cc40d834f072e0b44724864905e20f1c1c4872907b20f8450c8f272336203440b88db224e00146188c2d28ba202a793c20904223e1c55f4e49878e0e24168935111b61e6c1ec83e122062862419c00510360f1c1a7839705a22b1453883d7106628ca1fcc59f0ac60fe2419c2f107121ca46188c2d246e20cc881481ba2ee00141a7839707120b443948c311d0a30b495182f1079e2b144d489ad14660a1c7248b010a8e4e1c407938f243a206c43e859f0b42203457b8f2715be22d475682090ac20c92793c5bf02f242d4793870d0e2e0f949fd52a394e245de0028f178d4a1d92465cf17119545168bb91449f7b05e4773452f8a5e1b247de50158a92174480a5017a02e4a8a752c6a71d494e7e81f8b00a7071e14373527785d249da77bc4851ded499e2999266a6af1a8c9d653438e5a516297ac72b28154b36353939ea0ab1a4482a513f8d3e44fa8abc78122ad281610092f491970f640cb83c30e0e28144655257806e4b32917c6490c9618fc58450398d3e44fc1089038a0971a9c373489993ba27dc44c89fa85eb0bd4a18904aa2af455c3af94330dfe41f28abc67d0d061ddc38585c2a22f063484a46b38d66495a885c53b09e613bc8f384b526764922874c53b1b5e1bb2752c53b0dd5391629d944d0bce07bca354c9b83d2513264ac3df28e5322e437889b243d30663559356833f128c0cf4a058d061d9a418c08f0fb5207e3c1922e87f3136c29185ee87cf054426543b5831a0762168c83107f20bd4394838907ce)) (q (ReplayFast.packedGroup 6 0x2a2a21dc72327f223a444d88eb10be3de438e837f04ee0fc436089451292068426381370dfe1894362876b0cd21d243a686490ca2194c1c79141205220cc31f8a8704660b84227883686ff068409b837f087619a62cf853b27a510ee37f82770cd20fac89d88e90e46226c360886f11d63de418887490e9a19243288653071e48841f588cd1012010c17384171e7e4694082808f0df60be421d8035007215aa21dc7a50f3e1f1421d878a86ff0dfc33483eb227623a444d886f11d63de409b872304ee1c7418887070e0a1bfc4ce899b0ee62bd40a293e90e921d34328865307020e3c360837d050208cc16c82df05ce105c3d287931e7e46943e28105011e1bec17c8787087710ec090856a8ee71c741bf899b133a19a41f5913b11d2226c43b88eb1ef21c8c3a882770be61c1c37f85451e564e4c5f688c51fca1944329838102560bec360837d025a0a0411987d105b20b9c3d2437f8cd20fac89d88e9113623ac45481a1026e1c8c13b87070dfe192c1bf862f216e1d2411983810b3e1fd2334c1370e4609dc38e8705110e19a44e9864b1fa623a444d87491e561dca443c1371b96221a40ac7070e0a2052443c723026e0fc489d88e9113623ac42f8f790342131c13b871d0e0a1bfc4b289610d821b142be8ab327d21d243a686490ca2194c1c78641106618fc8a0823305c2113c557883785b20b7433c80bf1fee14123fac37d039a14ec2f44797955e0d64543476b953215f454545b990f216e234dc71f243d19963ca8992867f414c85541a1867e04dc13b871d0e0a1bfc332869b0342468c3fa876b1b9629fa3b5c7230d821dac47590230be63ebc85586490f2d1fd60d090831b9628323cbc7510f2e09ec119913520522baa34dc33f0e4609dc38e869b14fe2a4445190cf1f3221f454586b90d7e226c54c90a9150d1a6e3348665867e04dc13b871f0e3a1c14332869b14ee2a9455b8aad219e1dce2cf88c115651a6e332833f026e1c8c13b871d0e0a1bfc1f5876f11d2226c41b87730d362b743258f2b0e924fa4568469b8e3a1bfc13b866507d61c8c19f88370ee60a0456b876f11d215f45688137028a1b04391876f11d2226c475885f1ef21d4413b85f30e3a1c1437f90a922b22304566844f0b3e3a3c25685050e921a6ca0747738e461dbc475902311d242ac3b9857d0fe920de53f93f7152120567c1838127d21d323fac76f11d6408c7d793f70c922bbc8a0947909462b9a3b9cadd27ee2bfa335d47511d519a66e581368ccb435c09b433f867e1c8c13b871d0e0a1bfc1f78389221e44ec2cf85a111d2207444d9351216e192430493f715ba156456846098e0a1bfc57f855915dd0cfe1ac834f0e4609dc38e87050dfe0cfc552900d0712443c89d869d087a39242cf85a111d2461c4e98ab3103a19242accdb320510cfe09b872304ee1c7c383870503421b041f7877311d2226c1c493510b924b5434b83c3066a0cfc74886071c110bf64549023104242ac53f41fb8d3e3dda09bc71d026e301c9d588e71f42228c81089e5106e277209bc723281635bc38e8705114e04dc0fcc5cd13e104de6b78705114e1c744f8831104ee04dc4cb834f11d223ac81188a911ce3e840fd8d6f11361c8c38e86ff03f21a7c304864905fa12842568559159a2b74854857d15a11566353853b27ae156217ec2770d3e151c1e987230be61c1c2e08179077e0f9479041f98a8e0c4413b8137132e0d3c47488eb204622a44738fa103f635bc1e98f790e461c7438386ff03f2192417e86650b8205e484183bf1dce287451783e504f21a1429d86c1209119961e982770e3a1c1c25084ad0cca20dc7a68a208ccb25cc4b88acd143a1b243548e408ab30f4c81182770e3a20dc4bb8aea85fb1c7438386ff0cd61a6c33286690b8205e484183bf143a28bc1f2853b209107e647385f3270e151c7d088e9113623ac81187490e9618242af86690c1a170412c81f90426041440a41fb91361c8c3a885f30c9618bc85587490c1215642af86690d3e231430681fb22d61fac3fa82fd110e04142e085ce932f04dc38e89d517e217344cb4bf18e3a27746038d6f0a8e1c8c38e883713ca12b487a48378a761a9c38f883709663f1c5f8926528f943d63b4899311ce3e842e08179225535be09b871d13a9301e09b871d13aa265e38e8eed13e111a6234851686ff3f4c1bf88e892ef1bfc3628f4d0d4e14ec81493d90dd1229e0cb94031dcd04de1ac871d13961da41d0840712ee04dc38e89fb06ff226c45382770e0e1bfc317912d216d04de391871d07d61b043b988e710460dfc4bb82770e3e265c09b866b0d3a1a7c1d8817913ba26d429d8d6f158504de382871d04ee1c8c1bf83eb0ee6239c4118fa111d617cc4f6813728ea05e42508c070b9227c2603c8a3095a277489089e492ef0fac474913a907b12f4933455b894251e21bfc71d0ab61da41d083eb06fe101c76d437f87d644ec47590230d520f1c1ac83a10ed209dc38f871d0dfe25dc29d80b9158643d4a24883d080e47c48f384ef058e35bc17486df0872499410481a30c7e18341bf864b153125de1f5913b11d6408c1ac82770e3a1c1437f89dd0b9a42ac7d7943113e2192445c8976932f16842a2899692ef2b9c5438aeb12f225dc603543191d650a62519478a827238ca05c6c10ed5160e2d1845d0b05) (ReplayFast.packedGroup 6 0xdee37d85c0826f2b0409b433f892611ba0fdc5f303f507ae3aa942a826f04dc38e81eb13f909de25b84ec83d704dc38e8705273e119c38e8137153a07ac13b87050a8e0cfc56f837b0b9a423c9f48af688cf0b440f5813704ee1c7c38e846711ae236c81188a90f363ebc56f8ac5135a26a4002882107da0e2458486c524923a9432e82e1083e0f1c35390992772442a233c1eb26a10dee0f58277026e1c7438285a10a8a423c2e6939e83ef1c9c86441ed958a0b4454e41eb8dfe1c7413b81370c92192c58490290d8a1c1400281f70ab21b9437686830a0e1474576855b03d62bdc2e8837a83d71bfc38e8277026e192c58484a90d8a0014324924915be1c142f990290d3a07dc2ac8a3309ba1bb428386e50d06147457684a304ca10f44d489ad08ce16048318b010a8e27f40f5808503da17bc7bb859f26d9160609b871d04ee192c58486c50c9200140fb86e50d063ee22adc6ff0e3a09dc09b864b161212a4362871f24ca00143249249210e2b7a283c0eb27b107de13b81370e3a14ec56f869d0a662bb4291871f0dfe12a493285f30e0a07dc26e8ec110aa141c13d94168a0f10f463644dd8b9a0dee580903f13f907de09b871d04ee14ec56f853315da128c21e869d0a461bfc324864b161240a436289a9135a28cc35486e705c2099480981f709ba02941ed81ef024e070a0fbc14f0e3a04dc36184a30dfe09dc324864b161240a411984a9089e269c4d586530ca20c44383885710aa224c403885d225e141c05f87a113fa1fcc10981f303ee090c16c813907260f941bd45598d52001437244a98c962c24362922e894b071c6b3433f826e001464d4137826e1c7419f84a51dda2752252c33f026e1c8c13b871d0e0a0fac25289e50d7e3e2487388eb28522772252c705117204da19fd0d7026d0cd619f8fa685ef113c32588ba826f04dc25485d30baa129417b82770e3a2794480890513da0cd44fd864b07e21c8c38286ff0ab112a617b871d13e1129617b871d13e20bdc09b871f0e3a1c1437f85d50ba6272c4f289ed214a487c44c43358e0a14cc9b942fd956e0d6454842f785ee04dc39182770e3e1c7425285d305fa3f9c19a8af50d720fdc7c488eb204642ac90f8ad0866b04dc2e986c10e460fdc7c488eb1ef20fdc140871d06b22a2c36086cd130209dc299833520b214742ad8ad0866b1b3438386ff017a030c16f823320524d2c32e8f55072604e41be42fd826e12942ea82f704ee1c7438282fd27d205148ac844f066a160457586c1026e175438e83eb0a8e1c8c13b86ff1f1223ac47490231ef221bc44d874d0e9219242548acd0b9a48aa2c0c7230cd10cd638f84a505fa05148ac844f0e0a4fa417b82770e3a0d6c90f87230be61b0419a8add27f21a74253866a866b192c86142fd826e12942ea871d05ee0d6454382fd0d3629fa17ec1370baa1c74543854704ee173417e83351531129638e84a515ae0bdc1f5872304ee1bfc36093f911d623a47bc889b0b02192432584a915fd160638e82f706b22a4439187050e923cac9f48aee89531b14814883304663ed2252c2f707d61c744c4898b0e4609dc2f983110dfe1a7436093f911d623a447390231ef251d444d8faf225e42ac25184a5095219243298aff15ce40a4854823315de20242a2939305c6105c9f890ec866b09dc32587050dfe42ac84788970b3e2254a33859285fb1c148a092430c92167c84742f78d56160409b85d30baa151c36087230ea209dc2f9871f0e3a1c1437f93f907e223ac47488ef1ef222a440e889b118a1e6c17e838926a2449c41082f70c921944329859f0b4e0cd42cb897f13062bd4814823306ba04bc3e887a505ce109406a82dc866b04ac1ae823320522bac3c085f3243e28bc56e869f28dd0bf639193f911d2226c47582770e3e1c743048335150e42a454c921f05f918266e58a8a8b0304dc39182770e3a1bfc9fc88e910ee226c304856f0b42151479593931fce449c324864b07021b245488aff07f6497431f812b0b01182639193f911d2226c40e88eb11521c741f88aef0c120cd4548460984ee1c741c49351224e2084324859f0c111aae09b87230e3a1aac55b93f907e217542e988e9155e2acc44d876b102a29da355c769080604dc391871d12c62adc4b393f90baa174c4748aaf156614cc44d814526d64fec355476b8d821c8c13b8f8911d623a4454889b104242a435546698c96431445d4559a2e23e9c22788e90b26226c86a437f8d92145a19ac3fb102906860d085df0bc237e20d0cf070bc637ba09bc1a1098e04dc391875104ee1c7c38e87050dfe0dfc1a7835907de0e24887913b0b3e16942d385a111d623a4873889b216e4d44329855913a62bd457f899d133614ec2a385930b2e499409d83351d463a2474881d7039a157c97493e10a4d0cd638290e70e3a2bfc13b85f30e3e1c0c38086ff066a0ca49d19361145e487c34f827b1d1e2baa2acc37f07de44ec474889b26a2192440e910f0b3e0e2439187050dfe156413b837f07de44ec474889b26a2194c32488ef0f36207438281a1221e439c2d085a70b4a1c8c1c485f30e3a1bfc4bf898315de1b148148833279e08cc17082f706ba109446f928101aa426a21dc1e903b90dfe1bf872304ee1c7438286ff27f20fc4474889b08762a6432591710e923cac227859f0b26))) (q (q (ReplayFast.packedGroup 6 0xb1e038871f12460b1c19b83111e7217f456283e917860cec1984bc3869e2d9c62e8367100a2e12198c71f0c0217ec038892307220b1c11583310cfe1a441628393135a3e4c19b86df093e2da2163c0710e3e248c1c88f390d1e17ec33f85fd058e2f0c8bf8c8d0cc62ab424c84f114662b1456f83cb164230e42698c40991b2cc45e88c4d053228ca5e1c0711e722f0c00285fd0e0632348f68c9e991b17ec2fe849725e6327a5e1cbc31913359c93c4bc3800a2da2163c71f12461a4433f83db058d2da66468b68924701c479c86910cfe49bc944929112460b1c16182711f9645fc0bb8b671912158c724492387c62f0a38fc0711e721c7c03e86910bf619fc2fe929325e62cc464e892305d643fa491c69112463b9a64ec07b0bf61804148822b17a20a641e98c4c8e3f01c479c871f05223fc417186870bf619fc2fe8c0b04ea198c24e8c51800a1baa38fcc5107ae1c7a628c7150d220f0c33f8923254a26b471949239246247c7194b8d97162e3420e8b8680e332740388005181d1c7e48f9055136d141e38986910e2a19fc30085ff058606dc05881af22dd01c664e8f3900e2141c5dc86df1775141e628841918561b7c617407180e20f5c038871f13523822038cf070e3e4ad438487150e0601c41f18669069206b409281b70146141c778837880e340ac783871f256a3ce434885fb0bfa0f4c038937f1bf20bb48b1807d01e2028c08386631b5937e61398f731b5b49d44e34071a56a1c2438a83b71c660de403893d8993b17f43008c9d24d636b2628cc4d0dbe31425e1c5fb14662f0c5384dad993a3c1c07a871f256a3ce438486870d1e1a4438a867f06f207346d68df9080e0bb49528e409c1b28cc1e58ac49bf33c1c0e680f503524c9c2034dad8d221c5403a8273080e38cc1e18ee7036649d45384c9d8e121a1c34787130e2a19fc6d686eb1c1a37e41be81cd0bc2411c2e189ef193936b633f871f0d223b1416087090d0e1a3c38a8f970bca3a441bc837d039a3bb43b9807b1f6a36b419f851d21763e0a7dac1cd0d221c54923810f1f070f0c2034eed8bca1a3c33f807d092612646d684ed248e4de4012810f01760702748ce911f2d091613482449d8b001438f92b50e121a1c38a867f0dd61b9c24e8e0d1bf20df40e687730bc2411c0da81b300ea093474489ef067e3b12706c7090e2a0de46fcc6870bf619fc2fe86eb0dce1274134866297872b147768bc28e3f3ce438f929f24f63ed238fc03f256a1c24343868f0e2a17ec33f86010e3e3c1c135822b11020de47c181451c191c7e38a87031f9e0d1c79c86910bf619fc3008fd71bf21c7a7ebcc2b1816105c6264fcf9e7217ec3008d7907b61c7c7dad27317723e5e343867f0dce17943744f938bf6180401f826b1fe608aa7c3c5fd0bfe162c2384f838bfa18049358f07256a1c2438a85fb0e064a7c6bc9169068e041c9bc92ed102a028a7bbc29105d93d362fe860124d5382695a87090e2a0ba415988811c120de279fc49524f13cf671983c29e7317ec2fe8b070c962c22783c5fd0c0249ac8d54ef183ae101a5cfd283173d382638486910e2a19fc1618ef105d20df42038e09027e075c0514ef18d2219fc16182e911012f0e1e68bc29ddb2c1c1088a329d8b1bcc9048b6518522f3c6048be7165e056c18d80dd24ad3a2630085ff1d113b0633f87030ebd3ae633f8703036a1d9a75bcbd3185e0c6c5b44c9d8de63272748c26911010cfe2fe85ff067d3a260c88fce9c9349e46344e0d9c82101a704c7090e2a17f4300824506f220542034df9858a06c46d9d2bb17522e9420b8ba29b5b1c2438985e30b2535e62fd8601055a35be135822a9acf1a3c2fd867f0bfe1254645c4f3089531b65d68b251726036c0ac9016980f043c95b4bf198362fe420e8baa95d71b34235934a95830c6418d8e0c955b12743b94a878d0a1a34373499d851a06749bf499781ea3fc24c9c49b1fd925de7e98f9725e90c261848f3892d31bfc38288ba925301ac03785ad12ce0144026859f12a2254c49489590a9a3ee42ce86830dfe1e143af495180a2012c827492992ee207c4b486bf132617544748f99113625443a693b3071624a24c5cd470a063bc24c4c649282926067838efb09fa35424bbc7230e4a25a436589d292e31c9479e49018d7e3e4a365c6cb0e6e39ca46fc06b00de16b22aac4910936145a0cdc5530336155246dc03f260d235e248897b0b1600b423648cd84f63f5a460c72f07de40ca45dc04d00a21672453d09f018122660cb820c912b12bc2e048938ae215dc6d6488789ae14048d948838836105475a485d86a608ea41bc107223120ae02893469043074c962479d9d7235ec2b18ec48ce30fac90a42dda5ae1e749af42d785ba19c416b481586f2074c1be4807891e11c23fac75b1fde1722399c24126950bd639982f48f03151c46247738bfa17ec33146478f3223b44418fdb275910ce323864108664d721cdc27507351dae09b90810486099c1a2471f84de08aa38ed38711cd1bd609b834b068e09b488045bd895a16f235dc09500611aae3ad93e28d3709fc1e583ac8cd71bec37a83f710563e8a334c137007e00f41a4465183163b9a304c6a3191502d635780b48b030b444e5455b9af2159475b455995160b4455944dd83ea46f48b544a9808e3e1a233c64b0d75) (ReplayFast.packedGroup 6 0x19fc30085ff0e0631b459282c5178e0d245ed8c3923de0a6448489070322319427a8a010b9a27fa162cc57175a31b4159811b0d2217ec33f8601182e36b411781a9058936b6159871502361c0c1a38bdb98ae2f6a636cc57034e2eb262bc2b3183a2da620e8b68960b098412e8b04856731ac15985df186b318c2b08c64981702240534bdb83522eb25b4cbfb0dc631aa582cbfb0dc231a2159c11b0e261c5430085ff1bf22f741598bfb17b62eb420a8c57059e2cfc0258c0b16d200ec073809300622c140634b6998162f6c6fc8bdd05662fec12880471b5a00d45928b6918d9302e1598bfb1bf22f7401a8047186a1fb4760825117b62eb40ac8c611b5a105462b82cf167e1e8c43281d520fe42b25edcc650ac2302a5b4c5fb0c020a4414a919d178d0ace61a87ed1bf22f74760900717b62cfc1598b2501122da45d680a70522248c7198bc696d32f6c59f82b3164a022461a87ed1bf22f7476080471b5a401c01a815916d22f1c12782ba856709c40788eed05660bb2776c6010bf645a45e38df917ba30d43f687c318720c7495682911dda02545c98101024205644cb8bac9ddb1a3c33f84ed27852dce0808b7297b730d43f68df917ba3b043e1804b1dda2f1c5ed8bad02b23bc401d80931f2a03f45ec8c391e7b0c740904bd98d1e19fc1598bd89de337e45ee8c350fda3b047768bdb175a401c5928ef1052244cc79cc2c718c93bc60758ff09ddb012c1388c35200e17ec300803f24de08ac8b4831105222c948e892a102a22e4c6038b7897b730d43f68df917ba2f1c5ed8b251c6738cc61c8299255938ce5928c350fda37e45ee8ec1200e06a45c98c65058e4c925edc1b517b638cc61c4ec198c217ec30080e501b2037c0718bfb167e2c945d681b522d22f6c61c8bc71c670a449564df984ce22026d6c4771bf130d63e68c351c6636b261acc3516f21f3445e8e9118cd37e62fd85fd1de130d66fc8c3517f537e67768c571bf2034406e80e101ae2c945d68b3f012607340634df997ba09447768c571bf22f7402380350bf617f479c879f08ee3b0279cc69102b205745d68c63039a4b142008ee7072d3bc69798be89ddb05a46fc8bdd059a4e8c5fd4c3598d609c40b48df917ba011c01a86df186a31a41ca931504aa318c0ae879f1dda1b8c6304eed8e2a17ec300870301c6037c5d68b2522d23d426fccdf906ce315c38486870efa0fc40384ec581c6078a760cc2b25e631a26fcc34f0f9a37e2748c56f0bfa17fc2ba857b18c6291462f4e3386d60d3c6fcd29d16f1317602382550f3d30d661586df18d130ae23b8df908fe306e7c38c5e982f1c543818d79068e4a7a5fccbf918d21d1c605cc630bc631aa5fcc6df18d52fc65d68bef8bca31aa5edc68f0cfe2f66276918c96e705640904b6992460a440534b39811217f42ff92eb262e318427c850313ce317a051c0fd172604040818b5b16f200f402680a2941f0a648b549a583123e524a6c67f0e061d9a452c0d501c22ce21dbd2b9114a305a0cccb73020e2d52038c07107da0eda038c071129a253c1db83e50d221c5453c83c5033227321eacb57083a2d521dbc071076e2a741ea90f3076e01c450789a50c9217f454d85fb152e1c949098b68934b01c41db867f0e061d9c54e43d580e217f41db8a9b0bf62a5c3258071076e17ec54b8c5d153a43cc50789a507aa2f441088b6987be28f21ead0f30bf6180411783d5080526965b48c2b00e20edc4a787150e0631344d2841718160d125eac5fd0c0209941234b3d807a18042ff809b021200c2582c1d7023129be2fe860104d2091a4d2c9a521e629bc4a08a09079632345244a6f879e0f2448f8c8d143126964d48a710792323456249a396e22e143158b7a876f01c42fe860104960edc2018bdb04723a444d18c3507963b124d1c5fd0c0201c412583b708062f6c11c8b6918360e0c53783df16110ede3488715167a0edc1e18d79134608e42fe85fb160a1c5434883c316d20f4c85a8a6f14620e0c1088bbe93471c5434883b7078617f4300807104962da45ea838307b20f4c53843b78bfa1804038824b16d2268c5ea8bdb08120edc0e48bd908322e824d1c0710bfa269411c89a31c652cf65b480710bfa3b044d2823913462fbc0cc840917e22fe492882cf16792fbe2fe823900e22da43488715078a10247768bef070619445374eed8bfa08e41718ec5946243cc5844ec18bfa1804038824b16d20e245ea4c0b9246302a748c23913a539267248c6e9c8339045d74b6996d201c48f492789c9332043158be09c832e843158bb89c13131c2254df9890a122c6314dad8bfa18049304c9d98be181c5e44c51964a2cac2b18b0e96d3001464e8c5100e21a1c33f86e7274605bc5b44c9d98a201c4343867f02ee36b40bb86870cfe32726d6d3a30dcd32769d185df0dd126964a7823913492e7e64f8c6b0c0e2f4a0cecb9f177106660cc819d1f29323634887151e7931462fe807104ea17ec83d8662981f44fc7a2921480e301c43c28c0e9787127c5e14c0f9d8201c2556c6870cfe1b9c3758c0f04ea2ab25e1c2730ee5248e2fd86011add1c7e1c59026858f2c9426b8c6080e300140388f39193d01c616380710bf617f430082752512198c556849f0e3e45a436f87150e063d442f8471f84ea2ab4343867f18a10cc607882b31fe1)) (q (ReplayFast.packedGroup 6 0x146e28d8c7281474da40514881849a22045de486181c62d02387c6870d1e145c9a9422f97fe107461040a3801221840519279045e06c46b3422f80821a1c34785fb24f2499424a8d670e1e145c8d740a390c208bc0518009168a22cc59a85e30ac22d0a459cf3f15c921860048f3f248217a2117c0a3045e2eea3a7c2751eb91c3e30085ff0096024c01887130e2a072c0e38118845f002438786870d1e17ec3a7822e8e1f3cfc004444b83d227a2117cb4703d246bc64440a3801217f411784f91ede49e424a80a287eb0fd4038422f801217ec117844b24ca2eba225c0091e7e112a35dc1871349112e00485fb0bfe4cec35d870f18ee218422584c7034e2e5424487888d7717ec9328c6e845f002411786bb1e7e22cc572c1b110c122ce79f8b5f248222cc63d494d839a0442459c56118f91ee62d8857b0fb51aee79f8bb0845f1aec5da86bb045e002228dcc850aee2e02117c68f089e1a1c05e85230a36218434787150bf618043818eb9036a06c46238b630896437c8cf85fb0c0208bc4a68bcc8d77113c291847b00121ee435d8861034e06c45a688b324f1253618e8a5c9167125c2b08b9890c31a3c2fd867f0bfe322a35dcb870d76036458a808909ae394a35dc68f0d0e02f4291851b0cfe1c0c0d7876712f21aec0c389e4889717ec2ff844a8f7317ec2ff8e0908f6036429288610f6e4b9a387c5fb24c913566478c730af62e02264c3f700e1028e0518c7f09fa31d21d3d26d074e15c42ba8b7a874f31c42bd8b7e858f059c98e42b3809a043c35d41918bca325a051c5010a0631ba004c00916b6028c5c98191034a2eb20c8cc6701462e4c1638b3f00122d6c06a81ad035630e4592819101122ce48dc80a681470acc3878c65129a0b1c59f8c670b62028c389868f02f21724047800916b61a1c33f85fd18c213b428e92eb0a0247243dc89e3158e2b9435c87d903ba06dc26a84c903060f9461c83a71165028e6328b25058e05e40518b3f011e319c2d88b39167b49340c04b0589fa46ca163cc67160a318416380e317b50b1e1638b791d22012c0048b5b167a2e4c9908bdb929a2eb2163cb0518c2012c0048b5b0566319401e81071f2a319c0438093164a0b1c06f80a90f6a21a497d8c5f178f12447c34b0585661c3e2ef8c6a856700245ad803d0c0217fc4a68bad0e1e06dc61c82b316f22c1407080d517f62cfc02580930062106409181251f963072159c00916b61c3c01e804d020e3e540498b3f129a2eb406a8bdb1726318c0b081e30fbe1edc8b284f9178e319c4f7850305651c3e5e3800916b625345ed81bf175a2c9406d8b0516f23dcc1998c1d18c61c3c2f54b0597b62e4c5e3894d175a318c582932097b7318c4a68bad02c200245ad82c5035a06ac59f8c39164a03540c8808925192f1e4a685e896d307e44ee494d98ca00245ad868f0cfe06c40d981e909ea25345f782c713b92c162b78577056529be06d932092471c24389804d00a21662484c06d00de1dca403c04b22391f060838f948e1f1d1c36e8c68858b012c59e42b398be08b62fe85ff100d06461488299052e2f1c4918bfa801300241598c1d0236097412c8bfb182e2f1a004c19118c20acc60e815b00122de407f82c5164a1c3c09087c5045a1fc40728ec117f62f747838bd48e1f0acc60e85fb0c020c4418d8319178e30e415c822e858b00245bc80ff032231841598c1d02b6046c343867f01be08b4090831106362f1c60b927b0dd108b607f804518c20acc60e815b006a17f42ff87c10f8a1f2c3d2847717d211ec62f84710ade04c41a7835314de2f72004c19118c20acc60e815b006a0134116870f0f8a24240048b3f00861e7c80382c5178e0c6c9688121172603f458286bb8c0217fc01d86ba858b06446308909006a08b41598c1d02b6002459f80430f3e401c38787c5009a18042ff803f058a0c4409080fd020200c45c98095160b2c9479c8116858b0acc08d8c1717f617ec1a682cf17b900260c88c6112121c3c3e2822d009a0acc60e815b006a17ec3008b0517f600245e3803f180e2e4c080812106220c641a6927b045e30e45ee8c6905220ae462e8b25200e0b12004c70f0f8a2c145fd819118c22424116804d056630740ad803506364b440908b9300120044603879f00761fb4592829504252c161598c1d0236305c5e392d1172607448a8490981a2036406f80e3167e2c945d6809323f91c3e0c88c610fe21c3c0728ec117f63d345ee470f8322318411682b3183a056c01a87a5008e2f74387808311011c3e01a819118c208b41598c1d02b61e940248c5f1f0e30d2116c477090e11ec60d8c6283230acc08d87150e0606441a48c1717f6307420e8bf083230acc60e819116d22eb20c8c2b3183a2fe44848bc703222e4c08082b3183a056c11681210f8a1ec45fd870f164a0a54162470f97f60acc60e81b50e1d24260c88b9302020acc60e815b045a04843e287b1023617ec3008c17045e2fec14882c5164a0ae4387c41718710b1604580dd014d08b60c88b9305663074582815b023600d438487130e2a1c3c2fd85fd0c0217fc381831b06322f1c61c803f182e08b493d9057045e0d3415c8bfb010631a41488bdd164a037402392a10f5e1e8c8f18c2b18be4a1483b41918566307462b8bad03220c640d48c3883230acc08d868f0e2a) (q (ReplayFast.packedGroup 6 0x14c06e80090146017c0cc83a3027e157c5c043a3801217f460086e11e9a0e9c6428be309b22b3a0ccc00908721a3c33f84f4827f037400d80090bf617f409f8ba3175e1b847a685771c822b3c21e8af0827f00242f2855f192d017e02980df0036002421c868f0cfe017a051c05301be006c00484390d1e19fc116805f89e22ec45be8c7b18fe07a4051405380362c540298b2700be2ca406c8b0d03d204fa02fc5e100bd04fe0298b2700362c5409f85e3166504fe00484390d1e19fc26584f1165e2c4438487131656165c051c575001217ec4f5843d13b1017e93f822c80a72c440298b2f0af62c3c07f80090852006c58a8439042613ec59485e118a1014e588813f001210a458880531652036458682c51626040c59784fb0425014e00d8b1500122cb42f0855f1655006e02f800901b603540cc801b25362c343708f4d16622c642658b27085218ac0298b1101462c4c08183a308be147c94043a389962c9c09fc57b165d028e00484cb164e10a41628b0f165e15ec049c6191179014e06d801b03324a6c3708b3101aa2c347a68b1909962c9c31580930096301c0294093801217ec2fe803f01462642029c01b01b6066406a8b0d1e9a2c6494d86e11662132c593862b0096002438487130d221c542fd85fd1626014c01e816501262c841e189d307462c8c0eb92ed0b26264c13589f50147181c58b40938036036c0cc80d5161a3d3458c929b0dc22cc42658b270c5600242fd85fd1af22c5c303809303ae27d2049c7090d0e1a4438a85fd16460f144e9877d0991014e06d801b1626066406a8b0d1e9a2c6494d86e11662132c593862b0096034400487090d0e1a4438a85fb0bfa4ccc6bc8b170c0e014c4c889a31f2a2c8c1e289d313ea04fc3be83f51525014e00d80db033203545868f4d16322c5c0fa800925361b845988b0f0202132c593862b0852014c02f8039010e005c3c788530fba4b8422f81810ba22cba00dc19901c603440048439003621845ec804b01263d346208be1077a1fd405189a30e1d1fd630085fb22d22f2c00484390d1e19fc9348b5f255a0a4427680ba8147038c00d8199001218042fd91691796028c3038c8110c2012c01d80931f2a034438987150dbe0462387c40f18b11b7e139803b0e121c4c2fe85ff0e1e2d247aa81710b2d0ef6071801b001218040cc85fb22d22f2c0518607190221847a68be1009600ec0498f9501fa10e45ec805b01a21c2434887150fd61fc43e283bd16fa47dc425834f18b21b7c96f80cb1f020f0c20143bd988200ec45240a381c618040cc85fb22d2006c5e588611e9a2f84025803b01263e5407e800908722f64620805b0d221c540518c59077a1fd43f587f10f8a212c5be88a58f823cf45af484b80b60d5c8fb47f583ea017406885fb0e064b0c10a8291079a02ec98d8abc81470664051827101c618042fd916900362f2c4308f4d17c207d4025803b01263e5407e805b00ba034438987151346458c96f870f16fa04641488f5d042a31fc24887eb18f61f2c3f9c575025d028e00d80e303322184004843917b2028a00dc0d5003606643718b4689ab07d402e87fb0fe608ec1c392c28427016c02f82128037006c265c5130fa5006e0cc801b035e002402592690e260acc01d80931f2a03f47a686e10c0217ec8b4805b0e1217f42ce87f5099613544258b4b16ca2d445a98b5d0c0e18ac2bd8af089ab13545c0484b8aca0022265cb8517a232645b38c4d18ee15ec18e84ca8feb0664025803b01263e540c38fd08037024c068801b01951f4e2fe85ff13cd006e0cc86e100361b8c64f401b8332024c00d851301a21f4c7a687090d0e1a4438a85fd17122dac5ca89a30c561df41e28b910992274a3e9c601033217ec8b486e10126012c01d8f9501fa006c27c85130fa61c5438187090e261fd47a680d1114a212c4d1c1d7018d229600485fb0bfa2dbc4d18607251e2be2425c19909f2144c38a87030e121c4c3fa86870d221df41e2807110961b8c63c484b809600ec0498f9501fa06647a686010bf645a4029884b0dc62faa425c009085217f431592e113a6212c45283f71789229600480390bf617f40fa86070f1605f457c47d38e2a1c0c38487130fea06647a68053001200e434885fb0bfa2f9c5e78b9d170631d464c81f50852181c31592e113ea2be442581d70f160f140be8aba80370664049804b00763e543898715025604640db86010bf645a407e8ae51e9a016c02f80d10012032c27c851300362f9c5ef84290af6084e452812e80371c4c38a812b023203f40cc805b01a2084c940812d074e0d4c00d8271185215ec60f42138332017c02e87d30f9a1f443f987d9109a2d045a18c75179230f42d881f503060f2c1e4821296870024214845b25c215ec3708c98968300245ce931117292cfe214845a95cb034406584d58256016c02f800909f2144c26a8c73025e10a4452c7d1109a116a0ccc0e1180a03844528ae501c62ffc0cc804b0076024c7ca80fd00b600242b28b5524d22e2c59f84f90a2630245fe85b10af650340974b3f95ca229406892968333012c01d80931f2a0664004856518092ce623d87a4964b11fc3d240a3984210646204009801249040514b1b84ea3f123e0c04d0f81028e0048f3f01452b9607080db16352696024804717bd22ce012813f018d) (ReplayFast.packedGroup 6 0xec89c4b2b80763fd2593c03b1fd12c8e01d8f9e964300ec7a34b19807649c258bc03b241d2c5601d8f40962700ec8914b11807645ca587c03b20e52c3601d9074960700ec8354af18076400a45bc03b116d2b9601d8fa8957700ec7cd4a9380763d624fac03b1ea900c601d8030810b00ec04249eb99ba0a5470849e980761c44187830d050e44924d4c5f32439268e01d849b1fb926460aa812c8447020c27492e304461132425c04910951e063a98780801b095c006496381b648d2254c0370951256e3a9933e88671a2c219466b8d8219aa26ec24f09b91b6634e8c3087e71a7436c42f587e60bd2191c69d0645255609b8f52920f0544483489588f22cfa2a5c54b112910de2a7843686170c2c9164947826e4df24a0c13721f924ee09b8e46926b04dc9084345826e0d121a5c13706950d1e09b83468e4304dc39041c7838e4942495c13723a51c0638087030e0a1bfc978460b826e182a493c6a7221524963519152923f1d4c74748358d464d32228c83508a1246629f91b6922b10b48ec49118f06326a485c03b093e09cc801490781fe0482479c4312675236644888a58c7641e2448c137259d212e0718b38902b054407f857b08b64a52404cddf08263a122ccc6ff0e0a16623e3c16102be1d323decda509fa369a3b3c051009637bc68684fd1bd51d8629690930a324aa48f3470f914648947d74349826e0d22355c65d2089196e01d88d8854315ec990400d852a0a84006821488b71ef442680c1001e116a30ac7190652474c30a92f30d8a1cca307c171267913d62eb89e889e30a6405644cf81b64c92266c48109123b7a264c2d3059e389a1e6cd1f1a320b3469843a3879a09fc1d190390822303a25cc4b91bc610446ed44b9883a30b21fac1d31d190ef609b830506950de60e2925086d3055c09741999a1637141678dc880ef00ec29e90de80eb49ac1be40418076013480e403f805212e44489448807b196c372403b808204dc01e803f207606642648199007626a4039c73b248901060208199127501060cc803b135201d4039839f07161e0c40f803d1aea010474a807300ee16b42b18ea885870bcc96b92870c1d0a7e7278ccb0532380a0ccc03b000a1acc815807500e632541cf8199053e24d4488838b05c638fa14fc29f192a00ec3338940853f1acc815829f0d6600ec333891e853f00fc821413f85e6469201dc2c305c60da439193f911de1e6c01d893b027e0f1c35588dd077a251a01dc369033200ec1bc893480771c8c9fc88e911360da4161829120560b8c039807500760f1c1e5813f124e0e7c14f84f127aa23ca14fc03f0e1e37f4303874a80770fc4161872327f223ac2f9869f1e421a9413d82e311de1e6c4018369052240ac01e803b08460a7c0f081c3094200ec02084f507ea133c266876687eb0f7c495437987be04fa1b4d40705871b04161884b0d4a04fc1b483791bda4a941708279050e0fd449388a50e46192432583f107164fe44e988eb11d23de444d82d904663dac9c9895486f30b0c425813f0d4a1f1c483872320560e2c9fc88e9113642dc3a589150c921b149c14369858604fc1b493df120d0da6161884b0f0a0b0c6f682e107ee1b04425813f06d21c8c9fc88eb1ef220241198359124a01cc01d8fcb07421a943b4803d0ec21bfc383837d06f2101c40a81cd03710da61708368909724646f686a905c24a9409f828712760da44b142c39096246435483c7007600fc391890b12c60a1c1e882c312760fc49fc82e107163faa485c723078e469417983db1275212e1f0884a914b249c430c7230716440c3a5484b87e20f7c48383c70e464fe44738823117e0f6448548078e461d323fac239118119a617886688f8f24640cc89108efb3fac3b84767808239621dec38107791c3e01d803f0082381466682951c6d1b7e022909c8d570fbc1c4841e8d231a8c31146698be6231214bc2971c0118662698116827f04fc9b745c99b7e0c746e944f187120e2c49244cb871635aa264c94705a2258a1fac95b0332258a1dec2ff0cd10e9e237859c874744fc1e69420845b1d0409b82ff0d55067621e8f2883331c6c60c413f826e0bfca0040a38f8e4b4202fc69d2445014e00d800900a6017c5b681b1170215945a5405f80a6006c068800908721a3c2fd867f0c021c0c02f81b1036e2ed43b380a322d204fc5d884ed01b2134459b8adb0dbe067209fc01b00a6017c0d880a303562e1c5da813f166e023c0cc801b00b608b42b791c5176d0666029805f0362006c5da81ab170e028c09f8b37011e016c5d787b9176d04fe30085fb22d2002421c81b10dc206740db867f0e061d9c2fe8f4d0996390458140a380a6017c00d81b1176a00245d180e51762157c5d985df1775017e029801b0012017c0d380a3169d017e02f801b169e0024051c5651769017e38987150232017c0298eb9014603642f0813e8147028c59a8009014615945a2405f8012017c5b08565190904fe389868f0b92002421c867f09da31f40f48b6880bf002402f855f16c5028e01d86010bfe201a02fc5630011014e02980dd01a6037c00d800908721a3c33f85fd00be04fc05185e1045a2db45d18baf176a2edc3708f4d0af6136472084f5159d028e06f801b014504fe05187090e26178459b84cb0b39028e5d885e31905017e38487130b2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c83e498b955e0f2452e498193d6262c4c04623843a188a5c8c0d901ca34823bdc0dd01be39a23bcc7790ef61c348a14abb89f62aea5bdcb7b172130e60ac815f1ae930d624d84ee865f0cbc13791d498632cac1a54c2d81aa036c6564c2b9ba2343c1678dc6985330a473c4b7b81c22dea614ce1d0c56398a610c67d28ed30761298e22975b10647564b85970a2eb2607ce751ad2159472f435786ae2012264cfc303010f3626483cd181e394260dc6970a2d025604a80ba87cf15ec1f34c198cfe1a3c2764c0f85aa386a604cb2b068d2f760839444825b078c3f087c30fbe1f2c07f812d120e15941c28bdc96ff01145bf4c07892e4e5a600c08300fe16b25ffc16b16f12ff671d8451082a3a1a15ac0df1e310a9615a82a4978b09cc4cd44c989920f325ccc2a7056e1a6219ccb991789068e248847280330ce400c81a297f71a0c73545c98b9235646ad83171ab92fe602480470086345a5bfc04916fd2f165e28d5502aa356a5f8cae50a2d2f9e28c849117cd2fbe2d8838b13852f9e36784718a3a146425d8470899b038c0f187e30fca1e8c42584cc97c3140c74b4b9982b22e625efc19300612f76749825b1c092f6e3f6821697b3013c1328084979b2f346c5831d1b2d17262e48319063637025e8cbd11ae6096c6b04bd184b209846b24bcd86320c6c6c64bc981124baa5cac0e317292f160ad815902a236224cdc04b13352ef600c80ba973b037c5ce4bb399d203646534bad9ba2393c20c8e3e973b034c67e4b91972234240698cba9733057c0a98d5681cf012c0738084972b03546a34b9384d609c41a44621892a18825c8c0db01aa328a5c5c1ef03e202125c4ce3f1ba2104c72a462181e618825c3c6810d2613ca5c2c2e120de106c20b8dda970713a4958448d80a212340424b7f808634025bdc0d701ba3282098c0ff0261188600c8620964b01245924b79821e052a5b7c6a71f8d0dd61ba930c96d737646e784171bb92d9e09b832f0e312d8615793c296bb38841288e3e96b70d9ca164b5582d620aa5a0c30716812056281881496a711ec27d881495d7140c5754b5196a22d4c67d84d119c52d4e26984d71dd12d467718cf109b23c124f5c9810a0213ec69f429f853e33044f54b4b8a9242bc80a4b1782e603dc32d49938096264a575c0d310292aee23d930e945b098401a815b23c5281630b8a0511e61c6231ac0ed009605dc32d42b183fa18d402784990c2e3d6c1588abb25ed28ae07184d712c61f7c3f087cb200e470c9404a1581fe4a02505c5ab1641280e9029246936708448329035225d26862e988a2933703ac0424535809e09a404245319e7616fa14bc5350a620212149ccdb052e0a4c14c8cc8852f0a5c65f489da2622274794498f8c0e24da4c3c4a728f124de49b8a15273624dc50a8a2b07b21e143b14937930e28b451593df126d234639188d0930f2ac44c38a15131e0b44505498f8e763eea4c3c31f136525b614083f7076116e62dc886a926f065450149138f0a492a1d1c2f307450e1e1c387290e990c96408832491e310f4846912e8ec71d8c3b2870722a9232e1378275069121d632b941490af0fac7c48f2d229d205e1428d8e902700cc06e87a490030bfc1a247f3806a056407087928eaf040c3f9474584d60d1238dd05925524d52306c11b07020d1a131c2631c3d153e2a78b168b271d5c36286a50d3114860938348812f025c05d440d847e19749f340b1851202c41adc18920bd09068a08aeb04d20904235873f0d9a39cc5a5859306b6050c0b58ae5132614821e8c3d121060a1c180840d0d5e089c9de44df8c723d3a1efc0b91c6a437a1cace171c2618ac6fd432784da0e5218fc3fd1f61047e4cd811f126e065635291de823f06544d088f1023e261c4cd88cb27be274a0cac31f126e0e2c0ca431f933604dca0441959336047c4c38327032a263c47888cb13a600dc01c803505e60f2418f881320463ca49a28912864f23c408f89871336232c4e98037007200d41e383df07c224dc48982f3064e26841c5831f1026408c7949405131d0c9e1798037006a507c338411f933600dc08f85cd12da4ecc49b838b064e0f6416189d2864f266c08f85cd12da1e147c7411f8e3624dc08f898f0be6137c4e982f30ea600dc01c80350a8e2004438886b10ea408c40588170c1a1d14192411f9336137c4e9871b126e0bcc01b8035032a0f1c2a38801023e0c9a38dc99b07be1c6c0ca898e8e37266c9d9896d006600dc1f944df9336137c8f0899b09be0a1c1ec8033007200d449b871b12da02e47df8cb319c24b248d0471b9336137c2a3880110ea205c4358879050e0f6401b80350b7e05e41e182ef07160c9226fc99b07b200cc01c891310ae24dc2a3880110e2408c42c8f29131e1c6c98d896d094e1a8426f48579226266c9d9896d0d42266c0198039276625b425384df10ae21bc2a388008d774ab418e87f10f8a241a01dc03b0d751f0601d87c0932700ec4c94b4f80763232283c03b0a0d2d3601d8e8883cb00ec0f2482b807620aa184c03b0611066e01d819a969700ec9b94b498076462a465c03b11952d1e01d9124968b00eca214b4380764fca5a0c03b231121b601d886c8b9700ec2e54b3f80764e6229ec03b0a792ce601d9370966f00ec8094b3580763932599c03b1fc12cc601d8e42965f) (ReplayFast.packedGroup 6 0x3f9c038401b801210e460c8b81045e0b1433f86870d1e1c4c2e186e9174617b43c1851700362fa44f780390e122eac4328843007616ac2d4859d1f2622043d1815f16d205149d18bbf1a6a307a01dc0710bf6180419f83d51af24a648b48b4f076e06fc01d840687ab01c434787130b86002421c85fb07aa31d464e8ae115a90f5600484290f523bdc5e784fb0c9637ba19fc0090aca1a3c38985c31fce2d92162c68f0d0e145c00484391832320463b8c9909a213ec566422f9702002421c8c1913de00e4343868f0e2617ec33f85fd1786127c375897d0f064bcc3b98071049a09a42e1822f17622edc5d0848109a22eac023886510721e8c5ba8bc70a2e2ebc21484fb0592174c563422f93de17f42fd8bc3093e1dcc134826f049a4bcc4be8b81001210e460c80390bfe08bc5228bc7067e15bc5ba8b7109f2318c6d98507231a2ca42b283d5058a2e349908c7116f908be4f7849f0ee609a4126807f0bfa17ec5e192f317022694637871312fa002438485ad0b3a36cc2b283d5036e1f045948087045e002401c852b10ca218c3d1900702be4ca458e4b8193de17f42ff8bb518fa006c5cf8be509222f1c2378b8109f2054c0f180090902006c3f2884f0a512f966478c93001231f4343867f18e610a427d86e91bde18ac7a68be4973f17ec2fe8bc3093e3014979841d184927be2f58783173e17a429989ef0d1e1c4c2e180710012157c7f38c86975713442954b9f8bd61e0c038868f0e2617a429985c3191e27bc7f34b57801200e45dd8c9f17d62e7c00d8b57090a1fb462e4ba981f2126c5934ba5803637f2205c1b10ac62d8a1dbc3b717562e942058ba898df002423c848118dd25d62eb85d312e92d5e0ac815f16ad2e8e7a689a492fb006c5d880e5174525ae00485fb12d610f44be4e09866650da702c1d911ed38068c791909bfb002401c82ba9bf309bc1a24b71808e01145b84d77855e48fa5bacb75174a05545b64b7582a6057c5ba4b5d9aee2d724dcc38b071226e2394c7290e4627326f7c47b08ba37b686e85289bd73b243af435986b22b7a1bec74106f9378e391916d0e991ea624087a90a55377612a8b2495371ca454d42db8d820b6a6ebcc791caa387416a8d209ba71a148184c1d84c23072122c63b04891396272842e931f00d40198cae85273b347078ebb0526263a54dc72515350af615582bd0d31373e0188b0f1ff52c462ca80511621165e37f87050b2d16262c48ee09a57096412d8d2a9b9b05149ed4dc18d7e17546e04d8f9b1e4fb26e4c38b0e462ff26e3c72307160bcc1f5923923c936b678d8dac9b8b0fc46d68f1b27d516e62dc85689b831c8c7cc4b6b8a922daa6dfc3f127d63dd48124a3787160e2451b4bf1852e2fc26d8c3ed0d7a445214ec2e304f60a726d6c3f11f91365e2e087951f65363e3cc88ed91da2402541c2d11505361e7888d870aca3baa644c5f51911067e2f9819e9b1b0a0490d43af85fe0d221bdc64706f60eba6c5c45903ed1d563aa82f31e5d25b69668f4309750fde1fb896c9af70e0c9f24c839d8e36842ba8ece96d712b443d48bf87ee320c45f43af87d60ebc3b8480990123ad25b0cb6116d525b69f58f2d12d91a4e341868b0dc9147634486930a392d865b08e83083a392a6bbc25304ba38726b9cc2d01a6343a6b8c2a505d9103e136822887730ee4728840f1b9935ae330865f0109359e24a90e29acb12549cb4d638116023c6564d618d061a2c3744d5d893214d26acc2ff068d2d8620d84191c79220e342868d0dd1172618885c916c20abc01393488f3b220c727840f1ca9156e2ad879c8c471abc311455b8ab6157c2b08d769aaf3c2c6d585771df11bbe2a484ad0ddd35561fb8fa29a6f04dc90b4d3588523bda68fc0f30129346610c834495330b4454c4d1784ce3fe21accaa506b229fa686c3f713a9294e3258a5293a3274421e89ce9a13106420792b30e9934064ea83c9138933f61d588c499e31b446784cfb9ee64f6a678c6d719db03cc04b4ce3895a21eca2d48a181aa22848b24cc98da2332265dccbb229d2f4e341868b0dd52e7e004843917a62fac75b8b9f25852ff61f8904d27f111462288bfd1bad3386660920c9653002426c84d11651336e39183eb05e64f7478f4ccd82ee3f2a630cc61090a11e469e4cc98dae1a6217ec2fd1601330624f849b0dd930d624b8c34997f0024242847918ed32ee4128811278d28d61c4838b146932ce2698b0499473f6c6d84ca18096014428c4c8d9df23c4c7184c8b828a100a182c303060a0a3c5a342e985d20bac0424c898ea21cac85f8fd299073cb49d84641990613ca1d3c641074d320e25a93c498f338a416682d31a35024e23d809298e312042934c6da01e2852635c84908bd31a63ef87e10f96401c8e1812e93d3040c94040b38e2a27a201fc0b3007d14c62e685308eaf05843ab44f58baa13d2633c24f237504c60a881308b2717f42c94c65849e477225dc6c9212510de25d843690db0f4c4364b338d2e2cca598c51918ca14740288b309713438c997859c897312e45c44c658a323b84631c68f0d0e147240ac47f1029318669b847f1a69317e10690690b8d316692a840886eb07741ba81d898af03640698cec98a3038c06a8d42989b0c0c1a24c479af635c418b8d62988303b485d4c3d836e2e124f5c5c50b8e)) (q (ReplayFast.packedGroup 6 0x380c2958d1300962c6c20e8e0a8a570ad47018d5d059e37ea15ac273286e3f1210ec21d1a523a8c27e8e9a843b087469284fb1a4d08762808be0840327046cd41f38f7a340a03bc077050e0f5c45a821d017207cc73892c912b907ce1eb8287116a01dc100896f0e3247ec0c58fb722a207f410e81f3005e09ac59180b903de06945c5853d09de472c15a878315850ad60f881ef07ae0a1c45a8fb704d602e4277848d186a11dc263830f05224a448a2834f056a1ecc5ce80af0f6a21a42958d6d1b061d1c6c247b3996a32c43a38cae856b2fe4529856f056a1ecc06980d91766158467547b38f662b44295886515a6334467a8a2d19cd2b4e01a815d0ac21e8c67c826119a52b4601a8cef19d23394662815d25951ece044811722961ebc3d98e9f1dde28b477f47b38ac23a843a38f02856b2fe415a8ad115a61ecc69d8d250e8e34f2569ccab194e1d1c6524ad19a82349c3a38d44856b35246948ca91a9e350c0ae82610569294e5fc84f50292294c582815115a22c4462b8ad319512c4678c8cf31e32158467b4b059c5e15847164ad381be350a568c25304aa3aba4b7c3d7050e22d403b821d005e02e435a868b20110c3e187818f216901de05c83d7050e46841eb8b331f0a0a1c45a8fb704d602e403b81ef184206fc220896e947b206c51e4acf8c96423a558c5330bcd2a7e0788d7694f7038c7794a539a0632e46d28b051b4d1a3e68d83531a0919363478f6688431f1c1c7842088a7114c3269170949b013483043ab8756170250dc1dd191607624ecc0d501c614222becc59078104fe09f83dd87b20d7a09fc3dd032a04fc1f882f50f0a48dc86386ff14a2276489d857d11d2294c9e649d98ba626f488b8a4e8afb44ec2be88e892772014759413f85ea0f24396813e87bb0bd439693f911d2226c0ca8a3f12763c7a17acad10f0a0f7452682f515a62b44359940714350f7664a8ad085eb276457c8a9f15624efc8708a7b159e0e241ee82f495f30ff4570cab11f610f761e48a4d0796286c5688ab107b9280e1818a0295b331e472a4ad58e5a41042e985491ef51bae375839695970e2c6f14ac98d1a1a147e392652125278606c84fd08b527062bb85751d35155624f86930aa9248e2e989c088e31b2423846f388b2006a27ac6f312461bcc27a85d313c12b1e54882d1156d2ab609b917c89d71aa42754a9b9b5e35bc9d18344948b1a8c6b586e4940b1e0c931446995ca11a4018419f8d86067a059c0b32289280e10d834493df0f6c90549a5913639824bec3d3128125be0c78bde861700c45888107061525ae36690e5248611ac399855115c924ee2d08a9e8b0316044ea492389ea278a484c0ed212d16262ea89e4801300242c442bd80120af2476c0091ae123960048b6691b300245cc48bb801233b2440c009199121b60048d368fa70024678430580120c12152c00905491f0600492068f53002450142b180120ac23cac0091409025e00480968c2b002430a479180124732116c00904590c2600483088ee700245a3471980123e3238ac0091c311c4e0048efc8e13002449d470380124b62194c00906511bae00493088db70024978469980121b6a2c8c0090b211a3e00492048d0f002447244eb801213aa33fc0090d31199600487188c9f1754810879521b518062ea8d8e8bff175433290208bfb17f44f287990baa23b22fed3ed13c917ee214845e8b871e44294451b8d1a306a283c6850d1a1b92272c725071a193c3a544e193da174c4f844d38e461d2a237c3c91b8d102e3608d8c87ab1b046df43b78bbe466a19fc78528990b160528d7285670f2466d40b38d5202ca117c7231535026604c84e4832313846b2412d82b204b203ac13710d9014e24988d880770f6c5a4401b8ba22d2a004c0091212006c343867f0076178c2f086e48077002401d8052801300241598b4d003607a4381923716d100261178009190a120c00d807518fa0b1459684d301be14ac431900703210b160048c850816006a159c009087214ec60c422f8036178c64b41918ac64ca45b1808b034a2e6a03ac191003501c6635879280371c24389801b00ea01c401dc0090bf61c0c29d803b087a48dc4cc407580361c24389805300e322ec46f4053801210e460c8051009a248c4b5851b007613442af8c7a80770144484892312d6013c2fe896f0b422f8a00dc703246e27bc00d85df177600ec00d89ef0a661f4c65f85df0cfe1a1c3738ba31752014c59b824d185e057c5d240538e121c542fe860102e205ac60b807517aa2d5a01dc01b13de177c5e18aac803727bc004803908721a1c33f85fd0bfe2e041178be9003629142488bc708de16ac02984f918c600ec5d88b6d09a2149402286e91f26219407588810f462c9c5ba403b801210e4631805317d200e4343867f0dd23e4c7a680eb11022dc45938b750575006e1178b81001210e460c86870d1e17ec2fe801b17722ec45d784d10a2e2edc27d8acb0c962b2200dc68f0d0e145c38985c30bda08bc5c0800913de1c242fd867f0bfa180416287830dd201c400d8b2909a203c48b48c7f1796181c7f385ab0b5216745ec82b31c922e5c2d88af8803719fc343822f0d1e1c4c2e18b81001210e460c82c50dd217b43c1851713de17ec2fe8565003631fc5af8171007616a47c98bcb1e9a181c7248ad88077) (ReplayFast.packedGroup 6 0x354087816b229213dc2b78e630a06116c98c88950bb211fc6658e5f0b5e39e40d784e916d218443b2411783a23102064c10d1ba2026c6ca8e75022e39dc2d881411142348406481d71caa0a7c11781e30fbe1f5c444818307d6176a14fc0c91cee050473a85b102f2026c6ca85250ade06140a285d911162a0c3ec8182845f374406d8ccb013636540eb8c130a5a143c28a829f057a1e72064c2a11cde026c6ca816b022e04346e88e77028222846908993049a03b473a85b102f2304c0648c5f0a5a144c47c88fb13b6398c15a8e7908fe0aec14f86b316d1050673a82a11cde045c73b85b102f204346e8809b1b2a304c27c81410192348404794110a061f7c73187d709ee03f40c040c982d603b48d780c9004a3a9c7b38f610376161c380414189f239d41508e6f022e39dc2d8849b02f2043404d8d9502d601346098c11181a0d5c0eb80ed1caa1324292858d0b0e06140a0814527a212e41c0865b15261b6c61492bd1c3a35a4547822f06aa1d342ae91828a4b026c6ca82a11cde04340b594508993162c989802923ad0d5e27c8e75054239bc73b85b102f204346e8809b1b2a34840ee808f2822140c3ef8e630fae1fdc2c581a311ae0604312834f06e60d9c0088e1d16ba08ea08bc5ed021b07a41508e6f0bc239a473b809b1b2a0d5c2c58e6309f611ec02485a91cea013408685b11b6e06942958d69094a00d46908b91022e14942938863049a401c91d8659199504361508e6f013636541ab858b0ade04342648db68a570de428c44c98bc239a473b8e6309f611ec04d8d9502d61764446888f1072278415484271a42397c07492ff254e39ea086c2a11cde17847348e77013636541ab858b1cc613ec23d85a90ade05ac73a8179030a04544f1888d0ec220e4154810c86af0a847378e770bc239a404d8d9502d639d402682c71b6e16c41ab8d6902021324923814d00562ce4273c09b1b2a044c7348e751826139c66581b51c9e14ac4e181370f2224d2295c3cf13621acc4f844c9839634845c8808f0a022cf40604357813613246ca42a1813636541508d6928e20d5c264c1e926f10d5e1508d690b3e0d5a225c49d0a690a862b08e74822f135c08b410d884e043214fc0db01aa332c8c68d20821b111472f409b81360a846b48e75053e36dc081810d1cd239dc2d884e70362332a150ce75053e36dc0868e691cee0a8473184fb0af604548ba88bc854339d414f8db70ac239bc73b85b102ea046c607932f098e11d42b788bd0f9a22142e7429f838e06946b48e77021a39a46908b9116a6398c14f8e5f034a35a473a85611cde125c086842d054215bc00a9312854306946b48e751a42043473488bd0f9a401c32c8116853f06946b485651ce904362f08e6f1cea04342af8e5e822f069c665410d8bc239bc73a810d0ac235a2086c10d085a178408b83572661045e73b85e11cde15d40ab8e751a4206946db85b1106104362f08e6f1cea15846b481a51cee17847378e75025616542ba8db70b6206442e3844a813737440a980451cea39dc2f585ed021a045c69080ed0136397c01c85651ad205c40d581ad1326332c12680db12c6136415d87e1090a11e48038e791cc644cc46d829e8137045c69084c901360a846368d68899315bc2bd8e63085a4cc2150c0ed12c6332c0d792df0f39026e08b8d210136054c73a81710356264c665824d0066036c4b187e523ae398c2bd8b2518d20ad473c411782a639d406a94110fbe1f843db90070542332c044811726324be426385031cbe4cbc73142a182a650443ef87cb035635a445e8c0f0af63ff4731410d9b6e040c6e88e751cee16c40868ccb12c6022c264410da89a37446db8e751cee16c408680f302a614cc15080bb0052021c98987b91cc50a8673a8dd11b6e39dc29985b1021a03cc295854f0542398c41590d302e2303a2a7cdd101aa4d4c690452b9b6e374473b85330d521aac0d18e63054215ec06a852b05ea348415a943a821b39dc0a9856f13d204343ed87d51a42021c41685d909f241c2273c77b01160fd626b91b101510d5e73a856f1cde157c72f83571b2a39dc2f585e70b2a06947fe8db7199616c40458e6686af3dcc64a813702ca041c0268c130bd6179c0f481a521f606c40d984951ec20bfc727922710da2c4c37e84e70a9d089622482251001061e0bb849b030e034406d80d50e322a4c6658d2104da38740d581af03a207547018d691c9e365472a831d06ad061e0c38d9507ea074472a8d2123f20b5470e418782ee061c09481531ad239dc0f18c0f0fbe1f2c50a856f0af62454731471981c6035473489931a411c064368f728c2720dc083937906de0d8c38085870cc914ae07180d51cd2348428a9352865b173457d42b584e609d40f082b51cbe13646658c3d181d0ad62638083065a0ad4301844c865b09cc13a8e3f04de380c03d80830fe21f142268613099e0cb46b4831b25a2241c6db93031b290cb61398c1304ea01fc04181e11cf64cf4871802d0ade04a45c281b7035a0cb46658db70cca29bc2c68d94899f07842f542b584e609d471f826f1c0609a470e81f5049a01fc03d81e1042a085c1488311063646346b48ccb056a0a546ae8499014a012c5e28b1b053e374470e8e3f035a057c6db8f730252365401680fd06a611148fb84c70f56133a15acdc3056a))) (q (q (ReplayFast.packedGroup 6 0x4c542048b6908a109068a08fa504d21cf43668e7322b609042a885ab17e107968a08fa504d2293409e829712d5046678a87590f0643847c08fb121121bfc386870b0232422487086cf03ca07a450241e58a664afc6008ce10aaa198c17686a9205904662998ca10d464b4c82386610cbe508c0f284710bd607540eb8bc522c605c440b81190ee62b9415382a306fe25b49978690853304dc595866484533a74758857b1b3d083668083c703d206340df81bd041a33ea113cde1034e337a102c8910cc907fe2a384a721a107d641e86c90e2a411a0d6c82711d607fa0c3c3cf21dd04c643f88eb11910446326858d2211037608790fa815f185c47988e4815b041c0a5930d030d00860108d2f01ba34b40568e0919fd02b60268d0501ba34b4035806d015a0d3c4028311073d02b606e8d2d00d601b41ce4021815e343c05681b119fe008464a8d4d034e01ac034806d02220a442b28d390c4204c44b38ee72882374a098c3cb022302bc68780ad036233fc0268d05004232540278d1b004601bc35d891d1a26089c05c8999088e25cc21e8d38804302bc68780ad034e06c467f83c701ba34b40278d1b009a3414035802100da044435d8d130452415c35981311ffe259a098d15f216a0d841934111815e343c05681b119fe0f1c06e8d2d00d601a4010806d00de0a442078bbd1a263e3c18e893e815b0444a1b8cad015e343c0888d4d015a34e426c81a51a0e358c06e8d2d009e346c188833709e2344a056c0af1a1e04440d28d071ac632b406e8d2d009e346c011806f02620c4419b8d13088a0a6426380ac826350dc088ccad078e037469680511a7e013c68d804d1a0a01ac0108cff0222344c09881ad20ae473c7a48d530c560c9c9e4899e835b008c037844919fe01346828311120e1f14433804f1a36044468980511a7e180c30b8d5304aa18ac23f865482230a6435d40af878e07840578111286e070a088c0af0222344c036802104520abc20d809a822302bc0268d0502a6014469f804f1a3601ac0368037049e044469c81ad286e33fc35d832b05221f14310884b1a8d06b60278d1b015e01346828cad05321aec213411186aa33fca1b80af809e346c0268d0500d601b40578cff022230b40708b95013607d468986bb052206b20fac06b00da0abc0d6c62102610446188804d1a0a02bc67f89070f8a00d40a980511a7e013c68d80231bba354c0888d13239604c61aa8d3882230c440268d05015e33fc48387c50fe200d40a980511a7e013c68d806b00da081412781f5141e085c42587a5195a180c6a38479217a34e2057c311009a34140a980dd1a5a014469f804f1a36008c03783371a2604440988cad0532283c25487ef08f21ebc69c9341015d04c6088804f1a36037469683371a26093c01b804d1a0a054c0288d3f004608140d68d47238204c20d6c47b057504c60868d388223037469683371a260c440288d3f009e346c0268d0500d601a4036806f185a03840d5809b1a0e04445de829122d61fac3e589e90af63542088c06900da45e206ec04f009a3414347843501ba04441bc8cfe822304c4656803300a234fc035806d0222343c16281ad08f211ec69c89191a8d06b621a804f009a346c682815506ae040c20c8d07035a34ba088ccad009a34140aa80511a7e06946838d4d02223542098c1b1036e132468740dd804201b418883171a2608a406e82b9055e34bc20b809a81bb01b41888021062e344c1148435009e01343478d1b04a634140aa80511a7e08146568033099e33fc09883190fa234bc156809b01ba204c59284791aa6473c69c44cf862250da264c4191a5d0c5e21a804d1a0a0c6c18b8cff1a5e06cc0db81ad1a1e30b49908d06886b013468280511a7e15dc6a5856f11bd109ea1b8cfe86f344a4098435784a60d4c36f43558aca3532199c6d511d90cae18e8906856b0cdc92f42a98d260dfa150c17126f220dc0838f731ec2161c436429fa40645920a6c4f926a5052628f89e882830d4c0a991808223022c3dc410d809200e423c82ba8193058424582ba8137026c6ca80c9028239bc0ae8d69020e058c71f81611ba204340a7812911aa07a40d881b3192a0cac15f81111c9e0efc37e41418192026c6ca8c13028237440af81591c7e35a4083829f019205046e8815f1c7e026c6ca81591ad2041c5ad8f7306661e720a0c1e91cea04346db8e770b62178473480c900c6053c04d8d95028215bc0c2858b1cc613ec2ec89e3111a1d8441c82a9084e39ec72f4141821a39d46db8e770b6203240a7809b1b2a05240a680fd02261714273410d821a05046e8410d821a026c6ca810f0192304c0af8159099e38fc6b4829f8b1a061e2c386da8283032473a809b1b2a06941bc81a71ad23484665815d1cde178473b88871cd1043604d8d950192053c16394508193026c6ca8c13054239bc0b5810d1ba203246db8e770bda045c69080d528221f7c3f087b70f8605040e98e55053e2de415a84f90a06398c0d193130e7e10d4436818709710ad698c80c105aa332c0058e1d035606bc1b58d691c9e4abc71f429f813636540648db70282074c72a810d1ba20a847378e770bda045c69094110fbe22242b7901b1cc608be28183f10bb9050604d8d95054239bc0648db71cee04346e88e750bda045c69094110fbe22243db88490fca) (ReplayFast.packedGroup 6 0x17c50c80570b9a1d4c34e86490c961e1451886a50d8a40b42e58a230a460a040cf405f80be2b7c1ec881b15023eb44ef405f80ae16f402f8a3307b204740bc80050ec504762f985bf064614c443e886f0ada0c543a1878080bf16f49d3819c80af015c2de8adf0d4a1e141f093c1143e0e8c55340578b7a3ebc44f88730ada047436c889710f216fc045843d0b9a151c2e7870f211e129c02f8523090e167c06f80330d3a17cc3a98057050610ac4d5827d203e1f742eb442b8f0a179a141cfaf113e21cc36c889710f216fc2e685470b9e423c253805f090e037c01992a10f5e1e8c490817f87c226aa02bc5bd1f5e227c439856d023a1b6444b88790b7e022c21e85cd0a8e1c3c84784a700be121c06f80330d3a17cc3a9805704fa1f742ee92a10f5e1ed4434852909fe13ec0bf88b108560a0c3c645dd8ea617cc2a384a7087a1a7436c870f0b7a173402f8faf112e227c847848710e621e42df808b0ada047402b827d0fba037c2eb84870b42170a2ebc8790b7e129c3a985d684fb037c019884f0f6214a405384ff09f622c4215827d0f1d175e27f817f04fe22c22deca570b7a271a2e7c5470b9a10f42b6815d0acd172e3c286a50dc916f600281e90b9a17ac2f6859f0a4607fa2ddc27f05e610f40ce89b3113a225c20893fc8b3308f4103455d8e5e35ea2a7c92313850f061468193078114f635294650f0a40b413990c71562090493e452b9be2357a1b2c3651001149e6da81be8a4b2a849ef8a5087c30f841af451f80d61452110c3910442200228ac74110d900f6362853f0079014609b830100a21942289c42d004113c66e984c9150d139e1fd8fe283cb11ac12081e50b2904ce0a9901902650906235824085331a3434280ed0d0d006600c829880ef006403b430b80320c2a234c01908d1133e00c8a448167006405944cb80322ea2264c019162d131600c8dce895300646b54471803250d2182c01906090ba600c82e888a300646044435803230c2213c0191715106600c8a0a852f006414b441780322c6a207c01913450ede00c890a86ff006432d437b80321d3a184c0190611066e00c819a8077006401d437980321dca1b0c01916890d5e00c8b4286ab00645a043278032249203ac01900e90c6600c85ca862f006429e40b5803202d2162c01916710a8e00c8b36844f006459741f380322c9a0e4c01925b5068600c8b20810b006458c406f80323f12036c019162901ae00c8b0e80a30064586404d80322bc2025c019116d00c600c8ae4804700647ae4021803200c200fc019010900762cf85948033007400c801f004207a447b402180960134702401f803e012c0f9801900a201342ca85e103b2241200fc1f3003e00842ef8a4c803f007400c81f3003e012c02685e51c09007e037806b0b5a007c011806d192a431c09482c5125900863528051009a1d7c1938598803b007401085d7003207cc025804d0392076411383610341089e0268019009607240ec87851209072600e80210bae07cc2f085e5034301440268f0d11263bea010c01912a20082034d0110375008647a804b009a07a40ec401980321e140f983570bd606a478b4019804205e400e81f30a460064034898512f2293435f859f0e460c64482898d031617542568967034234241bd406983e614b44c289731e6217344c640198032062c4824019862e0074396817903e601ac034806d00de00640f4938d07ca0724296898d0ba615243b788e71f4217042538972839325d411383eb131a07244bc422792b21bbc4a941c996d64d0a010c1f300a2013401081e1034a0d5411381c90bc216542f282a311ed089e028804b009a089c6bf8edb1b463b5c698808901a603fc0a8857b0a064664060435587e20072010c01d07e2008400e876906aa23f40cb840700a2012c0268edb1b463b5c698857b0a0623dc79888f486ab00840f9835511ee29341b0c35712090d5600e81f30e5a15249f0853311e9008600e81f300a201349c6818d03160f94010892912b216544ab872d0a924f842998952804306340bc802106aa20a43cc801d00a2012c827898d0b7a25e21aac1f30f0a0d5c2f54021a71a0f94010914f21e224cc48791e1131900861aa801d009601340108df71e2236ac06a85d502a6078c3ef88c70de10d5e19383b686ab00740f98051009a177c2ca804f130a453c878892d23c22432027c72d0b750076002801d009d0cce71283531d09007600e806b03d2207ca28401d803a2412193c06b00de0d5200ed157280a1b2c3ac81f300d20074011806d00de14cc29d86c70d4a3c5c262867f0cc60ccc543404f83e601ac00f802300da01bc4d68c95218e250c0948449009e0e7c99584ca809f01ac027804d00da48dc1cf870706fa0c9a162c39f058907fe34e81fe854701440268d5683e707cc02580510a32260415185ec86ab25a42d6432b846a0aea193c81b129d0b1622484ca83e71e0c3c2832b058a26b42ea8547064e012c028804d0baa07cc256856f149a178c3b3890118a24c8443d432b8f0a263418bc31712090c9e4c2806b00a2012c03785ad0b42347218cc051009a15346c9859d12ce0b443a0894a862f012c02681e907690b1602580510a3225e2151c1e911e9090639e86cd1f4a3cc48a082411ce609a424f90930b560a5c0429245209e4dec07480eb28ca)) (q (ReplayFast.packedGroup 6 0x1fac424845f1876104c4fa80f5174d044e1bb805318862c2c089886d1ee608165ac81ff8ac23112089c37706e22c2c382811303fe058c61d8493114907fe1bb8b0b03fe30fc07180d9174e2cec0e587a883ff0344134849d166a112c5d3813901b603540e2cb1f25522cea0b1c053188611f402480a906d6305402a8b0b0bf217cc0b18c37056220045e08f73006e2d643cf831b17b5058e0298c4308fa012402a85f70bea00e403388530b42117a054c36b182a2c2c054825904ba044c5e08bf3056230dc0aec0530223310c043c55f1889014e0b58053010e2f5c1b58c15015209842c392ab1895021e0298b0b04a6093c12a8087182a2f0462587410b0e162c1b1849f0c29021e1298255182a4cdc625405380a6021c5d3834f0bf217d40888bd704761fdc3ef816b00aa3b149958c3e80a7021c1a785f90bea04445eb823b0ffa214c02985f70ade05142c58c4918760b242318c3f09f2140c59d91af121206e2043c34f0bf217d40888bd704761ff442985f7010e15bc0a2858b189230ec1648463187e13e4281908b1675021e1a785f90bea04445eb823b0ff2011c0298b59006a17dc1638b8f02021e2c043808f23fe2cea088c111174e178c627415b8aca31120abc41117e50556132804c829f162c61d804900aa018c23f930a82230dcc619836b0826305206ec0e301c230fc5f98265081d02a6585825304c209645eb8c4b17820dc41bb820480c717dc2fa856f0b1630ec23f845e80c3094412a8bf3076e312a029c05300c62e9c58581e90541014e0308c1502d62c2c126825d04a6098412c8bf317ae312c5e0840f06e20ddc7b980af093e239461f8c37003e266c2c380f11676014c58f8cb31875018e7b98061182a0d3c2fc85f500c61fdc11d8bd706e6104c619406380c2200460a816b00aa1f7c20e8bf304d6103c7628c3e80c305ac02a8b0b0c260dac0a28f7317ae183c1c88337008e4afc61b882b17824cdc9958039049e07a461f84cd174d01562fc85f500c201545d3815902be054c5ac8c1516ee018c1a7836b1ee62f5c8de820a80c701545d3815316ee05645ac815f182a0584621814f161602b202ac1ff00aa016c5bb8151034a2d6202dc1c501b901560ff805b00c617dc5c78055182a058c0ad815518862d645bb883717ba31240e5856f0b162cec61d80598a060a7a02acb8f00aa2d640a88b7702ba310c0ff8b0b00b204dc0f4811080b307fc1cb405583fe016c02c8055029e17e42fb81b1188a2c7c0458283051e2ddc0ab810318861e1c3d580a909ae178461f428f906e041c4a681cb18662cec85882d317e50a0e0d88b1f011607fc02d8061029e0cdc1058bc10fde1ebc053829527462fca105c5f90be6082a0ffc05b00c217e42fa834f03fe310c0ae815702c62d645bb8c15034a041c1b5836f171e2f5c11d87f9200e0a0a105c311066e082a141cb0b0362311458f808b01524be426384d7186e30fc6b386da83ff07fc5bb815116b20d3c02d805900aa17e42fb81a5036231145c78b1f0206022c3c3878f0f561f4497c8135186e15bc307427d811608460d88b1e841f06945c7420b842e2f020ffc1e9069e016402a80610bf217dc2fa81ff1676082c07e810f020e2e3c5ac808f02b61e2c60a87f906d608ec5eb420b869e018c030814f161617e42fb85f5248e13dc7b0856f0b0e30ec436845f10a21fec11d820a83ff018c030814f161617dc2fa80e91166491c27b8f610ade161c61d886d08be21443fd81ff04172f5c1b58c151ee6056c5ac41ff8bf217d411d834f018e00947b3419f8f5a3b120cec2bb02c2054c7e0417f8116037c1fa411d87d609fc1e593fe811b29ac8638a7080bf2afc8638ac480af180c02b921f00be015c046811d000a14ec35384ed016e2f4c2cd8692823b180c02b805f011a02dc21c8f6d02fe1e1429d8f8f036a17c49d0802f078e1a9c9e080a5007e151c2f98753023a297c5048a49095a1a7c13f86c305c64d6208ec7851f1e0f1c2f9811d14320a3c2c983e90eaa1c94518417f94e228cc08ed3a71e51023602b8603000a249a02fc0570c060014561405780be151c046843d0b9a015c08e85670b3e0f844fe81e9000a17aa08ec3d7050e173425388710d524eba02bc05f07c2015c562408d833a017a02bc05f033a067c435885500ae047430385bd041e181401b82f300be0a4425385470b9a45342b685cf0ace136c06f831d091605fc3cf90072542029c0468fde833f16f402b805f023a067425388790c0e082c302803705e60a442f987530a8e173445185bf101605ec0be8211033e15e42b987a703fe159c4388859229a037c95089ab1e39067e10885bd00ae017c08e819d10f216fc0be817b05e617cc3a985471016228c2e684a70c0e082c30280370522067c0ff8567091221c442c914d01be4a844d587af10721e343d384fb0c5211820cfc5bd00ae0bcc2f9819e84230f8402f419f8ea6151c3a1880a823b0a042a385bd05e617cc3a9819f023a202a0cfc05f112e44bc0ce411d80be04740cec3e115bd047602b85f30ea6129c34e88b1087a173489783f3154623c444f848b0ae6216c26d80df09fe170a02fc5bd00be047450f82dd154d047602f854700ae16f4253869d087a173408e8211033a23c444f859f10b6136c0cf85230855067e7068ac505e61d1c44e411d9466) (q (ReplayFast.packedGroup 6 0x20e44468049171e014c2ec85b11889014e61d84fb187e01362ef8c4e8093010c61b84790bea17ec41c888d009207440e98b3b045e30ca024c041106e012462192c503790126020883716b2082c021c041009220dc0218c3f009a2fcc2fa85f300de059c8ae90fb00a6219c3f880631896097c244865480c70094015802d16b22c2c0518c1508a209740b191cf1781014e024804100de43ec012802b005a45740b38063171e20dc5ac8b0b0f8a014c62580a3182a11448e792d11781028e2a8839b077a0ca439e833a80a70124020806f22ba20dc5ac8035009a2fcc0218c3f01ca097c0a7805280df018c5c78041009220dc5ac804d17e62e9c03787c516e610741888397182901be0248043187e01042fb884d00de44242b7858b18920b2461d406f8082012441b82051885018e0208049106e2d64962805383fe310a024c04d17e60104024805b03a6014a024c0491891014e0e28ba680932e3c0218c3f0092310c24380531876018c0e58b3b0a0218cc3c44063808601242f44053808630fc0248c43090e01345f980e50bee13ec2b8829f1676072c2f44049809a2fcc0208b0b02d605545d38053171e01245ac80ad04a1014e0268bf3008220840e88052809305545d3804d17e60124047823a809304040aa8ba7006a010c61f80550bf217dc76287df0f0e01240544043809a2fcc02080431886018c5d380a300b63d9c41b802d23820702031c043188601040f08063258a3d9c41b802d238206e2031c04d17e603840218c4302d6010402a8b0b0bf217cc0318b59020e2f749868587015a3dcc60a831111ca09740f187e71781018e0578c3b009201345f980e10086310c0b5804100aa00d40f187df10923124031814b16f201bc0168b8f2382022c58f406382d617dc2fa856f00c6118c625850304ca2cec5eb8269132502be0218c430b162452021c495009a2fcc0ae8ba702ae02bc02180c902d20942038c5f70bea11f403840c9808220dc00f8fcd01e606e2057c03500662d6458f816501e6007a021c0af1896122c0268bf304be055c0ae8ba701c212541478c3b085a047c09d801f01da2cec02180c8823f01549988b3b00860aea057c15d174e01345f98041161609541278bd7040630ec057828f04ba095c60a8bc103fa24ac26f8794815f2c2c2fa8035006e047c1418b59178218e401780af239d0a3e02480e100aa17dc2fa87931092117c2b88c48850700dc0198bc117062c7a101c42d0a2247cc1014255809a2fcc0208b0b08fa30ec216851123e6080c1328bd6840734cc31d82030a1a19fa0abc04d17e605745d3825502ad099616682cf1866075c59d4255849e2f5c1338251883a3052127c2cf04772cec0eb81c5882a30ca0abc24d00fe01ec0ae8ba7092a01345f980410bf217dc7e68147106e2e3c01280fd16b2055c01a8c15082e2a4c6258bd70916011c06387f31676023c3c3415d892a01345f9804100aa17e42fb8167166a016c07b824d171e055487d8837004a03f45ac803502ae305420b8a9318962f5c2458047018e2cec06b808f1e69055e01287471896112c5eb82cf018e2cea0aac04d17e6028e0e681cb00a730cc1698b3a809b01343718c4e809b013402985e880df17e42fb814b01fa1e1c8cb4053809a2e9c0ab8c15187e05ac24b8053189609cc5e2806f167603c458f85ad0bee15bc2c58c4918762f243df82c880a705ac071804100aa17e42fb82610912014c5e0826b003e266c0788b3b163e010c01991f50112053c3c380fd0295014e1308041006e053c5ff8bdd171e2d640518162809b055c60a804102ba310c24b83b7009a05546258c1d04d62f5c5e081c5221207340e580531865071601b85f50be6018c0a784d510a1057607a816702ae30540ae801f04e6044a0aec4990225055e0208169274502a631e8c3a808302a45eb815702d20d9c619815d186e0104126825504a2312c5f9806f01d6014e16a8b3a808307145ac803502ba30dc0ab816901522f5c023805318860d3c02a85f90bee17d411d87fd0fee1fec429824f04da09945f98041187e121c8fa87a1163e034407180d9091a2e9c59d8c3b039646bc27c845c8083125407c804084cb055c127826d069e17e42fa80a917ae08ec3fb81c516b200d40ae8c3706ce30cc0238053188601549968c3f092a2cd420a8ba6849f0d3c2fc85f501522f5c11d87f90fda057461b815702d2014c62185f317823194148824f090e122c61f8c4b034209d45f98621052a2c7a006c7ed200e17cc7fe932f163e131c006424f869e17e42fa80a917ae08ec2f98157038a1ff445687fb16b200d40ae8c3702d2011c02a87a101a2105c32a8c4a838b055c0548bd7069e17e42fa85f3020e3dcc46a83111782093c8df415780a6310c0ab8b59038a082e2b18c36838b30540548bd704a60d3c2fc85f504761fe43f6815716b2058c5e08d5900a6310c3a38c4b0932185c8e7802f0891058e2fc85f30636085a0abc053188630543a38c4b1616057461b8f73027b126440080af04de185c1a040a986d630540298c430152044e3a38c4a81530dcc619836b182a055c0898143028a04f40d08c3f0152163c61d816301b2037c0e240a980a6310c089813d034230fc243856f015209a41b98c3306d630541bb8371161617e42fb85f50be614543328f7311222d645e0831b042e) (ReplayFast.packedGroup 6 0x305407c8470801b010c0208b77001a312c2458747182a008c3f28c4f0bca258c5d34023804600e461b8043092a01045bb804500aa1e9440980d108e22fca006c023008600e461b804116ee01142fc85f70bea003460a8033174e03dc0b681a51aba2e3c5eb810301161b4c633403380ce008c0218039186e01045bb804500aa2c2c06d8071026630ec1a7835304062f5a006c067004600e461b8043092a01045bb804500aa05bc264837b03422e9c0688bf300e2078c61d800d0fc1008e01c8c37008600d45ac8037178200cc58f8053188603cc27484950446464c0118c4b0e8e3052029c0f3092a05c4111801e808700e461b804116ee30fc0298c43092e01845d380e3008600d40198b59163e05c40d58b8f266a4c82021cc3f00c22e9c0718053188600e461b804116ee01542fb8c4900b22d6407f81e30fbe1f843f288490f961fb44278abb250230ec2b7804280b330fc0308ba700b22c7c01c8c3700a6310c24b804116ee05c462293351455016661f8061174e016401c8c3700c6014c62181ab16b201045bb80ff01c6015476287df0fc21f943e587ed109e4a042b780931876010e21690d3265e13e426387e91d32019462591cb266e010a031c059167601bc5ac804116ee03fc0308ba7167630fc01c8c3700a6310c24b80551d8a1f7c42487cb250215bc0318c3b002a434a031c47b00c501be0308ba7187e01540d58b1f188a067c32c4059987e01045bb8b8f020601bc59d808f00b101be0308ba700822ddc5c78c3f01c600e461b80550cda19d4043808b163e01bc3ec8c4526423b14963856f0fbe22240498c3b21a6312427c85b10bb63dfc0c14093987e01845d380551d8a1f7c42485f70bea11ec0a6845c810f01045bb8103008a17e42fb878b00df1f840308ba7187e01547624061807230dc0298c43092e30fc0208b77008a01542fc85f702ea01845c7810300de2c7c01980df01161e2c3c387ab010e2cec074801f049a1e7c23d93250c6630ea043c04116ee040c02c406f80de06c45ac406f80a6310c6228061171e01bc0208b7700aa31242d888bd10621f5459d882d029a0452037c175007230dc24b933480c300e461b804116ee01842b78c490af630ec932932f21a61ab40d3881880c301045bb8039186e06945ac80ff006a30fc02285f90bee22f43e6878b00c230ec932932f0d5a069c58f88190112129459d40618bee17d4049405380a62e9c0ff8b5900822ddc0308103041d01860298ba703fe2d640338061034a09f45c7406780822ddc2ba8c4880c301045bb80450bf217dc1b487cd0f1600cc108405981b200e461b804116ee011402a85f90bee1e2c02c87cd09f213f40978c3b0ade434a02cc5f90bee229a029c205187e038c2438039186e01045bb805503c61f7c424804918764cbc26387e909f2434c2b7932118d201bc5c740498bee17d42bb845e807300e40884043982a058c5e04039808600e42fb85f30092312c242843f009a0162024c17100a630fc0d08bf30092305420e85e1174d01260298c3f0bee17cc01c8049087e05c41bf80f3188a136458f40538be617dc01c804900a610fa02ccc3f00a71344622404982e217e42f98065090211e461f8c3b03422fcc0298ba7009203dc3fc88db0fda2f0410a82950421014e0b881a117e6014c59d863504a1014e0b881a117e6127c029853500b1014e0298059859e2f5a029c53700cd00e6422883f108e1fec3db87c9007211dc03284830902121423c8c43187e312c61d805317e601645ac806101da03cc59d8b1f26320b3c27c8bd700cf476c017824480b31f2c02c406180822ddc2fc85f502e20dec29a8c1510ba2f5a02cc04116ee4a74483834f06220e0c82d8c1480a700e42428c4b090230fc2418c43034205c4021c15b16b100e60218ba7107e1f2c0208b7700c2310c0ad8b5902e200e407080e301ba021c5f98c3f17ae2e3c2658141182900e60ad8b590072211c0308c4300822ddc022805500ce09340298bf304ba095c60a8bc1066e3df2029c04116ee011402a88470072019c12680611886056c5ac8171107e21242078c3f00a62cec075882b00b1014e0308c4302b62d640b888430f5e20fc424803900c630ec02980f10c322c7a031c5f70bea13f422e406180c2018a043c0db00df06ac58f4061907e010c5d38061171e010c5d388410fc201045bb81ab12c62c7a030c7cb00822ddc3ab8c48808720fc01c80611886158c0218b5880c321143fd804910861ebc423883f007201045bb804500aa17e42fb85e1187e01bc06880f501d203bc0338bf316762c7c030825d04ae02ac0448bd7182a2f041488787056a03fc5ac406f8bc230fc0ba88450ff6012441f8849007201045bb805300b330ec3e78c4880a7211c422804116ee011402a85f50be61244415824d00ce03945f98bd903e609ac5eb8c1509aa2f02024c04116ee17d42418481090a11e46218c3f189630ec0ba80f70896132446d8bd7182a319c5e0404380822ddc02285f90bee06c40d28b1f171e022c08187868083014c5ac81070082012461d897b1886010c0438c3680930124020805316b220dc0e58b3b17ba15bc624805b171e010c61b85f708f20164069821080c7158c5ac4049808630dc088804100922f745ac80538086056c61b4049808630dc2fa856f0b16312461d84790bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x34406c81730bd501e603c808101a20c043ae86d10dba1b5c06c816f015a05a41a5853300fe2204840911301bd01fe0b4807f050e0a2c68b921922263dbc2ca40e188123d8a06fc50d0b290366093894081a30c04068834702ee0d2c13682a281a305c4151830102e2036406885df150e037613a8df881a305c424d80d1103e16b2068c0d106020f0c7b181a500f605c406c849b081202b42ef8b8481b702b41be40d98192103a069c53b20b9034688f83fb07fa0c043ae85e10a7619440c59145037e1a1434688ba819309c43a240af81f248fa056c3910726007a055cf71082e43e2054c5f50d721cac67e88ae814b4d6c25e86ad1f8e14b4279844325520052051c3e913ad024e5608e07063a3a02045ca370a3208744f14087831606fa031c06313bd01c61a1834b05fe4c52037c4d10c0e3c22033c4e113f90196352835f278228fc8638a51078e1e1491b8c950e0a0fac0328a4f207e26f2032c785192a0f8409f89ff0a7a1a7c13f8a4b095a48ca031c2f50ba6276a030ce7b088a12542f3405d85d250ea02cc46b0482165202ac3e31c020002029c3eb27ed01363ad81f4809304ac10040238d0a008a022c78328d1010634a8298807301740964035857e0a4a016c1371661006658380571601004635384ec801f015c4fc400d876e06842f3400b8bd2002428b40038bc229d2000c003000200b47634001803236840018d7d02a2314c00680011bbe00e400581e30fbe1f843e587c3117a4a74483856f0a8a0bc41c287351d0a203499b832104b63b42005c0011bbe00e400c8da1000635f40a88035008a078c15d87df00161f2c76188bd0ade3b3c765857b0aca3afc48a8ebc801700046ef8039003236840018d7d02a211ec2448ebf1da2078c3ef87cb117a4a742b7800a800307a47658ecf0bc23b0c0ba80191b42000c6be80ff02a215940f88ebd092e007c12680111b7a010475f847b0f7213ec2bd800f04260002020cecf1d9600446de85b1265e3e3c92989f080233b2c76785e11d86069c66e8887038e34ba001c003002200646d08103009201047618003003236842f08ec719060da2024c7cd0fb200646d08103000606c466e808b1d9606042d88ece80833b2c00c8da1008236f408180031d9e16c40d8817f19b901060d28002802306946de40038bd6000c2b78ecf003236842bd8e571d7d002e1a780191b424cdc7ab8332800700646d08ddf02a600e40f187e1200e1f7c3e585eb02e24c8409992811b7a03f4001800b002206ac76585ed19ba4be424d8c691d7a131c73d81291ace154c18885ad098e4cbc75f8dff1e92180c73d802f0fc21fb43f180190b3a1cf401b804123c6085c768833b1c2101061a7824d046e091c7124019803217b40248ec702d60104995403981c600e47614049803251c2020c041003217b2020c0190bd600646ef80390ade31542c585a91d7e3b2c02482a100aa00646ef8c55054235f40ac816b007201040f1811703861f7c3f087e51a5e03cc42487b70f86116c060801f112a11fc0058ebd1da20484111837f20a101260b5858b1d7e15bc0a2804902d600646ef8c5502be056474280ad1af900e607080db01aa01347278cdd1a5e14b401c4049808200646ef8ecf03c61f7c3f288890bb216c46de81d303a23ad4697845b08fe0b4c76881a11c9d0106767804100b201242c580531d7e140c69781d100a9014e020805300b213e4767858b1d7e140c69791af1212070202cc0190bd6010400c805925ba06f202cc019008213e4767805903a6074475a8d2f0a02140c7618ebf091e11cc2f58bff03860b540798e25047e2d5202cc04100ab00640de405380323b3c76185ef09f618f475f404d81b6035466e93531a5d010600c80410bd5012600c85ea80833dcc020816500323b3c62a863d1d7e13ec2818ec31a5e075c4c98809072202b2020cc5526f213e476780491d86422c69785031d7e163c0204049a6f20064767852309f63afc2c585ee803300642f38ecb00323b1c2b08d7d00923b2c00c8ec718aa157c75e81e9092a438c020404980323b1c76585611afa059c62a83170a723dcc0f4855f008220dc75e843107220892016cd7d0ac23b2a00cc1e91d9600640b393791afa159499e8ebc8033178476181671d9e15bc2d4858b1d7e11ec27d80190096026c072804d01de072454982751c4a3b44315852921ba118200cc1e91d0a161c2c68c5500a600b401280190091014e76785e11d8615bc2c58ebf18aa013474285871d96059c0a381a70a2a36f40c28bee809b3b2c9c48cdc80933b2c7678143021e36f40c285b1146d01069bc8041106d010e20e809a808314547b94039a31a315415382b70e064d4a01bc5cd15fd00ce13786171eca472a011c68d0556025a006c023188608140068023809a010a006cc430046003458f402380ce010c01c8c3700822ddc7fe81b1035630ec5d38b8f08fa0524024400d808600e461b80a5001a2f04019826d004500ce052800d178200cc01c8c3700822ddc58585f90bea305401b87471896472c30b802f086210b41979439125630ec332813d08fa012426f885117ae1fec42e4037807230dc01691cb022500ce0218039186e2c2c1268023182a098412e825318962fcc5eb91cb005a0ac2011c16f11aa042499c81be801b00e461b8043092a003412b825917e6) (ReplayFast.packedGroup 6 0x7d60078aee83c3003c57f41d1801e2a720e6c00f13a9072e00789fa8393003c57a41c5801e2bda0e0c00f158906e60078b088357003c57641a7801e2b7a0d2c00f14650686007891a833f003c48b4195801e2b9a0c9c00f1601061e00783e28307003c51d4181801e29c20bfc00f138905ce0078a6082df003c532416d801e281a0b4c00f14d9059e0078acc82cb003c4ee4163801e2b5a0aec00f14fd056e0078a5482b3003c5524157801e2b720aac00f1439054e0078a2682a3003c512414f801e28820a6c00f136905260078a16828f003c5174143801e2bea0a0c00f13ed04fe0078ae8827b003c56d413b801e29a2097c00f15e504b60078abc8243003c390411f8e7e35649bc84071ebd045e007811105a228ea089c7831e9504460078a4680b301641208fa5228204ec2f48269052d024e0498c46821f003c9da4109801e2832082c783032e27aa080c18d13d50156007805481ff003c54c89d281b3003c4fe40d39eea0b6a046c67907550196360808e80c334ac688405f82d61f0202ec6c5003e197402e405782e24caa007c667001e0d7a010ceb11b7616c4756400f80ae1e142f692a30f0a06d449381b500ae4a8c3c285e71bfe2d440f481e107b2003c0ca810908de273a007c021032a4a8c02b8785001e07a42f6405787ba0f840ca80210b5e4a8c3c2806100ae034c02f871f01190186299853b00424a8c06c8061154237045554061a546008429d80d9032a4e743c2806100ca501c50840d9832a14cc29d92a301b224dc9ef810f0a490366951939d032a00843c293df021201862e690a280430f743c28c9507c2008407f89f300c2284ca038a4080c303fc0108785192a27cc9ef89c2804303fc9518785192a041408083e102221a9491b855300c250cc34580d9001a509408985eb0b3e0084a2b82b30716274474a402189861a5c383805b0b560a8c206850d22b2050c2cc8020801b17b42f38bd30d2605d4006411599b23ab426c8e9482271e1484a81a911a504461f08785192a26bc3c28c95284a26ec3c28c95020204245fa811d137d043e521811d14b504263c28064820b03fc1af83c7021204141f08785192a50944db89d70b76271a084d2a313f104164ef8101a5461e147c786b1096e37ac0d7892681ff1e1488b80ff02022ae49518afd0f0a325453383e105ba28a207fc0ff02031e141ec818b0ec503fe3c29117032a03fc35f878503d251a455493df14b103fe3c28c9501fe1e1488b83eb0e463e24473882325461e149ef83e114c62804498892f03d20f2c13f869f21e251a41d691a914b20be417d8091095503fe0ca80ff14820f84a038a1281ff1e1488b40fd8b4203ba07cc281011f0f2c3918f8911ce208c1d682f921e2041433888eb1ef246b43b688cf08421ffc8d382e322ce23746e2808f071a03540f187df0fc21edc3eb87ed22ca060408e891f10761a7c10b829a81ef09fc179921507660f9473240f584ea4c52079c9f10b1227f2078c7310de500061ed8000814308b402dd3a501e602842a68d931f7222e41628f23030a154c20286830d2e1a2c02d80f10b5216ac2f08541054603d4a2a84b90d5612a497940f588322f6413583a70e1a081a079d3a501e502869d280a1103e364c20240a181f202844e682d11b26275a050c0f5030a3ee4050855301f2069407b872903c2364c0d4845106be26e46808bfc81f31e0c9e840f7a2020e5c13681a9086903d62f680f38f0a364c2c040f18aa63cc42a694470b2a279c2f340ef87de0e246f1405b80b64b142f540ed837a33ec0df40eb8236061a074c2f3118903861e981a501c101260248d9b1b3a15c46cc40e186021bd206fc3db05d9028e1f880a281b308c481786e681a724dc02b8a2881a30c0c68c4081952a020454480d1152e1b1c3bf8f9c81a327240688a9501022a249d28a8d03d20cfc2e68a7c81a32a540408a89274a2a3429e87230bfe2a12040c081152e491437f94091529020654a86a50f0a32549e08a390b420acc539407fa1be02e45fd407983ca11ac12090cd0a32165490085e8808317b401ac03500fe00d4180853f084e032406983c3150e13c46fc403580821b8c2f28035010201e45b085331b2213d201ac035010314ec2f2875d0316420c3e981be806b150429f80ad0a7614cc48985e50dae1b74371807900820c0409b9395010213d4068834b0c3a2ab40d5939d081200d2068c5e50a76150429f80790a660344040804109ea1b8c368833701b24e5c2758b0281b3396c2ad841b0a55020618085410a7e02b49f780798f0601e403fc0d10bd501e6922873b06021bd40d28127078647ec04083bf21061a142788a8701b237e4213406b84562ab2020c81f00fe037c1808041078601e43ae851501c20a8c10c806a81c31d7428a830107863d8c1b2820700d7064c03540df8082038203fc6510083020403f813706aa102402040d98106127424a92191ed20d12020c28b2222065c03f813706aa0104180876b122614ec5b483cc806b2d84136803516d20ee2069c1a512aa09b41a3407f80fe447a040c30101f20324a20407f81a201e403f8301068a0a1c057808107760a3406940818d1a1a140e680f70b2a236c2f286e680ff04dc1aa868d0d0a01e49d1839d04ea1b9c2f2813706aa01e49d1868d073a09d41dd8287051a20cc82e407980f2)) (q (ReplayFast.packedGroup 6 0x7fc10880f3095a04aa087c10f0282082c05083ef02ca016c0ff8261066a06a41464129821e0504147820b02fe04a42a38d9303fd04a6050872f0ea226a447381b4821f082c1478129036605fc09b814d01160284397838908120f5446e8233021e0f1c32b88752222496c1e08643031e144a095c28f009a07fc045912b02f2151c2e0401d8d720e24474889b103a23ac45483ef0e5e0d74318812b089e007489341b59f5602820d9c14d0aba02820d4c049039504a6094828f07a21abc143875d0116082c05083ef0e5e01dc18782bb02ca0de46c881ff01e64fda094c3d7051d04167ea9427025103d60f4946881bf4d94328804103ce06a206dc5d519c5031e17f80da81671b242aa407d83d201f2053c3d3044d023637d808c80471a5401140a38e220c12016c51d005902263a0830a810b1ab410f82b6810744f42f4407f8a7617c49d481f280fb06340ee407b82e220aa039c0891eee029a038d44b0375018e36480c508d1012e0e282250e5e062c9fc806311d2054440e9083009605cc3fa81c880c70b8c11283ed0712095410e8217038a1b047d583d511d623a447782351ef2226c3cd88cd084a0354082404b83161b1485a83d7260202cc275870d061a10cc6f48242805307a40f8802900e6012c2f185e102ea01ec0f982710b52125c1588fcb00e2086c15782c509de2d440318d8680f700a402585e3198249dc2134029809605d401483db1f9500a6025817500fa099c03d80730bc6012c06f83d703d200a434286950d0e028a014c04b04da178c039826707ae06d40d985e100fe07a403d8083010a1abc01480a38146101c56c40298bc6101c06380a300523b746c084470aca3b5206fc07b0106012c33e868d036a021203ec3db073d01ce03e8ae1103e0ac43ac804b0bc601cc138826d221a1ddc37f870d0e160d2c3754073884e01cc8f4407d80fa020c40f81750b5901f6025842707b64a42025c04b04da178c21389971981012e2f185e100fa16a402580df084d01f64cb85e30bc201f406fc2750dd901f607a82b102ea0e7c03885e3084e01f406f40f5932e178c2f080f50dd906461f483f10381037e056839101be330206cc15b07920562050c08b01b1026e39f863e809b16bc02680051cba36441e9814d280e05fa026c04d011603640ff8bf5013602840bf8d9327be073204dc223011603643a8821109463e44475809b0d521a8c0a681fb0281026e13b86c50446022c06c82111f2223ac42f902311ce1afc25182a70eb61d4401e8191028217cc34e839904f219fc260846d01361b943248fae8137022c06c86bf0ea217cc7c888e709461a741cc88e9113621dc475885f0e46148c284809b17ee1cfc105854517da4e4c1a888c281371b84165809a83231b1404580d90d7e1d6c91894190cae148c282844f17ee190c37f873f2122186c0c8867e84ef088c04580d904223e444748877054e0b4a026c08b01b205940ff86a70a7612dc9ad923d04ee1d6c0268223087208441538f9111d221dc166814124620b4e6c581ca859b022c06c8f9111d622a4811846703961b149248ea511b21924164cdf502990b1ea0988ce8117022c00181cc81170e8404542bfa65e1d042ca84971711041684291268203041408042bb861a4512001c003248908a6175895e844f063c9b1414b975a37da01fc2270d6a02e401f852682031e0c080808a819f075c89e40cd9b5a4eaa045cae100e61002024c53300f101162d093930a8a18342b5400d8ad218349c94007804a26740a54003800e0ff439d87390f06000c2f5910905761cdc0208397008a068c4dc82288007001c1fe873b0e72457415d8737000614cc29f85e108e60034010c3d3006900361cb89b90091000e00383fd0e761ce48ae878305761cdc00181c701c2033c1cb85e70346260451a8228800707c4082800707fa1dd43c1873b0e6e1ce438690b503523b9c1cb85e7001a000c06681a30116260451a80208007033c85080028353374c2cd8506819f1e0c2998be70bcd001e39d82c7000e0e5c9dd8e6d1fe1001e39d8737058e001c38682bf15f2033c3c181a9008226e47458d2d05aa38820d4c78303510b1e3c182c7097206a60d48778858f1e0c38682bf15f2033c39d8737220e375a0d4c1a9220901061e98040857f1e0c98240cf819e42b41e242bb95f21ce411142b7a8920d8215ac20902360eba158c1b10c1e178c2f081e909de2d440b242ab858a009c2e392530376138c9e18d60801f003c9db40f3801e03ca033c00f00cd0a9e00790668543003c8054019801e006201bc00f006d0836007820c853f003c1964299801e162214ac00f0f2d0a4e0078ac6851f003c2c0428d801e17f2141c00f21d509f6007835884df003c17e41ed801e07b2135c00f1a1909a60078e0084cb003c4c54261801e2da212fc00f1c1907e600781f884bb003c2ac425b801e4e1212bc00f27150956007918484a7003c8314251801e3f9a127c00f1205093600788fe848f003c49c4245801e24f2120c00f135508fe0078b068477003c4d34237801e2522118c00f128908be0078a768457003c5484225801e2a2a111c00f13d908760078982842f003c4bf4215801e2aba109c00f15c5084600789e4841f003c52e420b801e272a102c00f1565080e00789648403003c4b041ff801e27c20fec00f156d) (ReplayFast.packedGroup 6 0x15c0df92bf012d015e0c38219043e0cf493e82aa8087086c07682b900e100ae015816b265500ae00b8039033617ac013907100fa005c0e985c70d2e171438b9253033600ac5ad8783004e010c1b98139040e015c7b9833d01a20a8a02bc1bb037a0ae4808404388062f7416280271cba065c6f38068807350bc00b4025903e005c3c1811303d217b402b80170f06207c0f49457004a005c3c1881f15c207a40dd81d50bda070c01c83db248a1c341a480af16f60ffc840831103a61cdc08c8113034601840218c2a80c30ce40308dd91b1237541f38d5a80c3078c3f087c31b3e241c6ba4039802e1e0c18f881f15c207a401281bb031207540e985ed0a7e150408992450e6e1bfc488811907fe0f9408086c70eb2096c08b81c3030e0a4419c81bb02f2068c600824900e600e4217844d015202943018b7b033219240f187e1200e1fb40308c651986302c68a407384120ab4a1d864900c332ec117903d13a500e619c90f724fa50ec049803900c201ca049cdd91b1232f46858dd51ab637945754073931e2dfc01c8c611e4e329201cc0d503c61f848038073195e32dc6678cd5102a335a012c0170f060c7c40f8ae103d217b42a092450e6e046408981a30e1a24441ff81010d8e1d649a99457004a02540e981af06720d1c12d80bb0132045c5c28a9f0dc21724049803901ae348c73f8e7d01aa043206bc0ab01b100e65e88039179902ee0548b84812b0dd40de906d0579009604a80bb004a0dd205ac2f50b9a07d2055c5cd0525029605480a52876061c0e14091812241c404e8880815302a40c38b3e81530a9446c81c2813f07a400b4091813e143c838407780ee4d9400b407780ee4c0400b40779cba02ac14380a9012201dc0b1854702b61c8c3a8815d05e20fbc88d8157228a4fac383870d11d220d4334813c815302ac3918e5d0152096c8a282ef0d82035c7c48de3016a23a40b7822b103a226c2d088c10fea4d3c0fa823303c219247b540d787ca3f8c12b40b58d820e5c12d87231f12239c2e68c23270d02ae00b84e710360742054c28701234e0400b405d841a0244102403d8d5200f402e40a5a0961bb4a1d8d1e8143062c00b40918ba607f2042c085189a0d8202dd103272501361ed82ff005e00ac501821b1c720d2c1b685570db5005e050872327f2016c02681cd002e02440bf813706aa3ef4050805b009a0734048817f07e2005c3a087090a8608b40ff88e71f421c8c06d85bf031d024605081290622016c02681cd060e239c7d08077279642d40b281ff02f216fa026c8e71046024405083eb21e2053405281ff11d601343918d550df6036c05582110282261c8b08164814b0244026805b002e0284391822d10ae05fa048c01702f202a40b280a50152059404883a111ce01340508723049e09342a3817d02f619dc05a8211051a0a6429d80e9039632241d482f9074a030622988ef0f3623a444d88eb10be1c8c2728421018211543c5879f13b2108c07280d70a1103a635388eb1ef20284081826b01d1040e00b944f0d4e23a444d88eb2046028439186490cae1d240a086410abe02e416440e9809a300c02d40c191de1e6c47588a910be18b44bb85050a1629ec1678422816b02a40b288eb1ef20134050905922c202f40a683eb119902a6048817911d221bc4759023002e0284391805b0ea202d479281ff03f2151c0f281cb0bea44dc85580a901d20bbc0a086a102fe27bc0a640b5814202d42e6828c816b005c0c281fe812305e447488e7002e15bc050872300b60d3c127824d0ce602440608165016a04dc11682ff03fe4e1c0bd84ad095e16dc2da82f904221e2c3e681350ec236a464885908183005c25184a704223c940ff40b5802e0284391817f05e61e04052cf3703fd022e42f8f79287e195c22790b91805013636080a0802f028436082230142016c00b8211054e3e44474804d283a072a026c0a10446005c1088f9111d221dc1538d8a802f013435b8016809b01340b280a10e46022c0ff80671f31013602681410446016c04580a10b4202940ff8067208223a444d941d12e2072a052d2e5002d013605282230b42151430184c7002e0284391805b069e1d4404581ff00ce410456a88e9089e21bc43b889b0afe4e4c79581031322192423f87cd1f161f0c42081cb0dee115c21f856b0626241a00bc2230116043c47588e911ce3de47d08823009a047c0ff8067249e152c33c866f0ce612b425880a10ea21c8c0e681ff0a92084444d887700b60d3c127824d118a0bec17c878d0f1e005c3dd87d110a602d4312873f02561924977826b04660b6416f80d7018104ae3a587491322160a05acf2b0396192c05a411f809a073408788e91136088c050872300b6022c09581a902fe4e4c1c083f7078e047a0d4c10f009a0734473882301420bcc6aa412b8396028435c81cd11ce208c391805b07d6215c878814d015605fc945814105fe0f6c0b2864b0d3a182a05ac14101570284391805b07d6215c878814d02fe0f6c17f8f33016a251c17580aa809b0134111810f0256239c7d081ff249e129c256818f82ca1c6c108412b811601340334129a80e0532087c0a10e46043c0e6940b0142088c7c8821101162264033410f81421c8c86c405b8416016c11181b501e72694474405b8416043c0da88e71f4204a4045805b0e36))) (q (q (ReplayFast.packedGroup 6 0x17bc04e859f159d023e21e869d094e17cc2a3895b03d621c442a83f8808714ec49380b70086027c98f404385fe16ac2d480ad003e010c0db81b101922e1200dc0050ade391400d40678a761a9c37290e90172479a00dc56f00ce004c03987270106167c02d801d01e6400400d80b480cf15bc0028e450ade039400280670e4e016c00e80f32002023c05a406780e6019c0f49262811f1a8c00d80830a66411c96985ef04e6197c213401b81e2006c04e844f0d8a195c04d4085811e052203ac93501090116084880f02d900de015807707b600ec0558947005601d401d807701560bfc193829f0d3a040401b83db0442001415185cd087a07f439183eb27d61b141ed88e90c1621bc44d8649008a46d40fa944f05d1040603a802b00ee00ec0028327053e17340fe83eb066900ee00e803b002d01d604f802b00ee0f6c01f801d0156251c11082a30bd900fe03b83db007600fa012c02500e901ce012807280cf009403340fd804a0642025c025009503ce01282a08033009400c40ed804a28f2074c02514350396012828281bf00940f640d9804a097a06bc02510350356012912a81a700949ca40cb804a29e205dc02504a502d6012823e815f00940e840a9804a0712052c0250381027601281b8810700940d5406f804a069202dc0250325015601281808073009420140298622015200ac08303bd004e014801322c2125c2998c010976005490f8f4322c64d5a009c029092e14cc3648012805300e429992bf0d9213e4014859f16de0074037805b00ff1c8c8bb825b071204dc11582250b9a433c4d080810c1221f2037c01d004a0014150823b04823ab47828ee9071a0e3c240901f087a038c11f8df702ea133a02dc01d00721c8c02d81f5016a151c1f886c127f2378c56588eb11d205cc811886f113604dc9158749131204ba02dc0390a8a01bc02d938f001e23ac4748137204621bc44d87490c9250540a1843d225e0ad42b5406f8072173402f403d8ba64fd2014c38102ee00f43c185ad0056125c014806f16de0a8402d80b480df00f401587830702167c00280730e460b1c3a6402982ee00f42d68497266e30047be931508ea177c014806f16de00740158783000a01fc02f81f480ff1c8c5b7801d1f1613e409b941500fe019c2e98dcb039204bc0c8833480ff3bd47808f0f1dca37cc7cc842901c6189c6f7406f82ee00f42d68497266e30047be8137282a00ac2ef878300de3584008801d000a01cc772843d0286180409f406f807a00ac3c183810b3e01fc0378193100e233c4718901032901fe3c1807280df05dc01e85ad092e4cdc6008f7d026e50541c0859f00de0074800800500b604ba037c1770b5a4afc8bd8c34809b1a0434486e4807b05dc014933718024afc99584750b5a1bb424b8ccd00fe0e7409b801d005650545a892fd013a3fc409b9415069e0c4428382910d5200f43728689009a23840528037053e38ac0378394814b38547188c8d09b9027619886ec81330f6c4a3409793a60f242054095a7be08ba049c02b0329023e168810880fb19bc33c82f307920fac65183ac80eb07b413784ad052901ce12881ab038a17440c940678056019a00ec01d004a069a010c02101bd01666e58016803b00740ae807d00b20bd4396802b02c6174c03a81592762239c41192d702b60f6c17f88e911364e4c0398381214e04f2039c8eb115223a402c82f5003a0574039941d0c5e055a03ec15500ea056403dc3eb04fe019203ac01d02ba005c6e584e702b6501c0aa4073913621dc0fb8f2b283a18ac0ab4059802e00740ae919502b2051415f872300f60fac9ef8f8902b623ac4548281011e055403090f907b604f44a382210452007c2d4944f0b2a0bdc0ab401d8ed21d441a7872f07de01cc17a802f02c600740b3945b095a23ac13e80771ef205546d881fb0aba055c09e815b0e7a1a8c03a401d87de01cc17a807b0e5e005c7c481e900b2055c11c801c80f71ae435f81570092059a039c02b02c6174c07988aa80d317340ad4031802e000e134818b00e607a400183e503b9000e1348fad000601cc018805704a601a403e86c11f561cbc4758f7900f605b40b7820f07aa36c4256823302d207ec362813b0cae444c07e817280f73eac474881d0e5e07a40c59375228d00c61348073031607a40ec91fb24ce06f4083803080e7000c13480bd00e6005c7d6818b037a01ec1708daf010e46349a9943d04f204141f2806900fa034c7d5407b84d2000c039801700f64d4c043407b831606f403d8087231a14b4a1e9259159101ee061818b00f6048c0858297003e0f0c2f484910a3501ee061818b23f600c4043918d0a5a50f42f4868d00f6145a03ec181079e0692039c1c703d2265404e857c80d304241e781828007000c13440618d2a0a24142851e80bf016c2d087270a8a017c3a48649271e23ac47488e7204621bc7d0922b0ace26840a184392182003a02fc7272205016e393805a80af0f1c6c8820c8057027c01540439726232c376402b805600be9d28016805700ac01c82c5004e00bc83883b5002d00be1628027005600e42f48017031a010c0ec402b8056005c01c82c5004e17a4017807d00874afc065402f802e40fc385875b005617a4382805f06320b140178039262606342e3868b0e661a5c341871726ce075c1b982070086) (ReplayFast.packedGroup 6 0x1f1c663403b800a1c8c134801d0d8217347cc860100ba09943a081450b2a02c4232806d0b2e2e24311402d80320024016816f0076005c13483c7000a1c8c1f580412276239c7d08005008a007429d937721be05e4250866b0b8101169fb8004808309a4002872307d6174c2ea817304ca07948b08169003a01a486c85472236129c47383a5272100ee0028009005a1c8c0b783eb0032005c0f4803b05de01042e985d502e6083c0a286c90a6607940b486c100f6436414083f702da23ac0bc916101623de4074801d057e02f419a843722ce0b7c09d82e1046646d480288170cc23df4044404185f20bec37d800507d61c8c12282470c8e06b489d808d1ef223a44738823076205f4360807b02da1aa4022820f095a4f8402081690e7e01a4a0e853b21be02e40b99049096a13bc045933a808b0014391916127ee0072020d13b095a030201dd1a5000900b69ef80048033002400c8293022e00b400280cb022e00ec45588e9103a2304119889b05e20e1c9a786490b42097488d8f6b01fd00ee04a8004805b00142e985d5002e0a540f485330bd2167c01a802d012900d600282b3040900b617880050e5e175414a80cb009203fc2fa871d1f4d006600b8019003a01dc004825b000a07a41f88003005a00d40b7940702a500d600286c10baa129c01a82e304f62374350841f0f3619ea01ac00502da053c5658533105d00b600286c1001201dc00183f10316096c1cb80bb22761df447482e31d56309c6dc81530b66011200fc00507e244ec477879b04b601dc001841f05ce0b9447488770d821c8c0258bfd11ba05b40a981a1033e06742d18aca80070f1c00140198a76005c0f485e9000a0fc4004825b0b3e00143608de2801b122c8594009801200340a9801f00b200240068153003e028400c4025866a050a00fc00500f607f2006c00500121c8c1ed803700ee0a4c0fe82ff0442251c1f58327028600947c488eb11d2408c437889b001a07d4020801f289e0784855803a804b1b040024019800a1c8c09b8293045601dc18083d301aa054c36083d501de08e42d081e106ae012a004c005062202ec0048037002a006400d84c70a7600b40278295004a151c04285d5006a01441008203045e1c8c1c4910f0b4a169c00290db11de1e6c4758f790d7e0b8c1ea88cd017e0cac2124051800a436c477879b11ce208c475885f1006175435f903702fa05ec13f83cb0d3608dc11886f905f21a7c060808101fe4d5c170877d08462764032404f805a006400a8009006e01442a3804e80a301540168009002a006400d80bb0b6216d40bc834f0d4e131c01b8005026e0c4436080430ee223ac47488e7002e0144401885f10460a04031806107961a6c37c82f90d3e0334002872313b22374032c41d02be20ec0f1829b0fc209645ed406383d214ec28a8dcd170d01561a7802d0012005400c801b0d4e14ec01b8005026e0c4405d8543009e05e42da85b10d82010c3b888e910de005c0f4805100aa37342f481bb09de167c08d84390ad5015614080050d821dc4474805500c321dc0a8941d03ee11640a3405580ca0012028c017000a1dc4474887711d63de40a481fb119a04b405e8051040a24ec5f6405183d203a2027c005008600d62ea84ad1b2d00b6004801b00b20f4c18086a70a76512401b801703d21944053828b06c22a6c03580dd1105006629986c9001200dc00d86a728923f1c9aa80190146487c05b86a7000a04dc220802d0c6e12a4093852106960e041c983c7010a1c8c46e402d953e472c3744019a6aa02dc3538533289204dc3ae83d300321c4c56480fb00ea4b040569315039d006e2e6801c8033447c00b401587e20012005c0050c9e0a52004c017005a447c07e801b0012001476d85d500860a5401d84a7006900260f481db0ade04dc27c86c90a66316c76c8de1002a17a407180630606002c00484b3180e3b5c7698429003100d617f800500861c8c9fc86a907b60c9c03088eb275e04fa016c01707ca006c2b781e9000a00b436080350072013c1a781450baa12b40988df31b52217c4ec8132806b07a41e9818b014e00d4043935300a20dd42f4404f800a1c8c9fc88eb07ca00e417f821500860c9c01d8987027d01061ed8061045100b60f486c90a6601e42f480cf0b5216ac020818b03aa00e43a0802c8083076402080c3018a0f4c00f80390e82031c0568263047a0ebc09284c4808306f40df812501ce018c10c80d104ce09c418182751106081a00dc01703d200142a3872327c2010402a81bd02f2013c00d821280ab0f6c1e9801b00870014360814f01f20852020c0050e46151c00b811b0036084c03985b8803707a429980130bd10066991847b1bd9001600c80df015e001406b830100820f4c070802101a50066015801b01521d0402d80bb00321a8c02180a5010600742538017028a0afc047806f01b209fc3508055026e47ac41a8209013a0a742fa86bd2451015602180a5011e01bc13f80d9003602a400b81e900b6020c00e8055030e0bcc07b8fdf104a05e440880eb0379023e02d801b0152006402180a50106005c0a282bf0a8e02ec87c805507160bcc96b82c3104a082489b861f0cae0272041c0051936005a021c01b0152465400b4019813e016c2a3801b0152001400c804301e6007405a8041014a023c04185330092)) (q (ReplayFast.packedGroup 5 0x3e003802b0bd217ac2a78049008a062c038400d800e167c00680ed04b61c8c8bb400d801a00ac004400d8b5607bc2f6859f0a760074015807f0009001e006831100ae000c188800d078e00c4006831100ae001c03b80350036003a006c005005600a403b800d009600a4354803b0056000c81680770baa013a01ac0b9006900360148077001a1c8c45f4035807614ec8f39248800f00140118017000e00ec01c80230056011c02580410046011c00b8035009e03f4327403583d2001c01d86c90a66498c969902d055214bc376804d0a0e167c0908dff0d5212fc1ad8035086e1614184404fa8360852023c017000e00ec18883c71f5a09a4354902d002e00ac1888007078e3eb4007860104c9010601180170056001c01d83110e5a01041e38fad04d21aa4816800f0a9203f49f08264801f003c0fe404180560104023804ba83607f2023c5d30082008c01d80290d5240b432286c1042a01f486540298082008c01440418046005c003803b00734e041fd818b01ea2a1c8e3843a800f001c04f802b004f000c2f640078056001c29d801d0622096c1cb80231d5a005c0c580aa804700ac0014007813e001c0238017062201c2003c047002e027c02085330622096c1cb803b0096001c2f581d911ae3dcc2c68bf70072150429d81bd00461d7403b84e320221a64013824b033234b46dd8eb11d3a30e428188a0800f012c00b809f0a76013c03b901100a2001c0b585ea80a3005c04f804703b1013e01c80408097010401c80498a761d7403b87d2808f14cc9a98049013e06ec00b804103ae0c4412d8397008e17ac6dd8ddb1b3e3364307856f14dd011e02380408093010429d801d0622096c1cb8115008f011401c4041813e0102022c5330eba0242020c3110a663f6400b403b8c922184002402d800a1c8c9f5401981ea1c6a007c20d079205ba001c02d00ee00140048723000605bc0a9800f27c9000e0028723003200b41f880770012005c9c09195000609e436093f911d623a47bc8877113600ec05e82db05be233417382e5008e05b40cf81511e3e37242e985a3033900ee1fd818b087500b6004802d022200ec006c38b000a1c8c101820107e21b046e493f91596058447488ef11361e6c00688d08077002401681110716001439181fd078e09a400b81e9007614ec8b0937707be39c410a817907e2082408d85d51202036c47486fb064900ee00b800904d21aa41e3802d02220e2c0028723040608040fe80190176007425383f10d824fe456588eb11d223bc2cf8f7911361e6c4688649091600ec09685f30c961a743298097115e4f9c13c8233069a0b04170842505ae) (q (ReplayFast.packedGroup 4 0x40b780690c02083a000c00d000a005c001802103d20fc409b801100120a8c7a5859f289a0074391802d11d2226c3a4864900020a4c0a2840d057e50540074001801a005c00180110a663d2c2cf8005004207a41f8802d11d2226c4038381289a006c300800b02960002008c01703d2009a000c0070006083c0009195002a010a007c005004a0782006c017000e003402d800302de3914010801d03fa003c01b80f502a60474049400f83ea017c02d400d8006391400e800500121c8c00b801527ee01cc0f4853324c602cc2d64009801205c40bb801112fa0034007801d005600142d58013003206540fe811d02a5006601580090b56004c039800f003a001439193f48023001c007801d005600242d580050e4605cc01e816e801b001c007801d005600242d580050e46003403b809902e605bc08885d300a5003e01581ef001e00fc0048177001a05c400783af0056000c033853b006600446d78bd2801f001c015800300ce192400c8005001216ac0b9820f156a3caa004c023000e0024002872303de17bc98f8533003a00ac107816f0baa1afc7cc400d801e0034004c1ef005600242f5400f800e045c00381ef001a03b41cb825b0e46003c01793f9000e23a444d84d30c92000c0b7806700d23ab2007c00701da003c00b802b003d) (ReplayFast.packedGroup 0 0x56001c00b81e9000a000ca2680110a66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32616 : (runProg 6 (evenMask 217) (s32616,get4 s32616 0) p32616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h42 h58 h60 h62 h64 h78 h87 h96 h106 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32616 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3530,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z5080,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1600 u87 87) u96 96),Z6474,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7509 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3739,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z5453,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u4 Z1831 4),Z6666,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),(R Z7693 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4114 u15 15) u62 62),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R Z5837 u62 62),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1986,Z6910,Z1986,Z1986⟩,⟨(R u121 Z2931 121),(R (R Z7837 u110 110) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4614 u62 62),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1394,(R Z6218 u110 110),Z1394,Z1394⟩,⟨Z2213,(R Z7144 u64 64),Z2213,Z2213⟩,(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z901,(R Z5146 u62 62),Z901,Z901⟩,⟨(R (R u32 Z1629 32) u64 64),Z6510,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2610,(R Z7587 u64 64),Z2610,Z2610⟩⟩,⟨⟨(R u65 Z219 65),Z3783,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1102,Z5526,Z1102,Z1102⟩,⟨Z1871,Z6716,Z1871,Z1871⟩,⟨(R u53 Z2763 53),(R Z7719 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4187,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1310 u58 58),Z5990,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R Z2029 u111 111),(R Z6981 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z641,Z4705,Z641,Z641⟩,⟨Z1447,Z6298,Z1447,Z1447⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z7256 u64 64),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3633,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z958,Z5332,Z958,Z958⟩,⟨Z1744,Z6546,Z1744,Z1744⟩,⟨Z2661,Z7644,Z2661,Z2661⟩⟩,⟨⟨(R Z303 u15 15),Z3833,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1124,(R Z5579 u62 62),Z1124,Z1124⟩,⟨(R u117 Z1914 117),(R Z6805 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 (R u23 Z2821 23) 53),Z7757,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨Z532,Z4310,Z532,Z532⟩,⟨Z1334,Z6078,Z1334,Z1334⟩,⟨(R u120 (R u112 Z2076 112) 120),Z7022,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,(R u121 Z3041 121)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4943 u15 15),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1497,Z6361,Z1497,Z1497⟩,⟨Z2321,Z7401,Z2321,Z2321⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3689,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z990 4),(R Z5388 u62 62),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1790,Z6606,Z1790,Z1790⟩,⟨(R u120 Z2705 120),Z7671,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u4 Z351 4),Z3875,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1182,Z5719,Z1182,Z1182⟩,⟨Z1951,(R Z6859 u110 110),Z1951,Z1951⟩,⟨(R u120 Z2904 120),(R Z7802 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4413 u62 62),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1368,Z6150,Z1368,Z1368⟩,⟨(R u42 Z2149 42),Z7084,(R u42 Z2149 42),(R u42 Z2149 42)⟩,Z3206⟩,⟨⟨Z758,(R Z5003 u15 15),Z758,Z758⟩,⟨(R u78 Z1546 78),Z6426,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u112 Z2498 112),(R Z7457 u110 110),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z864,Z5087,Z864,Z864⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z6482 u111 111),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R Z2581 u58 58),(R Z7519 u111 111),(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u1 Z176 1),Z3750,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1059 117),Z5475,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1837 4),Z6682,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2743 117),(R Z7702 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4128,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R Z5868 u62 62),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2001,Z6934,Z2001,Z2001⟩,⟨(R u121 Z2936 121),(R Z7842 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4641 u62 62),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z6242,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨Z2223,Z7191,Z2223,Z2223⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z911,Z5171,Z911,Z911⟩,⟨(R u1 Z1663 1),(R Z6522 u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2621,(R Z7604 u64 64),Z2621,Z2621⟩⟩,⟨⟨(R Z250 u14 14),Z3789,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1108,Z5534,Z1108,Z1108⟩,⟨(R u53 Z1881 53),(R Z6728 u111 111),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7726 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R Z490 u106 106),Z4260,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1316,Z6006,Z1316,Z1316⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6989 u111 111),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u78 Z681 78),(R Z4730 u62 62),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1459,Z6310,Z1459,Z1459⟩,⟨(R u112 Z2273 112),(R (R Z7287 u110 110) u111 111),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3642,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z968 u87 87),Z5339,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z1762 u106 106),(R Z6557 u111 111),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2666,(R Z7648 u110 110),Z2666,Z2666⟩⟩,⟨⟨Z329,Z3840,Z329,Z329⟩,⟨Z1128,Z5657,Z1128,Z1128⟩,⟨Z1926,(R Z6826 u111 111),Z1926,Z1926⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7764 u110 110),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z541,(R Z4363 u62 62),Z541,Z541⟩,⟨Z1338,(R Z6100 u64 64),Z1338,Z1338⟩,⟨(R u57 Z2095 57),(R Z7028 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩,⟨⟨Z734,(R Z4960 u15 15),Z734,Z734⟩,⟨(R u32 Z1501 32),Z6374,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2346 u110 110),Z7423,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3420⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3696,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1006 68),(R Z5406 u62 62),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1802,Z6622,Z1802,Z1802⟩,⟨(R u53 Z2724 53),(R Z7677 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3883,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u120 Z1221 120),(R Z5741 u62 62),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1963,Z6869,Z1963,Z1963⟩,⟨(R u120 Z2908 120),(R (R Z7814 u64 64) u110 110),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u68 Z580 68),Z4420,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1374,(R Z6166 u64 64),Z1374,Z1374⟩,⟨(R (R u42 Z2159 42) u58 58),(R Z7117 u64 64),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,Z3211⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z5021 u15 15),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z6442,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u112 (R (R Z2502 u110 110) u111 111) 112),Z7466,(R u112 (R (R Z2502 u110 110) u111 111) 112),(R u112 (R (R Z2502 u110 110) u111 111) 112)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z5103,Z882,Z882⟩,⟨(R u32 Z1611 32),(R Z6491 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2598,(R Z7530 u64 64),Z2598,Z2598⟩⟩,⟨⟨(R u1 Z193 1),Z3756,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1076,(R Z5486 u62 62),Z1076,Z1076⟩,⟨(R u68 Z1853 68),(R (R Z6692 u110 110) u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),(R Z7709 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4166,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,Z5962,Z1288,Z1288⟩,⟨Z2009,Z6948,Z2009,Z2009⟩,⟨(R u121 Z2941 121),(R (R (R Z7850 u64 64) u110 110) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4674,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1422,Z6258,Z1422,Z1422⟩,⟨Z2235,(R Z7234 u110 110),Z2235,Z2235⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z916,Z5186,Z916,Z916⟩,⟨(R u65 Z1694 65),(R Z6531 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,(R (R Z7629 u64 64) u110 110),Z2639,Z2639⟩⟩,⟨⟨(R u78 Z262 78),Z3801,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1115,Z5554,Z1115,Z1115⟩,⟨(R u53 Z1891 53),Z6743,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2787 117),(R (R Z7731 u64 64) u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z517,Z4283,Z517,Z517⟩,⟨Z1325,Z6022,Z1325,Z1325⟩,⟨(R u112 Z2061 112),(R Z7005 u110 110),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u78 Z689 78),(R Z4913 u15 15),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1471,Z6326,Z1471,Z1471⟩,⟨Z2299,Z7333,Z2299,Z2299⟩,Z3376⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3649,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z976 4),Z5357,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1768,(R Z6566 u64 64),Z1768,Z1768⟩,⟨(R u60 Z2680 60),(R Z7656 u110 110),(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨Z334,Z3859,Z334,Z334⟩,⟨(R u23 Z1136 23),(R Z5678 u62 62),(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨Z1935,Z6834,Z1935,Z1935⟩,⟨(R u120 Z2893 120),(R Z7768 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u4 Z548 4),Z4376,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1344,Z6114,Z1344,Z1344⟩,⟨(R u121 Z2125 121),(R (R Z7035 u64 64) u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z742,(R Z4973 u15 15),Z742,Z742⟩,⟨Z1531,Z6394,Z1531,Z1531⟩,⟨Z2412,(R Z7433 u64 64),Z2412,Z2412⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3712,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1013 68),(R Z5417 u62 62),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1815,Z6634,Z1815,Z1815⟩,⟨(R u53 Z2729 53),(R (R Z7682 u110 110) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3954,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1239 57),Z5802,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1973,(R Z6873 u64 64),Z1973,Z1973⟩,⟨(R u57 Z2919 57),(R Z7822 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4506 u62 62),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1381,Z6182,Z1381,Z1381⟩,⟨Z2194,(R Z7124 u110 110),Z2194,Z2194⟩,(R Z3235 u64 64)⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z5034 u15 15) u62 62),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u32 (R u23 Z1562 23) 32),Z6451,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z7480 u111 111),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z892,Z5114,Z892,Z892⟩,⟨(R u32 Z1618 32),Z6497,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2606,Z7568,Z2606,Z2606⟩⟩,⟨⟨(R u65 Z208 65),Z3776,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1093,(R Z5501 u62 62),Z1093,Z1093⟩,⟨(R u68 Z1860 68),(R Z6702 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),Z7713,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z436,(R Z4182 u62 62),Z436,Z436⟩,⟨Z1300,Z5978,Z1300,Z1300⟩,⟨(R Z2025 u111 111),(R Z6967 u110 110),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u121 Z2945 121)⟩,⟨⟨Z637,(R Z4688 u62 62),Z637,Z637⟩,⟨(R (R Z1443 u96 96) u124 124),Z6274,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2239,Z7241,Z2239,Z2239⟩,Z3337⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3620,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u23 Z935 23),Z5321,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1712,Z6538,Z1712,Z1712⟩,⟨Z2648,Z7638,Z2648,Z2648⟩⟩,⟨⟨(R u78 Z274 78),Z3808,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1119,Z5565,Z1119,Z1119⟩,⟨(R u117 Z1907 117),(R Z6761 u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2817 53),(R Z7744 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z525,(R Z4305 u62 62),Z525,Z525⟩,⟨Z1329,Z6054,Z1329,Z1329⟩,⟨(R u112 Z2067 112),(R Z7015 u64 64),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z699 78),(R Z4937 u15 15),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1478,Z6342,Z1478,Z1478⟩,⟨Z2316,(R Z7350 u111 111),Z2316,Z2316⟩,Z3384⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3675,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u4 Z984 4),Z5365,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1782,Z6578,Z1782,Z1782⟩,⟨Z2696,(R Z7663 u110 110),Z2696,Z2696⟩⟩,⟨⟨(R u4 Z341 4),Z3863,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u23 Z1151 23),Z5693,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1942,(R Z6838 u64 64),Z1942,Z1942⟩,⟨(R u120 Z2900 120),(R Z7783 u110 110),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z557 4),Z4392,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1363,Z6129,Z1363,Z1363⟩,⟨(R u42 Z2137 42),Z7068,(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z753 u111 111),(R Z4993 u15 15),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u78 Z1536 78),Z6410,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z7441 u111 111),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3443⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3733,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1023,Z5430,Z1023,Z1023⟩,⟨(R u4 Z1822 4),(R Z6650 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),(R Z7687 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4089 u15 15),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1253 57),Z5823,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1977,(R Z6879 u110 110),Z1977,Z1977⟩,⟨(R u57 Z2927 57),(R (R Z7829 u64 64) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z599,(R Z4548 u62 62),Z599,Z599⟩,⟨Z1389,Z6202,Z1389,Z1389⟩,⟨Z2206,Z7132,Z2206,Z2206⟩,(R Z3260 u111 111)⟩,⟨⟨(R u1 Z819 1),(R Z5046 u15 15),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u23 Z1571 23),Z6458,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7487 u64 64) u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z5082,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z6477 u110 110),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2560,(R Z7511 u64 64),Z2560,Z2560⟩⟩,⟨⟨(R u68 Z173 68),Z3741,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1041 53),Z5456,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1833 4),(R Z6670 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),(R Z7694 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4115 u15 15) u62 62),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R Z5855 u62 62),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1995,(R Z6914 u111 111),Z1995,Z1995⟩,⟨(R u121 Z2932 121),(R Z7838 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4615 u62 62),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1395 32),(R Z6222 u111 111),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2215,Z7158,Z2215,Z2215⟩,(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,Z5147,Z903,Z903⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z6517 u110 110),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2611,Z7595,Z2611,Z2611⟩⟩,⟨⟨Z225,Z3784,Z225,Z225⟩,⟨Z1103,Z5527,Z1103,Z1103⟩,⟨(R u53 Z1874 53),Z6719,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7720 u111 111),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u78 Z467 78),Z4188,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1311 u58 58),Z5994,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2030,Z6982,Z2030,Z2030⟩,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z651,Z4706,Z651,Z651⟩,⟨Z1450,Z6302,Z1450,Z1450⟩,⟨(R u60 Z2250 60),(R Z7261 u110 110),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3353⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3635,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z964 u87 87),Z5334,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1750,Z6549,Z1750,Z1750⟩,⟨Z2662,Z7645,Z2662,Z2662⟩⟩,⟨⟨Z316,Z3835,Z316,Z316⟩,⟨Z1125,Z5580,Z1125,Z1125⟩,⟨(R u117 Z1917 117),Z6807,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z7758 u64 64),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨Z535,Z4312,Z535,Z535⟩,⟨Z1335,Z6082,Z1335,Z1335⟩,⟨Z2083,(R Z7024 u111 111),Z2083,Z2083⟩,(R u60 Z3060 60)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4944 u15 15),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1498,Z6362,Z1498,Z1498⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7410 u64 64),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3690,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z999 68),Z5391,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1791,Z6610,Z1791,Z1791⟩,⟨(R Z2716 u124 124),(R Z7672 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z352 4),Z3880,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R Z5723 u62 62),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z1954,(R Z6862 u64 64),Z1954,Z1954⟩,⟨(R u120 Z2905 120),(R Z7807 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4414 u62 62),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1370,(R Z6154 u110 110),Z1370,Z1370⟩,⟨(R u42 Z2151 42),(R Z7091 u110 110),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R Z3207 u110 110)⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5004 u15 15),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R Z1548 u96 96),Z6430,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 Z2499 112),(R Z7460 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z873,Z5096,Z873,Z873⟩,⟨(R u32 Z1607 32),Z6486,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2582 u58 58),(R Z7521 u64 64),(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u1 Z180 1),Z3752,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1067 117),(R Z5479 u62 62),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1838 4),(R Z6685 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),(R Z7704 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4134,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),Z5914,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2003,Z6935,Z2003,Z2003⟩,⟨(R u121 Z2937 121),(R (R Z7845 u64 64) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4643 u62 62),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z6246,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2224,Z7204,Z2224,Z2224⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z913,(R Z5181 u62 62),Z913,Z913⟩,⟨Z1680,Z6526,Z1680,Z1680⟩,⟨Z2623,(R Z7611 u64 64),Z2623,Z2623⟩⟩,⟨⟨Z251,Z3797,Z251,Z251⟩,⟨Z1110,Z5536,Z1110,Z1110⟩,⟨(R u53 Z1883 53),Z6729,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2784 117),(R (R Z7727 u110 110) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z493,Z4266,Z493,Z493⟩,⟨Z1317,Z6010,Z1317,Z1317⟩,⟨(R (R Z2056 u48 48) u56 56),Z6990,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u78 Z683 78),(R Z4731 u62 62),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1464,Z6314,Z1464,Z1464⟩,⟨(R u112 Z2275 112),(R (R Z7289 u64 64) u110 110),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3372⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3644,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z969 u87 87),Z5352,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1763 u106 106),Z6561,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u60 Z2668 60),(R Z7649 u111 111),(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R Z330 u87 87),Z3841,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u23 Z1132 23),Z5658,(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z1928,(R Z6828 u64 64),Z1928,Z1928⟩,⟨(R u117 Z2843 117),(R (R Z7765 u64 64) u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z543,(R Z4364 u62 62),Z543,Z543⟩,⟨Z1339,Z6102,Z1339,Z1339⟩,⟨(R u57 Z2100 57),(R Z7030 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩,⟨⟨Z736,(R (R Z4964 u15 15) u62 62),Z736,Z736⟩,⟨(R u32 Z1502 32),Z6378,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2347 u111 111),Z7424,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3707,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1008 68),Z5407,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1808,(R Z6626 u64 64),Z1808,Z1808⟩,⟨(R u53 Z2725 53),(R Z7678 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3884,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u120 Z1224 120),(R Z5745 u62 62),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1966,(R Z6870 u110 110),Z1966,Z1966⟩,⟨(R u120 Z2909 120),(R (R Z7816 u64 64) u111 111),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u68 Z581 68),Z4480,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1375,Z6170,Z1375,Z1375⟩,⟨(R (R u42 Z2160 42) u58 58),Z7120,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u112 Z791 112),(R Z5023 u15 15),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u32 Z1557 32),(R Z6446 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R Z7471 u111 111),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3568,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z885,Z5107,Z885,Z885⟩,⟨(R u32 Z1612 32),(R Z6492 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2600,(R Z7551 u64 64),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z202 65),Z3757,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1087,Z5494,Z1087,Z1087⟩,⟨(R u68 Z1854 68),(R Z6694 u110 110),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),Z7710,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4169,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1291,Z5966,Z1291,Z1291⟩,⟨Z2010,(R Z6958 u64 64),Z2010,Z2010⟩,⟨(R u121 Z2942 121),(R (R Z7851 u64 64) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4685 u62 62),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1423,Z6262,Z1423,Z1423⟩,⟨(R Z2236 u111 111),(R Z7235 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3327⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3616,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,(R Z5192 u62 62),Z917,Z917⟩,⟨(R u65 Z1698 65),Z6533,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z7633,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z263 78),Z3803,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1116,(R Z5557 u62 62),Z1116,Z1116⟩,⟨(R u117 Z1900 117),(R Z6744 u110 110),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2788 117),(R Z7737 u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z518 u15 15),Z4284,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1326,(R Z6026 u64 64),Z1326,Z1326⟩,⟨(R u120 (R u112 Z2064 112) 120),(R Z7008 u64 64),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z690 78),(R Z4915 u15 15),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1472,Z6330,Z1472,Z1472⟩,⟨Z2302,Z7334,Z2302,Z2302⟩,Z3378⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3651,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z978 4),Z5358,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1771,(R Z6567 u64 64),Z1771,Z1771⟩,⟨(R u60 Z2681 60),Z7658,(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R u4 Z335 4),Z3860,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u23 Z1137 23),Z5679,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z1937,(R Z6835 u110 110),Z1937,Z1937⟩,⟨(R u120 Z2894 120),(R Z7772 u110 110),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u4 Z551 4),Z4380,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1349,Z6118,Z1349,Z1349⟩,⟨(R u121 Z2126 121),(R Z7036 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z743,(R Z4974 u15 15),Z743,Z743⟩,⟨(R u78 Z1532 78),(R Z6398 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2413,Z7434,Z2413,Z2413⟩,Z3428⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3713,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1015 68),Z5425,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1816,(R Z6638 u110 110),Z1816,Z1816⟩,⟨(R u53 Z2731 53),(R Z7683 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4058 u15 15),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R Z5805 u62 62),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1974 u110 110),(R Z6875 u111 111),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2920 57),(R Z7824 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4508 u62 62),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1384,Z6186,Z1384,Z1384⟩,⟨Z2195,Z7126,Z2195,Z2195⟩,Z3237⟩,⟨⟨Z811,(R Z5035 u15 15),Z811,Z811⟩,⟨(R u23 Z1564 23),Z6453,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7483 u110 110) u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z5129,Z895,Z895⟩,⟨(R u32 Z1620 32),Z6498,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2607,(R Z7574 u110 110),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z212 65),Z3778,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1097,Z5502,Z1097,Z1097⟩,⟨(R u68 Z1862 68),(R (R Z6705 u64 64) u111 111),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,(R Z7715 u111 111),Z2753,Z2753⟩⟩,⟨⟨Z440,(R Z4183 u62 62),Z440,Z440⟩,⟨Z1302,Z5982,Z1302,Z1302⟩,⟨Z2026,(R Z6970 u64 64),Z2026,Z2026⟩,(R u121 Z2977 121)⟩,⟨⟨Z638,(R Z4701 u62 62),Z638,Z638⟩,⟨(R Z1444 u124 124),(R Z6278 u110 110),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2240 u111 111),Z7243,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3339⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3621,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z941,(R Z5325 u62 62),Z941,Z941⟩,⟨(R u42 Z1720 42),Z6541,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2649,(R Z7639 u110 110),Z2649,Z2649⟩⟩,⟨⟨Z277,Z3809,Z277,Z277⟩,⟨Z1121,Z5572,Z1121,Z1121⟩,⟨(R u117 Z1909 117),Z6781,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2818 53),(R Z7745 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z526,(R Z4306 u62 62),Z526,Z526⟩,⟨Z1330,Z6061,Z1330,Z1330⟩,⟨(R u120 (R u112 Z2070 112) 120),Z7017,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,(R u121 Z3038 121)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4938 u15 15),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1487,(R Z6346 u64 64),Z1487,Z1487⟩,⟨Z2318,(R Z7352 u64 64),Z2318,Z2318⟩,Z3385⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3677,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z986 4),Z5367,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1787,(R Z6588 u110 110),Z1787,Z1787⟩,⟨(R u120 Z2698 120),(R Z7664 u111 111),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u4 Z345 4),Z3864,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u23 Z1153 23),(R Z5696 u62 62),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1945,(R Z6845 u111 111),Z1945,Z1945⟩,⟨(R u120 Z2901 120),(R (R Z7791 u110 110) u111 111),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z560 4),Z4398,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1364,Z6138,Z1364,Z1364⟩,⟨(R u42 Z2140 42),Z7071,(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z754 u111 111),(R Z4994 u15 15),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u78 Z1543 78),Z6414,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z7443 u64 64),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3445⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3735,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z5445,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u4 Z1825 4),Z6654,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),Z7688,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z384,(R Z4091 u15 15),Z384,Z384⟩,⟨(R u57 Z1254 57),(R Z5826 u62 62),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1982,(R (R Z6880 u64 64) u110 110),Z1982,Z1982⟩,⟨(R u57 Z2928 57),(R (R Z7831 u64 64) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z618,Z4599,Z618,Z618⟩,⟨Z1390,Z6206,Z1390,Z1390⟩,⟨Z2207,(R Z7133 u110 110),Z2207,Z2207⟩,(R Z3261 u111 111)⟩,⟨⟨(R u1 Z825 1),(R (R Z5049 u15 15) u62 62),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1591,Z6462,Z1591,Z1591⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7500 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3534,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z5083,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1602 u96 96),(R Z6478 u110 110),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2573,Z7514,Z2573,Z2573⟩⟩,⟨⟨(R u68 Z174 68),Z3743,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1056 117),Z5458,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1834 4),(R Z6674 u110 110),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),(R Z7696 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4116 u15 15) u62 62),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1271 121),Z5856,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1998,(R Z6916 u64 64),Z1998,Z1998⟩,⟨(R u121 Z2933 121),(R (R Z7839 u64 64) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4616 u62 62),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1396,Z6226,Z1396,Z1396⟩,⟨Z2217,Z7161,Z2217,Z2217⟩,(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z905,(R Z5163 u62 62),Z905,Z905⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z6518 u110 110),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2613,(R Z7596 u64 64),Z2613,Z2613⟩⟩,⟨⟨Z228,Z3786,Z228,Z228⟩,⟨Z1104,(R Z5530 u62 62),Z1104,Z1104⟩,⟨(R u53 Z1877 53),Z6720,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7723 u110 110),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u78 Z472 78),Z4254,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1312 u58 58),Z5998,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2052 u48 48),Z6985,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u78 Z679 78),Z4708,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1453,Z6306,Z1453,Z1453⟩,⟨(R u60 (R u42 Z2256 42) 60),(R Z7275 u111 111),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,Z3355⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3639,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z966 u87 87),Z5335,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1760 u106 106),(R Z6553 u110 110),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2663,Z7646,Z2663,Z2663⟩⟩,⟨⟨Z322,Z3837,Z322,Z322⟩,⟨Z1126,(R Z5586 u62 62),Z1126,Z1126⟩,⟨Z1919,Z6812,Z1919,Z1919⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7759 u110 110),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z538,(R Z4361 u62 62),Z538,Z538⟩,⟨Z1336,(R Z6086 u110 110),Z1336,Z1336⟩,⟨(R u57 (R u42 Z2086 42) 57),Z7025,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u60 Z3061 60)⟩,⟨⟨Z732,(R (R Z4950 u15 15) u62 62),Z732,Z732⟩,⟨Z1499,Z6366,Z1499,Z1499⟩,⟨(R (R Z2344 u110 110) u111 111),Z7412,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3691,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1002 68),(R Z5395 u62 62),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1796,(R Z6614 u110 110),Z1796,Z1796⟩,⟨(R u53 Z2721 53),(R Z7674 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3881,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 (R u23 Z1187 23) 32),Z5727,(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z1957,Z6863,Z1957,Z1957⟩,⟨(R u120 Z2906 120),(R (R Z7812 u110 110) u111 111),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4415 u62 62),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1372,(R Z6158 u111 111),Z1372,Z1372⟩,⟨(R u42 Z2154 42),Z7093,(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u78 Z785 78),(R (R Z5010 u15 15) u62 62),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1553,(R Z6434 u110 110),Z1553,Z1553⟩,⟨(R u112 Z2500 112),Z7461,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3563,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z875,(R Z5100 u62 62),Z875,Z875⟩,⟨(R u32 Z1608 32),(R Z6489 u64 64),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2584 u58 58),(R Z7527 u110 110),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u1 Z181 1),Z3753,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u117 Z1069 117),Z5482,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1848 68),(R Z6686 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),Z7707,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4156,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z5954,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2004,(R Z6943 u111 111),Z2004,Z2004⟩,⟨(R u121 Z2938 121),(R (R Z7847 u64 64) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4644 u62 62),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z6250,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨Z2225,Z7205,Z2225,Z2225⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z914,Z5182,Z914,Z914⟩,⟨(R u65 Z1689 65),(R Z6529 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R Z7624 u111 111),Z2634,Z2634⟩⟩,⟨⟨(R Z253 u14 14),Z3799,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1113,Z5537,Z1113,Z1113⟩,⟨(R u53 Z1885 53),(R Z6730 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2785 117),(R (R Z7729 u64 64) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z514 u15 15),Z4280,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1320,(R Z6014 u110 110),Z1320,Z1320⟩,⟨(R u112 Z2058 112),(R Z6991 u64 64),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u78 Z684 78),(R Z4732 u62 62),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1469,Z6318,Z1469,Z1469⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7291 u64 64) u111 111),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3645,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z970,Z5354,Z970,Z970⟩,⟨(R Z1764 u106 106),Z6562,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u60 Z2674 60),Z7650,(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨(R Z332 u87 87),Z3854,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u23 Z1134 23),(R Z5661 u62 62),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z1931,Z6831,Z1931,Z1931⟩,⟨(R u117 Z2844 117),(R Z7766 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z544,Z4366,Z544,Z544⟩,⟨Z1340,Z6106,Z1340,Z1340⟩,⟨(R u121 Z2121 121),(R (R Z7033 u64 64) u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩,⟨⟨Z737,(R Z4965 u15 15),Z737,Z737⟩,⟨Z1505,(R Z6386 u110 110),Z1505,Z1505⟩,⟨(R u42 Z2353 42),(R Z7430 u110 110),(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3708,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1010 68),(R Z5410 u62 62),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1813,(R Z6627 u64 64),Z1813,Z1813⟩,⟨(R u53 Z2726 53),(R Z7679 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3885,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5752 u62 62),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z1971 u110 110),(R Z6871 u111 111),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 Z2910 120),(R Z7817 u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u68 Z583 68),Z4493,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1376,Z6174,Z1376,Z1376⟩,⟨(R (R u42 Z2161 42) u58 58),Z7122,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u112 Z793 112),(R (R Z5027 u15 15) u62 62),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u32 (R u23 Z1558 23) 32),Z6449,(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R u112 (R (R Z2504 u110 110) u111 111) 112),Z7472,(R u112 (R (R Z2504 u110 110) u111 111) 112),(R u112 (R (R Z2504 u110 110) u111 111) 112)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3569,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z887,Z5109,Z887,Z887⟩,⟨(R u32 Z1614 32),Z6493,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2601,(R (R Z7563 u64 64) u110 110),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z206 65),Z3763,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1088,(R Z5497 u62 62),Z1088,Z1088⟩,⟨(R u68 Z1857 68),(R (R Z6697 u64 64) u110 110),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2750 117),(R Z7711 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4170,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1296,Z5970,Z1296,Z1296⟩,⟨Z2013,Z6960,Z2013,Z2013⟩,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z634 78),(R Z4686 u62 62),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1441 u96 96),Z6266,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2237 u111 111),(R Z7237 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3331⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3617,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u23 Z922 23),Z5316,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u65 Z1700 65),Z6534,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z7634,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z268 78),Z3805,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1117,Z5561,Z1117,Z1117⟩,⟨(R u117 Z1903 117),Z6746,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2789 117),(R Z7740 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z519 u15 15),Z4290,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1327,Z6030,Z1327,Z1327⟩,⟨(R u112 Z2065 112),Z7009,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z692 78),(R (R Z4919 u15 15) u62 62),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1473,(R Z6334 u110 110),Z1473,Z1473⟩,⟨Z2304,(R Z7339 u110 110),Z2304,Z2304⟩,Z3380⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3671,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z980 4),(R Z5361 u62 62),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1777,(R Z6568 u64 64),Z1777,Z1777⟩,⟨(R Z2689 u56 56),(R Z7659 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u4 Z339 4),Z3861,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u23 Z1146 23),Z5681,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z1938,(R Z6836 u111 111),Z1938,Z1938⟩,⟨(R u120 Z2895 120),(R Z7775 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u4 Z554 4),Z4386,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1352,Z6122,Z1352,Z1352⟩,⟨(R u121 Z2128 121),Z7038,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z745,(R (R Z4977 u15 15) u62 62),Z745,Z745⟩,⟨Z1533,Z6406,Z1533,Z1533⟩,⟨Z2415,Z7437,Z2415,Z2415⟩,Z3430⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3715,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1016 68),Z5426,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1817,(R Z6642 u111 111),Z1817,Z1817⟩,⟨(R u53 Z2732 53),(R (R Z7684 u64 64) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4080 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1248 57),(R Z5809 u62 62),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1975 u110 110),Z6876,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2921 57),(R (R Z7827 u110 110) u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4524,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1386,Z6190,Z1386,Z1386⟩,⟨Z2196,(R Z7127 u64 64),Z2196,Z2196⟩,Z3255⟩,⟨⟨(R u1 Z814 1),(R Z5042 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1566,Z6454,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7484 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z897,(R Z5136 u62 62),Z897,Z897⟩,⟨(R u32 Z1623 32),Z6502,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2608,(R Z7577 u64 64),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z213 65),Z3780,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1098,(R Z5508 u62 62),Z1098,Z1098⟩,⟨(R u68 Z1863 68),(R (R Z6706 u64 64) u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),(R Z7717 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4184 u62 62),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1305,Z5986,Z1305,Z1305⟩,⟨(R Z2027 u111 111),Z6972,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u121 Z2979 121)⟩,⟨⟨Z639,(R Z4703 u62 62),Z639,Z639⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z6282 u111 111),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2241 u111 111),(R Z7245 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3341⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3629,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z945,Z5326,Z945,Z945⟩,⟨(R u42 Z1729 42),Z6542,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2659,(R Z7640 u111 111),Z2659,Z2659⟩⟩,⟨⟨Z281,Z3823,Z281,Z281⟩,⟨Z1122,(R Z5575 u62 62),Z1122,Z1122⟩,⟨(R u117 Z1911 117),Z6782,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7747 u64 64),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨Z529,(R Z4307 u62 62),Z529,Z529⟩,⟨Z1331,Z6066,Z1331,Z1331⟩,⟨(R u112 Z2071 112),Z7020,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u121 Z3039 121)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4940 u15 15),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1495,Z6350,Z1495,Z1495⟩,⟨Z2319,(R Z7361 u64 64),Z2319,Z2319⟩,Z3386⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3680,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z987 4),(R Z5371 u62 62),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1788,Z6594,Z1788,Z1788⟩,⟨(R u120 Z2699 120),Z7665,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3866,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u23 Z1154 23),(R Z5700 u62 62),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1947,(R Z6847 u64 64),Z1947,Z1947⟩,⟨(R u120 Z2902 120),(R (R Z7793 u64 64) u110 110),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u4 Z561 4),Z4402,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1366,Z6142,Z1366,Z1366⟩,⟨(R u42 Z2143 42),Z7072,(R u42 Z2143 42),(R u42 Z2143 42)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z755 u111 111),(R (R Z5000 u15 15) u62 62),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1544,Z6418,Z1544,Z1544⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z7450 u111 111),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3446⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3737,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1030 53),Z5448,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1827 4),(R Z6658 u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),Z7689,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z387,(R Z4092 u15 15),Z387,Z387⟩,⟨Z1256,Z5827,Z1256,Z1256⟩,⟨Z1984,Z6895,Z1984,Z1984⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z7834 u111 111),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨Z619,Z4600,Z619,Z619⟩,⟨Z1391,Z6210,Z1391,Z1391⟩,⟨Z2210,(R Z7136 u64 64),Z2210,Z2210⟩,(R Z3263 u111 111)⟩,⟨⟨(R u65 Z840 65),(R (R Z5056 u15 15) u62 62),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1595,Z6466,Z1595,Z1595⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7501,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3536,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z859,(R Z5086 u62 62),Z859,Z859⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z6480 u110 110),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2576,(R Z7518 u110 110),Z2576,Z2576⟩⟩,⟨⟨Z175,Z3749,Z175,Z175⟩,⟨(R u117 Z1058 117),(R Z5462 u62 62),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1836 4),(R Z6678 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),(R Z7701 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4126,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),(R Z5862 u62 62),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2000,(R Z6931 u64 64),Z2000,Z2000⟩,⟨(R u121 Z2934 121),(R (R Z7841 u64 64) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4629,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u60 Z1398 60),Z6234,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2219,(R (R Z7171 u64 64) u111 111),Z2219,Z2219⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z908,(R Z5170 u62 62),Z908,Z908⟩,⟨Z1659,(R Z6521 u111 111),Z1659,Z1659⟩,⟨Z2619,(R Z7601 u110 110),Z2619,Z2619⟩⟩,⟨⟨(R Z249 u14 14),Z3787,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1105,Z5531,Z1105,Z1105⟩,⟨(R u53 Z1879 53),Z6726,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7724 u111 111),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u78 Z478 78),Z4258,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1313 u58 58),Z6002,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R Z2053 u56 56),Z6986,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u78 Z680 78),(R Z4729 u62 62),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1455,Z6309,Z1455,Z1455⟩,⟨(R u60 (R u42 Z2258 42) 60),(R Z7280 u111 111),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3641,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z967,(R Z5338 u62 62),Z967,Z967⟩,⟨Z1761,(R Z6554 u110 110),Z1761,Z1761⟩,⟨Z2665,Z7647,Z2665,Z2665⟩⟩,⟨⟨(R Z328 u87 87),Z3839,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1127,Z5655,Z1127,Z1127⟩,⟨Z1924,Z6819,Z1924,Z1924⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7762 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z540,(R Z4362 u62 62),Z540,Z540⟩,⟨Z1337,(R Z6098 u64 64),Z1337,Z1337⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z7026 u64 64),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u60 Z3072 60)⟩,⟨⟨Z733,(R Z4951 u15 15),Z733,Z733⟩,⟨Z1500,Z6370,Z1500,Z1500⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7422 u64 64),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3418⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3692,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),Z5396,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1799,(R Z6618 u111 111),Z1799,Z1799⟩,⟨(R u53 Z2722 53),(R Z7675 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3882,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R Z5730 u62 62),(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z1962,Z6864,Z1962,Z1962⟩,⟨(R u120 Z2907 120),(R Z7813 u110 110),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4416 u62 62),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1373,Z6162,Z1373,Z1373⟩,⟨(R (R u42 Z2157 42) u58 58),Z7108,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u78 Z786 78),(R Z5011 u15 15),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u32 Z1554 32),(R Z6438 u111 111),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 (R (R Z2501 u110 110) u111 111) 112),(R Z7464 u110 110),(R u112 (R (R Z2501 u110 110) u111 111) 112),(R u112 (R (R Z2501 u110 110) u111 111) 112)⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3564,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z879,Z5101,Z879,Z879⟩,⟨(R u32 Z1609 32),(R Z6490 u64 64),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2585 u58 58),(R Z7528 u111 111),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u1 Z186 1),Z3754,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1070 u87 87),Z5483,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u68 Z1851 68),(R (R Z6690 u110 110) u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),(R Z7708 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4160,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z5958,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2007,(R Z6945 u64 64),Z2007,Z2007⟩,⟨(R u121 Z2939 121),(R (R Z7849 u110 110) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4673,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z6253,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2230,Z7228,Z2230,Z2230⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,(R Z5185 u62 62),Z915,Z915⟩,⟨(R u65 Z1692 65),(R Z6530 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R (R Z7627 u110 110) u111 111),Z2635,Z2635⟩⟩,⟨⟨(R Z254 u14 14),Z3800,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1114,(R Z5540 u62 62),Z1114,Z1114⟩,⟨(R u53 Z1888 53),Z6737,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2786 117),(R Z7730 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z515 u15 15),Z4281,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1322,(R Z6018 u111 111),Z1322,Z1322⟩,⟨(R u120 Z2059 120),(R Z7000 u64 64),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u78 Z686 78),(R Z4905 u15 15),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1470,Z6322,Z1470,Z1470⟩,⟨Z2295,Z7332,Z2295,Z2295⟩,Z3375⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3647,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z973 4),Z5355,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,(R Z6565 u64 64),Z1765,Z1765⟩,⟨(R u60 Z2675 60),(R Z7651 u64 64),(R u60 Z2675 60),(R u60 Z2675 60)⟩⟩,⟨⟨(R Z333 u87 87),Z3858,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u23 Z1135 23),Z5675,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z1933,Z6832,Z1933,Z1933⟩,⟨(R u117 Z2846 117),(R (R Z7767 u64 64) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z546,Z4368,Z546,Z546⟩,⟨Z1341,Z6110,Z1341,Z1341⟩,⟨(R u121 Z2123 121),(R Z7034 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩,⟨⟨Z739,(R Z4967 u15 15),Z739,Z739⟩,⟨(R u32 Z1511 32),(R Z6390 u111 111),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R (R Z2372 u14 14) u48 48) u62 62),(R Z7431 u111 111),(R (R (R Z2372 u14 14) u48 48) u62 62),(R (R (R Z2372 u14 14) u48 48) u62 62)⟩,Z3425⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3710,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1012 68),Z5411,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1814,Z6630,Z1814,Z1814⟩,⟨(R u53 Z2728 53),(R Z7681 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3886,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1235,(R Z5794 u62 62),Z1235,Z1235⟩,⟨(R Z1972 u110 110),Z6872,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u120 Z2911 120),Z7818,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u68 Z586 68),Z4496,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1377,Z6178,Z1377,Z1377⟩,⟨Z2189,Z7123,Z2189,Z2189⟩,(R Z3234 u64 64)⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z5028 u15 15),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u32 Z1560 32),Z6450,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z7476 u111 111),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z888,(R Z5113 u62 62),Z888,Z888⟩,⟨(R u32 Z1617 32),Z6494,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2602,(R Z7566 u64 64),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z207 65),Z3775,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1090,Z5498,Z1090,Z1090⟩,⟨(R u68 Z1859 68),(R (R Z6698 u64 64) u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),Z7712,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4181 u62 62),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1299,Z5974,Z1299,Z1299⟩,⟨(R Z2024 u111 111),Z6964,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z635 78),(R Z4687 u62 62),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6270,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2238 u111 111),Z7238,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3335⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3619,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z926,Z5319,Z926,Z926⟩,⟨Z1706,Z6537,Z1706,Z1706⟩,⟨Z2647,Z7635,Z2647,Z2647⟩⟩,⟨⟨(R u78 Z269 78),Z3806,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1118,(R Z5564 u62 62),Z1118,Z1118⟩,⟨(R u117 Z1905 117),Z6753,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2806,Z7743,Z2806,Z2806⟩⟩,⟨⟨Z522,Z4293,Z522,Z522⟩,⟨Z1328,Z6042,Z1328,Z1328⟩,⟨(R u120 Z2066 120),Z7014,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z695 78),(R Z4920 u15 15),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1476,(R Z6338 u111 111),Z1476,Z1476⟩,⟨Z2310,(R Z7342 u64 64),Z2310,Z2310⟩,Z3382⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3674,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u4 Z982 4),Z5362,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1779,Z6570,Z1779,Z1779⟩,⟨(R u120 Z2693 120),Z7661,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u4 Z340 4),Z3862,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u23 Z1150 23),(R Z5685 u62 62),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1939,Z6837,Z1939,Z1939⟩,⟨(R u120 Z2899 120),(R Z7778 u110 110),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u4 Z555 4),Z4388,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1358,Z6126,Z1358,Z1358⟩,⟨(R Z2131 u106 106),Z7042,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z748,(R Z4978 u15 15),Z748,Z748⟩,⟨(R u78 Z1534 78),Z6409,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2418,(R Z7440 u110 110),Z2418,Z2418⟩,Z3441⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3719,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1018,(R Z5429 u62 62),Z1018,Z1018⟩,⟨Z1818,Z6646,Z1818,Z1818⟩,⟨(R u53 Z2734 53),(R (R Z7686 u64 64) u111 111),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4088 u15 15),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1251 57),(R Z5816 u62 62),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z1976 u110 110),(R (R Z6878 u110 110) u111 111),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2922 57),(R Z7828 u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4546 u62 62),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1387,Z6193,Z1387,Z1387⟩,⟨Z2198,Z7129,Z2198,Z2198⟩,(R Z3258 u111 111)⟩,⟨⟨(R u1 Z817 1),(R (R Z5045 u15 15) u62 62),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u23 Z1568 23),Z6456,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7485 u64 64) u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,Z5137,Z899,Z899⟩,⟨(R (R u32 Z1628 32) u64 64),Z6506,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2609,Z7586,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z214 65),Z3782,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1100,Z5523,Z1100,Z1100⟩,⟨(R u68 Z1864 68),(R Z6710 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),Z7718,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u42 Z456 42),Z4186,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1309,Z5989,Z1309,Z1309⟩,⟨(R Z2028 u111 111),(R Z6978 u110 110),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 Z2981 121)⟩,⟨⟨Z640,(R Z4704 u62 62),Z640,Z640⟩,⟨(R (R Z1446 u96 96) u124 124),Z6294,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2242,(R Z7247 u64 64),Z2242,Z2242⟩,Z3351⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3632,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z952,Z5328,Z952,Z952⟩,⟨Z1735,Z6545,Z1735,Z1735⟩,⟨Z2660,(R Z7642 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u23 Z291 23),Z3830,(R u23 Z291 23),(R u23 Z291 23)⟩,⟨Z1123,Z5576,Z1123,Z1123⟩,⟨(R u117 Z1913 117),(R Z6803 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2820 53),(R Z7753 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z531,(R Z4308 u62 62),Z531,Z531⟩,⟨Z1332,Z6070,Z1332,Z1332⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z7021 u64 64),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,(R u121 Z3040 121)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4941 u15 15),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1496,Z6358,Z1496,Z1496⟩,⟨Z2320,Z7400,Z2320,Z2320⟩,Z3390⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3684,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z989 4),Z5372,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1789,Z6602,Z1789,Z1789⟩,⟨(R u120 Z2704 120),(R Z7666 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u4 Z347 4),Z3868,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u23 Z1155 23),(R Z5707 u62 62),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1949,(R Z6852 u110 110),Z1949,Z1949⟩,⟨(R u120 Z2903 120),Z7801,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u4 Z563 4),Z4404,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1367,Z6146,Z1367,Z1367⟩,⟨(R u42 Z2147 42),(R Z7079 u111 111),(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R Z3205 u110 110)⟩,⟨⟨(R Z756 u111 111),(R Z5001 u15 15),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u78 Z1545 78),Z6422,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u112 Z2497 112),(R Z7452 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3738,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1032 53),(R Z5452 u62 62),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),(R Z6662 u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z7690,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4113 u15 15) u62 62),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R Z5830 u62 62),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1985,(R Z6900 u64 64),Z1985,Z1985⟩,⟨(R u121 Z2930 121),Z7835,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4613 u62 62),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1393,Z6214,Z1393,Z1393⟩,⟨Z2212,(R Z7141 u110 110),Z2212,Z2212⟩,(R u120 Z3292 120)⟩,⟨⟨(R u65 Z843 65),Z5076,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1598,Z6470,Z1598,Z1598⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7502,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3527⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32616 ok32616)
