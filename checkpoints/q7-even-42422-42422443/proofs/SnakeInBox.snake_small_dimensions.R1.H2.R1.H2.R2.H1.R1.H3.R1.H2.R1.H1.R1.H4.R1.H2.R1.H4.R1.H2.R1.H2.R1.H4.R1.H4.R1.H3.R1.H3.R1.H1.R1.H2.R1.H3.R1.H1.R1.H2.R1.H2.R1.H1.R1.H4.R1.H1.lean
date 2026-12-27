import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s34918 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 119852807667717) (lf 846773491130138672) (lf 286725)) (node (lf 1368103) (lf 7822257251347178405932) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 14227865684) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114783959) (lf 999907978323214348) (lf 17114783959) (lf 17114783959))) (node (node (lf 122891) (lf 810734797835190300) (lf 122060556255302) (lf 122891)) (node (lf 34637904994343) (lf 116559910174766) (lf 34637904994343) (lf 34637904994343)) (node (lf 134704738771141) (lf 1022405086275698708) (lf 134704738771141) (lf 134704738771141)) (node (lf 3211543) (lf 5903633724897170210836) (lf 3211543) (lf 3211543))) (node (node (lf 14161207443) (lf 116553870327836) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930791) (lf 9372080995515052818484) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510733455565) (lf 124806381420592) (lf 121510733455565) (lf 121510733455565)) (node (lf 3457357) (lf 6789140491931134230550) (lf 3457357) (lf 3457357))) (node (node (lf 2214830101) (lf 1144001175226859550) (lf 2214830101) (lf 2214830101)) (node (lf 1515697) (lf 963872581281824826) (lf 1515697) (lf 1515697)) (node (lf 8389500973) (lf 6051198665889813790732) (lf 8389500973) (lf 8389500973)) (node (lf 3539327) (lf 7969840204539308245024) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1204359) (lf 1135009369605242938) (lf 990910677089189936) (lf 1204359)) (node (lf 12416524453) (lf 9371900847131911159852) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898083468) (lf 14630518874) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1711436586065690684) (lf 999880490666328078) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 112711552868493) (lf 918828887084204060) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071952929991475342) (lf 98961281433652) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12618104419557713788998) (lf 1022407285433204758) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3260709) (lf 6493992585651732906004) (lf 3260709) (lf 3260709))) (node (node (lf 954862087049461892) (lf 14362001436) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228341803) (lf 6443089974) (lf 4228341803) (lf 4228341803)) (node (lf 139652943757470) (lf 124809335210040) (lf 139652943757470) (lf 139652943757470)) (node (lf 3277145) (lf 990893083158052886) (lf 3277145) (lf 3277145))) (node (node (lf 34636831121423) (lf 86867861684254) (lf 34636831121423) (lf 34636831121423)) (node (lf 1459212463857246212) (lf 954875276826361932) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 139654017630382) (lf 7674521151578461880332) (lf 139654017630382) (lf 139654017630382)) (node (lf 139646903238684) (lf 122060555943968) (lf 139646903238684) (lf 139646903238684)))) (node (node (node (lf 1351813) (lf 116554675683333) (lf 990906279579484216) (lf 1351813)) (node (lf 6862972516324592599178) (lf 6862999539014284247086) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912656949392) (lf 1022395190134030348) (lf 114912656949392) (lf 114912656949392)) (node (lf 1148555360443678942) (lf 990879888481452046) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 783705509597364358) (lf 98962489376796) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170899) (lf 9298077846437966217268) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 1022420480244023328) (lf 135804116066455) (lf 135804116066455)) (node (lf 3424565) (lf 990888684977258516) (lf 3424565) (lf 3424565))) (node (node (lf 963857191877664902) (lf 1144052852273938460) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 68723570810925) (lf 119853210615862) (lf 68723570810925) (lf 68723570810925)) (node (lf 1108012517094375590) (lf 15235514430) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457387) (lf 999913476552523798) (lf 3457387) (lf 3457387))) (node (node (lf 53328528793629) (lf 119857371365406) (lf 53328528793629) (lf 53328528793629)) (node (lf 127008023044291) (lf 15436709964) (lf 127008023044291) (lf 127008023044291)) (node (lf 2007267) (lf 7969732107153134878732) (lf 2007267) (lf 2007267)) (node (lf 1144001175697211422) (lf 120957285416996) (lf 1144001175697211422) (lf 1144001175697211422)))) (node (node (node (lf 1253511) (lf 14630469639) (lf 990910677894496316) (lf 1253511)) (node (lf 130304007577765) (lf 837765194645454894) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569875) (lf 124809469067276) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 7674692289463813898254) (lf 3195149) (lf 3195149))) (node (node (lf 11879456911) (lf 918836583665713180) (lf 11879456911) (lf 11879456911)) (node (lf 103915996995749) (lf 963869282746941492) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441764505) (lf 1022425978070679588) (lf 119311441764505) (lf 119311441764505)) (node (lf 3350935) (lf 999907978860085268) (lf 3350935) (lf 3350935))) (node (node (lf 14563877015) (lf 6862999530218191224862) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705583) (lf 112162668904506) (lf 69823216705583) (lf 69823216705583)) (node (lf 1941707) (lf 124809335406672) (lf 1941707) (lf 1941707)) (node (lf 3449251) (lf 6936768493214165762080) (lf 3449251) (lf 3449251))) (node (node (lf 12013854883) (lf 6862999537914772619308) (lf 12013854883) (lf 12013854883)) (node (lf 6107553867) (lf 786510) (lf 6107553867) (lf 6107553867)) (node (lf 958549) (lf 7231952416195958210572) (lf 958549) (lf 958549)) (node (lf 837765192095219719) (lf 7674692302657953431590) (lf 837765192095219719) (lf 837765192095219719))))) (node (node (node (node (lf 286727) (lf 139646903238710) (lf 7969840213335401267248) (lf 286727)) (node (lf 1324087980348203014) (lf 9297996777246626889772) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 130306960662733) (lf 138552693194836) (lf 130306960662733) (lf 130306960662733)) (node (lf 1024123) (lf 990910674673270796) (lf 1024123) (lf 1024123))) (node (node (lf 11476787339) (lf 86866653331484) (lf 122060556402776) (lf 11476787339)) (node (lf 34637770711055) (lf 963865984212058158) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510330671253) (lf 846758100450377748) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326231) (lf 7674521155976508391444) (lf 3326231) (lf 3326231))) (node (node (lf 46731190509587) (lf 639004) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855654) (lf 102261024309302) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510666338508) (lf 1022435874480783408) (lf 121510666338508) (lf 121510666338508)) (node (lf 3490127) (lf 6936723451720333836310) (lf 3490127) (lf 3490127))) (node (node (lf 4093878293) (lf 7896044219945569435678) (lf 4093878293) (lf 4093878293)) (node (lf 1597507) (lf 981886979791339578) (lf 1597507) (lf 1597507)) (node (lf 15906480301) (lf 6936642381429482881036) (lf 15906480301) (lf 15906480301)) (node (lf 3624108039) (lf 972865486348337184) (lf 3624108039) (lf 3624108039)))) (node (node (node (lf 1335435) (lf 112159246368844) (lf 7674692312553558081592) (lf 1335435)) (node (lf 3154485291) (lf 981879283209945132) (lf 3154485291) (lf 3154485291)) (node (lf 12322920481182758518798) (lf 15436824666) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16980484317) (lf 675618013592076302) (lf 16980484317) (lf 16980484317))) (node (node (lf 918828891648401540) (lf 11543085084) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702701) (lf 12080037940) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748119) (lf 1022420479572934678) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227943) (lf 7674584206371291693076) (lf 3227943) (lf 3227943))) (node (node (lf 84022336846697872777953286) (lf 14630469660) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 137451571470514) (lf 139646433083446) (lf 137451571470514) (lf 137451571470514)) (node (lf 193520556703776) (lf 1022424880169648188) (lf 193520556703776) (lf 193520556703776)) (node (lf 3391835) (lf 7969840199041750106134) (lf 3391835) (lf 3391835))) (node (node (lf 34636696838159) (lf 1144001175227056158) (lf 34636696838159) (lf 34636696838159)) (node (lf 117111747322053) (lf 13690847308) (lf 117111747322053) (lf 117111747322053)) (node (lf 958563) (lf 6125039685380314759180) (lf 958563) (lf 958563)) (node (lf 810734803405406238) (lf 7969786163542802956324) (lf 810734803405406238) (lf 810734803405406238)))) (node (node (node (lf 188423) (lf 1135023663256404052) (lf 122060556140600) (lf 188423)) (node (lf 26941055082509) (lf 9297969756748374245422) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 1022407284762116108) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 7305658328797149446158) (lf 3195139) (lf 3195139))) (node (node (lf 1140973581) (lf 1144013269854748700) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 981883680853704756) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 1022431475360464928) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178809) (lf 7674674278363839266836) (lf 3178809) (lf 3178809))) (node (node (lf 2214797335) (lf 94568603549726) (lf 2214797335) (lf 2214797335)) (node (lf 12685107373) (lf 786486) (lf 12685107373) (lf 12685107373)) (node (lf 893003) (lf 1022435875822960708) (lf 893003) (lf 893003)) (node (lf 3457393) (lf 6493992592248802672672) (lf 3457393) (lf 3457393))) (node (node (lf 10625473221738958618640) (lf 10603986974) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1035945575462789254) (lf 14227767374) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2023651) (lf 7969741114352389636108) (lf 2023651) (lf 2023651)) (node (lf 94566925910060) (lf 999907979933827108) (lf 94566925910060) (lf 94566925910060)))) (node (node (node (lf 1253509) (lf 1089632) (lf 120959567183934) (lf 1253509)) (node (lf 103915460010125) (lf 9371783754641110941742) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544308436063486623812) (lf 1022407284896333838) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3162383) (lf 936826793187852302) (lf 3162383) (lf 3162383))) (node (node (lf 14026940557) (lf 981886979388424220) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447573) (lf 9371909858729212428340) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311374549144) (lf 124809469263908) (lf 119311374549144) (lf 119311374549144)) (node (lf 3227973) (lf 990910675210141716) (lf 3227973) (lf 3227973))) (node (node (lf 12416458905) (lf 1035926880945340446) (lf 12416458905) (lf 12416458905)) (node (lf 69823216672799) (lf 981886979388588090) (lf 69823216672799) (lf 69823216672799)) (node (lf 1958091) (lf 122060287008856) (lf 1958091) (lf 1958091)) (node (lf 3375485) (lf 7969786161343779700768) (lf 3375485) (lf 3375485))) (node (node (lf 10773132750418740527108) (lf 810742497369554988) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13758980235) (lf 1884238) (lf 13758980235) (lf 13758980235)) (node (lf 7852433461) (lf 999900281741705228) (lf 7852433461) (lf 7852433461)) (node (lf 1144009971319816199) (lf 936839987327385638) (lf 1144009971319816199) (lf 1144009971319816199))))) (node (node (node (node (lf 548875) (lf 954865384510095418) (lf 120958090723376) (lf 548875)) (node (lf 8486285992611741450374) (lf 9298077842039919706156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121509793800333) (lf 119861129461846) (lf 121509793800333) (lf 121509793800333)) (node (lf 2072827) (lf 6051198666989325418510) (lf 2072827) (lf 2072827))) (node (node (lf 42333143965709) (lf 86867861291036) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403519221903) (lf 11677728814) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117540287063797563540) (lf 1022425976996937748) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3277083) (lf 6789122476433113088020) (lf 3277083) (lf 3277083))) (node (node (lf 83418980732527781374738436) (lf 963886874261880860) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825655861) (lf 112155421147190) (lf 3825655861) (lf 3825655861)) (node (lf 140202699612375) (lf 846777891659677752) (lf 140202699612375) (lf 140202699612375)) (node (lf 3391829) (lf 6789194535126662774806) (lf 3391829) (lf 3391829))) (node (node (lf 33537319477261) (lf 9297996769550045495326) (lf 33537319477261) (lf 33537319477261)) (node (lf 14161584323) (lf 12483035194) (lf 14161584323) (lf 14161584323)) (node (lf 909391) (lf 7969660049559096819724) (lf 909391) (lf 909391)) (node (lf 116553869918215) (lf 990899680899006496) (lf 116553869918215) (lf 116553869918215)))) (node (node (node (lf 1597603) (lf 117656804573262) (lf 936849882932035640) (lf 1597603)) (node (lf 11611234467) (lf 11543511084) (lf 11611234467) (lf 11611234467)) (node (lf 6510223439) (lf 1884256) (lf 6510223439) (lf 6510223439)) (node (lf 2089087) (lf 990874390923231246) (lf 2089087) (lf 2089087))) (node (node (lf 81604190059559036492267526) (lf 11677319196) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 797232803100295312) (lf 8043618184630142189620) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441649815) (lf 1022435872735952918) (lf 119311441649815) (lf 119311441649815)) (node (lf 3457327) (lf 747678906165018644) (lf 3457327) (lf 3457327))) (node (node (lf 84023517546408279781031942) (lf 786460) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548349) (lf 14227767350) (lf 1548349) (lf 1548349)) (node (lf 811043) (lf 1022435875286089788) (lf 811043) (lf 811043)) (node (lf 3318163) (lf 972859988790198294) (lf 3318163) (lf 3318163))) (node (node (lf 122606218043535) (lf 116558836432926) (lf 122606218043535) (lf 122606218043535)) (node (lf 954875284410613892) (lf 9371900864724097204300) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 974931) (lf 720652910354235404) (lf 974931) (lf 974931)) (node (lf 837756401169678366) (lf 7674674287159932289060) (lf 837756401169678366) (lf 837756401169678366)))) (node (node (node (lf 1237127) (lf 14362386518) (lf 122058407657532) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 95662746550318) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430150867) (lf 1022420478901846028) (lf 14430150867) (lf 14430150867)) (node (lf 3514795) (lf 792711603903922190) (lf 3514795) (lf 3514795))) (node (node (lf 2214731789) (lf 116553870131228) (lf 2214731789) (lf 2214731789)) (node (lf 31339638464533) (lf 1135006070466002996) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348821) (lf 138003474546720) (lf 53332287348821) (lf 53332287348821)) (node (lf 3359035) (lf 7305757411287486660628) (lf 3359035) (lf 3359035))) (node (node (lf 3825410069) (lf 783713200205316126) (lf 3825410069) (lf 3825410069)) (node (lf 16980091061) (lf 1884214) (lf 16980091061) (lf 16980091061)) (node (lf 909355) (lf 1022431477910601798) (lf 909355) (lf 909355)) (node (lf 3391859) (lf 7674584212968361459744) (lf 3391859) (lf 3391859))) (node (node (lf 10805829785) (lf 15436333086) (lf 10805829785) (lf 10805829785)) (node (lf 14564270279) (lf 981902372551442510) (lf 14564270279) (lf 14564270279)) (node (lf 2056403) (lf 6936768482219049484300) (lf 2056403) (lf 2056403)) (node (lf 11543814188) (lf 999917875538624548) (lf 11543814188) (lf 11543814188)))) (node (node (node (lf 1384593) (lf 1884293) (lf 120960775290942) (lf 1384593)) (node (lf 6936768500368374268044) (lf 9371864819434403758126) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311307530437) (lf 1022420479036063758) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326223) (lf 990899679691046926) (lf 3326223) (lf 3326223))) (node (node (lf 1204243) (lf 1144016568389681180) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 9371927873127721943092) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610379350227) (lf 1022425978204897318) (lf 122610379350227) (lf 122610379350227)) (node (lf 3162439) (lf 6493974572352735019030) (lf 3162439) (lf 3162439))) (node (node (lf 6107160605) (lf 86866653528094) (lf 6107160605) (lf 6107160605)) (node (lf 11732696719070564040734) (lf 1144016568389845050) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 2056395) (lf 15235530972) (lf 2056395) (lf 2056395)) (node (lf 3473789) (lf 828750296527601696) (lf 3473789) (lf 3473789))) (node (node (lf 99517145063587) (lf 837764092583657516) (lf 99517145063587) (lf 99517145063587)) (node (lf 1679437) (lf 8043744303011894837332) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 7969840193544191967244) (lf 2023543) (lf 2023543)) (node (lf 12080685108) (lf 999907980068044838) (lf 12080685108) (lf 12080685108))))) (node (node (node (node (lf 1138821) (lf 102263507648570) (lf 999907980739133488) (lf 1138821)) (node (lf 11342766245) (lf 1135001672419491884) (lf 11342766245) (lf 11342766245)) (node (lf 8117504253868195217548) (lf 1144031961552781398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2072701) (lf 6936642382528994508814) (lf 2072701) (lf 2072701))) (node (node (lf 81000834017446539126980612) (lf 1144001175226662940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071953480082866342) (lf 139649654702126) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9003002018649834291348) (lf 124809334915092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3277089) (lf 7674566191972782178324) (lf 3277089) (lf 3277089))) (node (node (lf 117110136316053) (lf 1135023662652096540) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716906541208) (lf 1144026463994478646) (lf 101716906541208) (lf 101716906541208)) (node (lf 139652943790294) (lf 1022425979412856888) (lf 139652943790294) (lf 139652943790294)) (node (lf 3424599) (lf 7674638250666331865110) (lf 3424599) (lf 3424599))) (node (node (lf 2214846479) (lf 9298077834343338311710) (lf 2214846479) (lf 2214846479)) (node (lf 1613893) (lf 15436562490) (lf 1613893) (lf 1613893)) (node (lf 7449731119) (lf 6124994649384040972300) (lf 7449731119) (lf 7449731119)) (node (lf 1089564) (lf 990906277968871456) (lf 1089564) (lf 1089564)))) (node (node (node (lf 303109) (lf 15436144718) (lf 999906881764360248) (lf 303109)) (node (lf 12550791339) (lf 138550008840236) (lf 12550791339) (lf 12550791339)) (node (lf 6510223377) (lf 1144052852273938528) (lf 6510223377) (lf 6510223377)) (node (lf 1720444884832075838) (lf 6936696425724523053070) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 96217938927759) (lf 837768490630152220) (lf 96217938927759) (lf 96217938927759)) (node (lf 3959873587) (lf 918833285265195060) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 1022407286104293408) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260721) (lf 792714902438805524) (lf 3260721) (lf 3260721))) (node (node (lf 118208171532435) (lf 1884188) (lf 118208171532435) (lf 118208171532435)) (node (lf 33539064438813) (lf 117654187327542) (lf 33539064438813) (lf 33539064438813)) (node (lf 131407143297191) (lf 124808529051710) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473761) (lf 7674737329858134196246) (lf 3473761) (lf 3473761))) (node (node (lf 122056529404046) (lf 963857188119035934) (lf 122056529404046) (lf 122056529404046)) (node (lf 1468220762757849094) (lf 119860458373196) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 679987) (lf 999887087601975308) (lf 679987) (lf 679987)) (node (lf 10603446279) (lf 7969840206738331500580) (lf 10603446279) (lf 10603446279)))) (node (node (node (lf 204807) (lf 1135024762768031830) (lf 999907981544439868) (lf 204807)) (node (lf 95119232770189) (lf 11677384750) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698602707) (lf 1022431474018287628) (lf 14698602707) (lf 14698602707)) (node (lf 3227913) (lf 999895883829346318) (lf 3227913) (lf 3227913))) (node (node (lf 5436088337) (lf 442396) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025196665124454420) (lf 116560312827956) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287332377) (lf 1022418281489170468) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162431) (lf 999902481301864468) (lf 3162431) (lf 3162431))) (node (node (lf 5973155865) (lf 1035923582410407966) (lf 5973155865) (lf 5973155865)) (node (lf 34638576148527) (lf 918836583800078394) (lf 34638576148527) (lf 34638576148527)) (node (lf 109412288176133264657432618) (lf 138003609075782) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3252619) (lf 7969741125347505913888) (lf 3252619) (lf 3252619))) (node (node (lf 11208532131) (lf 783720896786710572) (lf 11208532131) (lf 11208532131)) (node (lf 972891882211819716) (lf 1144031961552699470) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1728691) (lf 990888684440387596) (lf 1728691) (lf 1728691)) (node (lf 1144008872278605868) (lf 999895885439959078) (lf 1144008872278605868) (lf 1144008872278605868)))) (node (node (node (lf 1646761) (lf 17046757502) (lf 999917877686108228) (lf 1646761)) (node (lf 8707709974640019669132) (lf 1144009971320078382) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117112149942421) (lf 1022435872199081998) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277077) (lf 999913476015652878) (lf 3277077) (lf 3277077))) (node (node (lf 10134659219) (lf 13690830876) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 1144013269855109172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1126021967399051474) (lf 124809469280294) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3293511) (lf 7674566193072293806102) (lf 3293511) (lf 3293511))) (node (node (lf 6107389983) (lf 86867861487646) (lf 6107389983) (lf 6107389983)) (node (lf 12685025441) (lf 116560715481146) (lf 12685025441) (lf 12685025441)) (node (lf 1024109) (lf 6936615359831718608908) (lf 1024109) (lf 1024109)) (node (lf 3408255) (lf 999900283083882528) (lf 3408255) (lf 3408255))) (node (node (lf 774711505958748292) (lf 1135001672419295276) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12249124496039062568972) (lf 9371909876321398472788) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523800663) (lf 972854491232059404) (lf 8523800663) (lf 8523800663)) (node (lf 102258474139655) (lf 122060555993126) (lf 102258474139655) (lf 102258474139655)))))) (node (node (node (node (node (lf 548869) (lf 119855693643830) (lf 7231970450385677025328) (lf 548869)) (node (lf 10846928735012479320070) (lf 8043618180232095678508) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121509793849485) (lf 126458065059924) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577781975) (lf 7969930265536739541004) (lf 16577781975) (lf 16577781975))) (node (node (lf 9597722763) (lf 86865042718748) (lf 990910679236673616) (lf 9597722763)) (node (lf 26941189316623) (lf 1035944474205388846) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311307415701) (lf 1022407285298987028) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227927) (lf 6789077440436839301140) (lf 3227927) (lf 3227927))) (node (node (lf 945853788350218387) (lf 117653516173340) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 34638441930775) (lf 918836583665713206) (lf 34638441930775) (lf 34638441930775)) (node (lf 139103053766869) (lf 1022424879364341808) (lf 139103053766869) (lf 139103053766869)) (node (lf 3359055) (lf 6936714444521079078934) (lf 3359055) (lf 3359055))) (node (node (lf 2214830093) (lf 7527109338470707314718) (lf 2214830093) (lf 2214830093)) (node (lf 1515681) (lf 117660227125306) (lf 1515681) (lf 1515681)) (node (lf 7315497005) (lf 6124985642184786214924) (lf 7315497005) (lf 7315497005)) (node (lf 94566925828124) (lf 990895282852429856) (lf 94566925828124) (lf 94566925828124)))) (node (node (node (lf 1335431) (lf 1135009369739460666) (lf 999917876343930928) (lf 1335431)) (node (lf 12416589993) (lf 963864884700430380) (lf 12416589993) (lf 12416589993)) (node (lf 44535523106831) (lf 126458467713114) (lf 44535523106831) (lf 44535523106831)) (node (lf 14020088513050675347516) (lf 5903633721598635327502) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 774698310208405636) (lf 94563234840604) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 954862082686631988) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713788950) (lf 1022408384944848918) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3309861) (lf 6936714443421567451156) (lf 3309861) (lf 3309861))) (node (node (lf 954862087250813060) (lf 126458199195676) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 94905178124558541550665770) (lf 639030) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287299617) (lf 120958628094008) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293529) (lf 999900282412793878) (lf 3293529) (lf 3293529))) (node (node (lf 2080563215) (lf 10603839518) (lf 2080563215) (lf 2080563215)) (node (lf 112713432342723) (lf 963882476215320652) (lf 112713432342723) (lf 112713432342723)) (node (lf 663601) (lf 7969669056758351577100) (lf 663601) (lf 663601)) (node (lf 139646432673799) (lf 6789194542823244169252) (lf 139646432673799) (lf 139646432673799)))) (node (node (node (lf 1613957) (lf 116554675683335) (lf 999913478834225208) (lf 1613957)) (node (lf 1417261) (lf 7822230230848925761582) (lf 1417261) (lf 1417261)) (node (lf 14027423888) (lf 1022398488668962828) (lf 14027423888) (lf 14027423888)) (node (lf 2089213) (lf 999887087736193038) (lf 2089213) (lf 2089213))) (node (node (lf 783713206245908614) (lf 12080021532) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12550824099) (lf 9371864822732938641460) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571270) (lf 124805307678752) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3522869) (lf 999895884231999508) (lf 3522869) (lf 3522869))) (node (node (lf 963857191810515078) (lf 6641602572536254922782) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 68723570810909) (lf 14630469686) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870067985174806694) (lf 16846143550) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3285391) (lf 990910675344359446) (lf 3285391) (lf 3285391))) (node (node (lf 53328528793617) (lf 1035947771666579486) (lf 53328528793617) (lf 53328528793617)) (node (lf 963880284776317062) (lf 139651667968076) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2007251) (lf 990882087370522636) (lf 2007251) (lf 2007251)) (node (lf 1144001175831429150) (lf 122056797044772) (lf 1144001175831429150) (lf 1144001175831429150)))) (node (node (node (lf 1384583) (lf 14630838362) (lf 999917877149237308) (lf 1384583)) (node (lf 103915728511117) (lf 102266258800686) (lf 103915728511117) (lf 103915728511117)) (node (lf 1744981) (lf 1022398488803180558) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 7969840194643703595022) (lf 3244301) (lf 3244301))) (node (node (lf 14026940559) (lf 102259816349724) (lf 14026940559) (lf 14026940559)) (node (lf 103915996995733) (lf 117659824472116) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311374647496) (lf 1022431475628900388) (lf 119311374647496) (lf 119311374647496)) (node (lf 3547567) (lf 7969930269934786052116) (lf 3547567) (lf 3547567))) (node (node (lf 10805780629) (lf 810734799580200990) (lf 10805780629) (lf 10805780629)) (node (lf 69823216705567) (lf 9371864826031473524794) (lf 69823216705567) (lf 69823216705567)) (node (lf 1941675) (lf 124809469624400) (lf 1941675) (lf 1941675)) (node (lf 3539321) (lf 792721499508572192) (lf 3539321) (lf 3539321))) (node (node (lf 12013887651) (lf 810742496161595436) (lf 12013887651) (lf 12013887651)) (node (lf 6107521091) (lf 15435825230) (lf 6107521091) (lf 6107521091)) (node (lf 958517) (lf 7674674273965792755724) (lf 958517) (lf 958517)) (node (lf 95666571952174) (lf 7969840207837843128358) (lf 95666571952174) (lf 95666571952174))))) (node (node (node (node (lf 548871) (lf 139646432886791) (lf 990895283926171696) (lf 548871)) (node (lf 127005338443943) (lf 9371783753541599313964) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510062301325) (lf 139652204838996) (lf 121510062301325) (lf 121510062301325)) (node (lf 1040507) (lf 999917873928011788) (lf 1040507) (lf 1040507))) (node (node (lf 13624270987) (lf 954849988058529820) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 981880382721572910) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206549) (lf 1022420479438716948) (lf 134705007206549) (lf 134705007206549)) (node (lf 3162395) (lf 6051252713483388846100) (lf 3162395) (lf 3162395))) (node (node (lf 29139004497941) (lf 15435677724) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 12482723894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297944788) (lf 124809335144496) (lf 138553297944788) (lf 138553297944788)) (node (lf 3244369) (lf 7305658333195195957270) (lf 3244369) (lf 3244369))) (node (node (lf 4093878285) (lf 8043618172535514284062) (lf 4093878285) (lf 4093878285)) (node (lf 4765294659) (lf 119859250413626) (lf 4765294659) (lf 4765294659)) (node (lf 138554371571884) (lf 666609714825691148) (lf 138554371571884) (lf 138554371571884)) (node (lf 8926117916) (lf 120957016981536) (lf 8926117916) (lf 8926117916)))) (node (node (node (lf 1597579) (lf 963882479503720524) (lf 7969840217733447778360) (lf 1597579)) (node (lf 3959791659) (lf 119858310889516) (lf 3959791659) (lf 3959791659)) (node (lf 1712209) (lf 138553095848026) (lf 1712209) (lf 1712209)) (node (lf 16980484285) (lf 7305586271203111387150) (lf 16980484285) (lf 16980484285))) (node (node (lf 1171471) (lf 1135001672419213340) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 1144013269854765108) (lf 11879702697) (lf 11879702697)) (node (lf 122610110881991) (lf 1022424877619511318) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260711) (lf 990882087907393556) (lf 3260711) (lf 3260711))) (node (node (lf 84023517438318590189256710) (lf 126458467663900) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 137451571470506) (lf 963886874261880886) (lf 137451571470506) (lf 137451571470506)) (node (lf 1585320401054597152) (lf 1022425979681292348) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3440987) (lf 990895282181341206) (lf 3440987) (lf 3440987))) (node (node (lf 88521357582479) (lf 7896161313535881281566) (lf 88521357582479) (lf 88521357582479)) (node (lf 7822338331541218279556) (lf 126457528041548) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 958547) (lf 6493974566855176880140) (lf 958547) (lf 958547)) (node (lf 86865042718725) (lf 990888686051000356) (lf 86865042718725) (lf 86865042718725)))) (node (node (node (lf 319495) (lf 1144030862511161428) (lf 936852081955291196) (lf 319495)) (node (lf 33538393350157) (lf 9371756733043346669614) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839167571) (lf 1022408384273760268) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 990883187016384526) (lf 3227907) (lf 3227907))) (node (node (lf 2214731791) (lf 102258474139676) (lf 2214731791) (lf 2214731791)) (node (lf 31339638579221) (lf 98962489589812) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061472918) (lf 972865487086747680) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211577) (lf 7969822183543728963604) (lf 3211577) (lf 3211577))) (node (node (lf 3825410071) (lf 9297933719155262193694) (lf 3825410071) (lf 3825410071)) (node (lf 16980091067) (lf 15435825206) (lf 16980091067) (lf 16980091067)) (node (lf 892971) (lf 124809335308356) (lf 892971) (lf 892971)) (node (lf 3482023) (lf 6789140497428692369440) (lf 3482023) (lf 3482023))) (node (node (lf 87046200935750735069642768) (lf 126454441181214) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1035945575395639430) (lf 126458064961614) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2023635) (lf 990883186882166796) (lf 2023635) (lf 2023635)) (node (lf 94567060127788) (lf 990906278237306916) (lf 94567060127788) (lf 94567060127788)))) (node (node (node (lf 1384581) (lf 1106016) (lf 122059078811710) (lf 1384581)) (node (lf 130304812884133) (lf 918829986730311726) (lf 130304812884133) (lf 130304812884133)) (node (lf 12544308436063486623764) (lf 1022408384407977998) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3211535) (lf 972855590743687182) (lf 3211535) (lf 3211535))) (node (node (lf 11879587985) (lf 102261024309276) (lf 11879587985) (lf 11879587985)) (node (lf 101716973625493) (lf 981883681256456244) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311240331416) (lf 1022413883576811558) (lf 119311240331416) (lf 119311240331416)) (node (lf 3260741) (lf 999917874464882708) (lf 3260741) (lf 3260741))) (node (node (lf 14563942553) (lf 9297969747952281223198) (lf 14563942553) (lf 14563942553)) (node (lf 69823216607263) (lf 102261024473146) (lf 69823216607263) (lf 69823216607263)) (node (lf 1958059) (lf 124809469689944) (lf 1958059) (lf 1958059)) (node (lf 3391869) (lf 990888685782564896) (lf 3391869) (lf 3391869))) (node (node (lf 1315075282931302404) (lf 98967589650476) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14698504387) (lf 16912449614) (lf 14698504387) (lf 14698504387)) (node (lf 16980549845) (lf 846753699920838668) (lf 16980549845) (lf 16980549845)) (node (lf 1144009971924451374) (lf 120957419634726) (lf 1144009971924451374) (lf 1144009971924451374))))) (node (node (node (node (lf 286739) (lf 963872583899070522) (lf 122057602351152) (lf 286739)) (node (lf 1035920284480454790) (lf 9371864818334892130348) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886822541) (lf 14362083414) (lf 130305886822541) (lf 130305886822541)) (node (lf 2089211) (lf 6124985643284297842702) (lf 2089211) (lf 2089211))) (node (node (lf 42334217805837) (lf 10603446300) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 126455514923054) (lf 96218744414351) (lf 96218744414351)) (node (lf 9003002018649834406036) (lf 1022431474555158548) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178785) (lf 6936696429023057936404) (lf 3178785) (lf 3178785))) (node (node (lf 83418980840614172431630340) (lf 116554675683356) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655833) (lf 981896874993221686) (lf 3825655833) (lf 3825655833)) (node (lf 122610245099679) (lf 1022420481854636088) (lf 122610245099679) (lf 122610245099679)) (node (lf 3424597) (lf 6936768487716607623190) (lf 3424597) (lf 3424597))) (node (node (lf 33537050976269) (lf 9371783745845017919518) (lf 33537050976269) (lf 33537050976269)) (node (lf 13624729795) (lf 126456320229434) (lf 13624729795) (lf 13624729795)) (node (lf 909359) (lf 990873291277369356) (lf 909359) (lf 909359)) (node (lf 119855693643804) (lf 990900780410650656) (lf 119855693643804) (lf 119855693643804)))) (node (node (node (lf 7158066364012550996100) (lf 638981) (lf 120958627594296) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 1135001672419639340) (lf 12550774955) (lf 12550774955)) (node (lf 5436465169) (lf 16912449632) (lf 5436465169) (lf 5436465169)) (node (lf 1720444884832141422) (lf 999881590177972238) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 81605370651179753903570950) (lf 1135002771930857500) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1466419) (lf 837768493180338228) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 124809334931478) (lf 135804250415255) (lf 135804250415255)) (node (lf 3506479) (lf 999890386673778708) (lf 3506479) (lf 3506479))) (node (node (lf 87421443301523) (lf 15435825180) (lf 87421443301523) (lf 87421443301523)) (node (lf 33539064504365) (lf 126458064961590) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892579) (lf 124809335242812) (lf 1892579) (lf 1892579)) (node (lf 3375457) (lf 120956345892886) (lf 3375457) (lf 3375457))) (node (node (lf 87971601760398) (lf 1035944473131647006) (lf 87971601760398) (lf 87971601760398)) (node (lf 1630279) (lf 117661435084876) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 7674566187574735667212) (lf 974899) (lf 974899)) (node (lf 86870478929950) (lf 990893084097576996) (lf 86870478929950) (lf 86870478929950)))) (node (node (node (lf 1368199) (lf 14362001415) (lf 990899682778054716) (lf 1368199)) (node (lf 97318390292645) (lf 954858784151748654) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 124803965501452) (lf 14698586323) (lf 14698586323)) (node (lf 3383707) (lf 7674638246268285353998) (lf 3383707) (lf 3383707))) (node (node (lf 3288473613) (lf 117653515976732) (lf 3288473613) (lf 3288473613)) (node (lf 33538661720085) (lf 1144013269854961716) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401685) (lf 124809469231136) (lf 5973401685) (lf 5973401685)) (node (lf 3391803) (lf 7674692292762348781588) (lf 3391803) (lf 3391803))) (node (node (lf 5972893717) (lf 6862972508620426952734) (lf 5972893717) (lf 5972893717)) (node (lf 16980091053) (lf 16912449590) (lf 16980091053) (lf 16980091053)) (node (lf 811083) (lf 1022435875957178438) (lf 811083) (lf 811083)) (node (lf 3424627) (lf 990882088712699936) (lf 3424627) (lf 3424627))) (node (node (lf 10805829777) (lf 138549069316126) (lf 10805829777) (lf 10805829777)) (node (lf 14027399365) (lf 117654187327566) (lf 14027399365) (lf 14027399365)) (node (lf 2056371) (lf 792710504392294412) (lf 2056371) (lf 2056371)) (node (lf 11543085063) (lf 122060555976740) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 1646737) (lf 1884295) (lf 122060286918718) (lf 1646737)) (node (lf 8707709976289488486564) (lf 95663954706478) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311307530389) (lf 1022424877082640398) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178773) (lf 7969885230639977381902) (lf 3178773) (lf 3178773))) (node (node (lf 1543675923) (lf 112155421147164) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 12080382004) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610379350219) (lf 1022431475763118118) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211591) (lf 6789122477532624715798) (lf 3211591) (lf 3211591))) (node (node (lf 6107144211) (lf 954849988058726430) (lf 6107144211) (lf 6107144211)) (node (lf 12685090993) (lf 7896161328929044070458) (lf 12685090993) (lf 12685090993)) (node (lf 2056363) (lf 5903597691702104670220) (lf 2056363) (lf 2056363)) (node (lf 3506557) (lf 7674674284960909033504) (lf 3506557) (lf 3506557))) (node (node (lf 99517413499043) (lf 918828887084285996) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388872717) (lf 117661971955796) (lf 44535388872717) (lf 44535388872717)) (node (lf 1040503) (lf 990895281510252556) (lf 1040503) (lf 1040503)) (node (lf 1135006071070359604) (lf 990906278371524646) (lf 1135006071070359604) (lf 1135006071070359604))))) (node (node (node (node (lf 1204357) (lf 12483338298) (lf 7969930285327948841008) (lf 1204357)) (node (lf 11879653543) (lf 1144008871808450604) (lf 11879653543) (lf 11879653543)) (node (lf 8707800064226900869260) (lf 15436791894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1711436586065756268) (lf 666610814337318926) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 81000834017453136398098436) (lf 810742494416699420) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781442908838841073806) (lf 1135033561612517422) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1761367) (lf 124809469132820) (lf 1761367) (lf 1761367)) (node (lf 3178789) (lf 7969714097152671875092) (lf 3178789) (lf 3178789))) (node (node (lf 810731505810817156) (lf 1144030862041055260) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1531963) (lf 116553870327862) (lf 1531963) (lf 1531963)) (node (lf 122610177982622) (lf 1022431476971077688) (lf 122610177982622) (lf 122610177982622)) (node (lf 3490135) (lf 999895884366217238) (lf 3490135) (lf 3490135))) (node (node (lf 4228128799) (lf 954849988058923038) (lf 4228128799) (lf 4228128799)) (node (lf 11953868503918561476612) (lf 138550948364346) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 17114718439) (lf 6493929530858903093260) (lf 17114718439) (lf 17114718439)) (node (lf 229383) (lf 999913477223612448) (lf 229383) (lf 229383)))) (node (node (node (lf 565253) (lf 138547525812302) (lf 7674737348549831868472) (lf 565253)) (node (lf 11745452171) (lf 139649520484396) (lf 11745452171) (lf 11745452171)) (node (lf 12396644407632502292496) (lf 16913318012) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114783983) (lf 720654009865863182) (lf 17114783983) (lf 17114783983))) (node (node (lf 96217938911371) (lf 918833285130780700) (lf 96217938911371) (lf 96217938911371)) (node (lf 3959840787) (lf 918833286473154612) (lf 3959840787) (lf 3959840787)) (node (lf 135804653068487) (lf 1022408385615937568) (lf 135804653068487) (lf 135804653068487)) (node (lf 3309873) (lf 7231916391796985692180) (lf 3309873) (lf 3309873))) (node (node (lf 711652314142883974) (lf 16912449564) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 68723570860077) (lf 14362001462) (lf 68723570860077) (lf 68723570860077)) (node (lf 135805189808295) (lf 118753900298302) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490145) (lf 990900779739562006) (lf 3490145) (lf 3490145))) (node (node (lf 999887088878010510) (lf 117658348077086) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12027664488512300269574) (lf 9371927886321861476428) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 111830139851395718072385586) (lf 6936714439023520940044) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 10604306462) (lf 990895283120865316) (lf 10604306462) (lf 10604306462)))) (node (node (node (lf 204817) (lf 1135024762902249558) (lf 7969930291925018607676) (lf 204817)) (node (lf 103915460059277) (lf 1144009971319881774) (lf 103915460059277) (lf 103915460059277)) (node (lf 14430134467) (lf 1022435872064864268) (lf 14430134467) (lf 14430134467)) (node (lf 3260681) (lf 6936804512115580141582) (lf 3260681) (lf 3260681))) (node (node (lf 5436219409) (lf 15435481116) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447603) (lf 9298113875234985246772) (lf 103916265447603) (lf 103916265447603)) (node (lf 6510288921) (lf 1022420480512458788) (lf 6510288921) (lf 6510288921)) (node (lf 3244351) (lf 936830091722735636) (lf 3244351) (lf 3244351))) (node (node (lf 10268893333) (lf 9297942726354516951070) (lf 10268893333) (lf 10268893333)) (node (lf 34638576148511) (lf 7896125300132025040954) (lf 34638576148511) (lf 34638576148511)) (node (lf 1958125) (lf 972891875365814352) (lf 1958125) (lf 1958125)) (node (lf 3375481) (lf 990883188224344096) (lf 3375481) (lf 3375481))) (node (node (lf 11476967587) (lf 6862972516317008347180) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 14630469710) (lf 1663051) (lf 1663051)) (node (lf 9224480056518695862450) (lf 999895883695128588) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1144008872412823596) (lf 6936804525309719674918) (lf 1144008872412823596) (lf 1144008872412823596)))) (node (node (node (lf 7379454317793767374980) (lf 138553901244540) (lf 122060556238916) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 7896161322331974303790) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510599237829) (lf 124809334865934) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293461) (lf 990910674807488526) (lf 3293461) (lf 3293461))) (node (node (lf 12013707411) (lf 126457528025116) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 15436513332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1126021967399051466) (lf 1022418282294476848) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3342663) (lf 7969714098252183502870) (lf 3342663) (lf 3342663))) (node (node (lf 6107389963) (lf 10603642910) (lf 6107389963) (lf 6107389963)) (node (lf 1548465) (lf 9298113878533520130106) (lf 1548465) (lf 1548465)) (node (lf 893005) (lf 639588117061419020) (lf 893005) (lf 893005)) (node (lf 3441023) (lf 846764695037116448) (lf 3441023) (lf 3441023))) (node (node (lf 810740302977712260) (lf 1144008871808253996) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 121510062301387) (lf 981901273442500692) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523800631) (lf 120955674804236) (lf 8523800631) (lf 8523800631)) (node (lf 112159112134710) (lf 6936804530807277813808) (lf 112159112134710) (lf 112159112134710)))))) (node (node (node (node (node (lf 90119) (lf 1089590) (lf 7305757426680649449520) (lf 90119)) (node (lf 1324083581831888902) (lf 837764095133827116) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 121510062301381) (lf 1144030862041153620) (lf 121510062301381) (lf 121510062301381)) (node (lf 729145) (lf 990906276626694156) (lf 729145) (lf 729145))) (node (node (lf 11476770955) (lf 837756396002066460) (lf 999917878491414608) (lf 11476770955)) (node (lf 34637904994319) (lf 9298113871936450363438) (lf 34637904994319) (lf 34637904994319)) (node (lf 134704738771093) (lf 1022413882368851988) (lf 134704738771093) (lf 134704738771093)) (node (lf 3277079) (lf 6936651393026784149524) (lf 3277079) (lf 3277079))) (node (node (lf 1220629) (lf 119852807864348) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 102259816349750) (lf 31339772698647) (lf 31339772698647)) (node (lf 139103053766861) (lf 1022425978875985968) (lf 139103053766861) (lf 139103053766861)) (node (lf 3408207) (lf 7674584207470803320854) (lf 3408207) (lf 3408207))) (node (node (lf 4093911069) (lf 837756397344473118) (lf 4093911069) (lf 4093911069)) (node (lf 1450145) (lf 9298122885732774887482) (lf 1450145) (lf 1450145)) (node (lf 16980484301) (lf 6493920523659648335884) (lf 16980484301) (lf 16980484301)) (node (lf 98959536390151) (lf 999902482107170848) (lf 98959536390151) (lf 98959536390151)))) (node (node (node (lf 1597575) (lf 1144016568389681159) (lf 122060556075056) (lf 1597575)) (node (lf 828759099802173604) (lf 117659287601196) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12322920481182758551622) (lf 1135026961187078234) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16980549853) (lf 6124994650483552600078) (lf 16980549853) (lf 16980549853))) (node (node (lf 918813498284261508) (lf 963864884028997660) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288719405) (lf 963869282075590708) (lf 3288719405) (lf 3288719405)) (node (lf 103367511405016791359471638) (lf 1022413882503069718) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162407) (lf 738671706910261268) (lf 3162407) (lf 3162407))) (node (node (lf 1237015) (lf 1135024762163740700) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 15435677750) (lf 103916399648939) (lf 103916399648939)) (node (lf 193520556769360) (lf 124809469427768) (lf 193520556769360) (lf 193520556769360)) (node (lf 3342681) (lf 846759197478977558) (lf 3342681) (lf 3342681))) (node (node (lf 4228112407) (lf 126454441033758) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853827) (lf 981896874993238092) (lf 117111478853827) (lf 117111478853827)) (node (lf 1657385143260282928) (lf 990874390789013516) (lf 1657385143260282928) (lf 1657385143260282928)) (node (lf 774706006386376734) (lf 6936768495413189017636) (lf 774706006386376734) (lf 774706006386376734)))) (node (node (node (lf 1105927) (lf 14228168788) (lf 990910677626060856) (lf 1105927)) (node (lf 26941055131661) (lf 98967723868206) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027391120) (lf 1022399588180606988) (lf 14027391120) (lf 14027391120)) (node (lf 2081020) (lf 990882087504740366) (lf 2081020) (lf 2081020))) (node (node (lf 783713206178758790) (lf 126455917215772) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12550824083) (lf 954862082686828596) (lf 12550824083) (lf 12550824083)) (node (lf 8191327264458147414166) (lf 1022424878290599968) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3408183) (lf 6936804515414115024916) (lf 3408183) (lf 3408183))) (node (node (lf 1253401) (lf 774706000950558750) (lf 1253401) (lf 1253401)) (node (lf 68723570745373) (lf 1135026961187029046) (lf 68723570745373) (lf 68723570745373)) (node (lf 909421) (lf 1022425980218163268) (lf 909421) (lf 909421)) (node (lf 3375473) (lf 999917874599100438) (lf 3375473) (lf 3375473))) (node (node (lf 53328528777241) (lf 9298140884738121613342) (lf 53328528777241) (lf 53328528777241)) (node (lf 1035937878814244998) (lf 963886874261880910) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007219) (lf 999889286625263628) (lf 2007219) (lf 2007219)) (node (lf 783720902222528556) (lf 990899681167441956) (lf 783720902222528556) (lf 783720902222528556)))) (node (node (node (lf 1646727) (lf 1135026961791287386) (lf 122060556173372) (lf 1646727)) (node (lf 130304812916909) (lf 1035930180554014766) (lf 130304812916909) (lf 130304812916909)) (node (lf 48933972369429) (lf 1022399588314824718) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260685) (lf 990895281644470286) (lf 3260685) (lf 3260685))) (node (node (lf 10805715085) (lf 954865381221548060) (lf 10805715085) (lf 10805715085)) (node (lf 99517816152213) (lf 1035945574119686196) (lf 99517816152213) (lf 99517816152213)) (node (lf 977398781112287384) (lf 1022435873675477028) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3178821) (lf 990906277163565076) (lf 3178821) (lf 3178821))) (node (node (lf 12416393365) (lf 810734800788160542) (lf 12416393365) (lf 12416393365)) (node (lf 34638307647519) (lf 954865381221711930) (lf 34638307647519) (lf 34638307647519)) (node (lf 1958115) (lf 120960775381080) (lf 1958115) (lf 1958115)) (node (lf 3187075) (lf 7231916398394055458848) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 7822230229749414133804) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 138546787385422) (lf 13758980291) (lf 13758980291)) (node (lf 8389566549) (lf 7969822179145682452492) (lf 8389566549) (lf 8389566549)) (node (lf 981880385338818606) (lf 990895283255083046) (lf 981880385338818606) (lf 981880385338818606))))) (node (node (node (node (lf 155659) (lf 139647037456438) (lf 999902483180912688) (lf 155659)) (node (lf 127005338427555) (lf 918828887218683948) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323533) (lf 1135033564162654292) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007707) (lf 122060555780108) (lf 1007707) (lf 1007707))) (node (node (lf 909820592747806859) (lf 963857187447488540) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 97318524510351) (lf 1035947772740321326) (lf 97318524510351) (lf 97318524510351)) (node (lf 134704470204565) (lf 124804502372372) (lf 134704470204565) (lf 134704470204565)) (node (lf 3195163) (lf 6125039689778361270292) (lf 3195163) (lf 3195163))) (node (node (lf 46732801187861) (lf 138546787237916) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730988573316399126) (lf 1135009369000722486) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138553297944780) (lf 124809469362224) (lf 138553297944780) (lf 138553297944780)) (node (lf 3342673) (lf 7674593214670058078230) (lf 3342673) (lf 3342673))) (node (node (lf 18143888187405) (lf 837756398552432670) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 9298140900131284402234) (lf 13356277955) (lf 13356277955)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999)) (node (lf 9060335644) (lf 122056528609312) (lf 9060335644) (lf 9060335644)))) (node (node (node (lf 1335443) (lf 13691297868) (lf 990895284463042616) (lf 1335443)) (node (lf 3959808043) (lf 9298140892434703007788) (lf 3959808043) (lf 3959808043)) (node (lf 53331750412365) (lf 139652607492186) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980353213) (lf 7674521152677973508110) (lf 16980353213) (lf 16980353213))) (node (node (lf 43433863553039) (lf 1144008871808172060) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686313) (lf 837768491972378676) (lf 11879686313) (lf 11879686313)) (node (lf 135804653084887) (lf 1022425977131155478) (lf 135804653084887) (lf 135804653084887)) (node (lf 3309863) (lf 999889287162134548) (lf 3309863) (lf 3309863))) (node (node (lf 84023517546404981246148614) (lf 1135026961187029020) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126003273486450858) (lf 981901273039798326) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1585320401054597152) (lf 1022431477239513148) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473755) (lf 999902481436082198) (lf 3473755) (lf 3473755))) (node (node (lf 122606352326807) (lf 8043735266125826129950) (lf 122606352326807) (lf 122606352326807)) (node (lf 918844288368394372) (lf 1144026463994495052) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 958515) (lf 6789122472035066576908) (lf 958515) (lf 958515)) (node (lf 86865042718727) (lf 999895885305741348) (lf 86865042718727) (lf 86865042718727)))) (node (node (node (lf 581639) (lf 981902375437156438) (lf 972880879511126076) (lf 581639)) (node (lf 33538124849165) (lf 837765192095285294) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107603027) (lf 1022413881831981068) (lf 6107603027) (lf 6107603027)) (node (lf 3326211) (lf 999890386271125518) (lf 3326211) (lf 3326211))) (node (node (lf 3288473615) (lf 112155286749212) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286629) (lf 12080234548) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 1022435873407041568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227961) (lf 990893083023835156) (lf 3227961) (lf 3227961))) (node (node (lf 5972893719) (lf 9371720695450234617886) (lf 5972893719) (lf 5972893719)) (node (lf 139100906021037) (lf 138546787385398) (lf 139100906021037) (lf 139100906021037)) (node (lf 909411) (lf 124809469526084) (lf 909411) (lf 909411)) (node (lf 3539313) (lf 6936714450018637217824) (lf 3539313) (lf 3539313))) (node (node (lf 10625756950164884619280) (lf 1134993975838244894) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13490512069) (lf 1135023662652096590) (lf 13490512069) (lf 13490512069)) (node (lf 2023603) (lf 999890386136907788) (lf 2023603) (lf 2023603)) (node (lf 837764097751072812) (lf 999913477492047908) (lf 837764097751072812) (lf 837764097751072812)))) (node (node (node (lf 1646725) (lf 138547391594592) (lf 120960238354494) (lf 1646725)) (node (lf 130303739076749) (lf 918829987938271278) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308434414017740820) (lf 1022413881966198798) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244303) (lf 120955809021966) (lf 3244303) (lf 3244303))) (node (node (lf 14027071633) (lf 12482723868) (lf 14027071633) (lf 14027071633)) (node (lf 134702591025317) (lf 119858847760436) (lf 134702591025317) (lf 134702591025317)) (node (lf 1794139) (lf 1022418281623388198) (lf 1794139) (lf 1794139)) (node (lf 3293509) (lf 122060555845652) (lf 3293509) (lf 3293509))) (node (node (lf 14564139161) (lf 837756396002263070) (lf 14564139161) (lf 14564139161)) (node (lf 11732412989545260630046) (lf 12482887738) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859787) (lf 122060287205464) (lf 1859787) (lf 1859787)) (node (lf 3416479) (lf 999895885037305888) (lf 3416479) (lf 3416479))) (node (node (lf 1315079680977813508) (lf 9297969755648862617644) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 14698504331) (lf 138553901154382) (lf 14698504331) (lf 14698504331)) (node (lf 16980549813) (lf 7305757406889440149516) (lf 16980549813) (lf 16980549813)) (node (lf 954862085975212084) (lf 122056931262502) (lf 954862085975212084) (lf 954862085975212084))))) (node (node (node (node (lf 548899) (lf 981886982274367546) (lf 990899681972748336) (lf 548899)) (node (lf 1035923583082487942) (lf 94564443078700) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306960629901) (lf 126458199277654) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056411) (lf 6493920524759159963662) (lf 2056411) (lf 2056411))) (node (node (lf 80999653353768227677749252) (lf 126454440640540) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384938639) (lf 1135002771931267118) (lf 131403384938639) (lf 131403384938639)) (node (lf 9002984002601856041108) (lf 1022435872601735188) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211553) (lf 720657308400746516) (lf 3211553) (lf 3211553))) (node (node (lf 83418980840616371656237060) (lf 14227767324) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639449) (lf 112156629106742) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612319) (lf 124806918291512) (lf 140202699612319) (lf 140202699612319)) (node (lf 3490133) (lf 792716001950433302) (lf 3490133) (lf 3490133))) (node (node (lf 1302559) (lf 918821190637289502) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 1135009369001033786) (lf 14161600707) (lf 14161600707)) (node (lf 8523735119) (lf 999880490532110348) (lf 8523735119) (lf 8523735119)) (node (lf 8926265372) (lf 999907979665391648) (lf 8926265372) (lf 8926265372)))) (node (node (node (lf 106501) (lf 1089614) (lf 122058139222072) (lf 106501)) (node (lf 11611234443) (lf 1144008871808598060) (lf 11611234443) (lf 11611234443)) (node (lf 6510223437) (lf 17046683744) (lf 6510223437) (lf 6510223437)) (node (lf 14093884496544902529086) (lf 6493974567954688507918) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 81605370723245044590043142) (lf 1144009971319816220) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3691421747) (lf 9297996781644673400884) (lf 3691421747) (lf 3691421747)) (node (lf 122609976631495) (lf 124809469149206) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211569) (lf 6789194534027151147028) (lf 3211569) (lf 3211569))) (node (node (lf 118207768879251) (lf 138546787385372) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064504349) (lf 1144030862041055286) (lf 33539064504349) (lf 33539064504349)) (node (lf 1859779) (lf 124809469460540) (lf 1859779) (lf 1859779)) (node (lf 3408225) (lf 122055857520662) (lf 3408225) (lf 3408225))) (node (node (lf 999887088878010510) (lf 9298113863140357341214) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1468216364241534982) (lf 1035945575730298956) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 811091) (lf 7969714092754625363980) (lf 811091) (lf 811091)) (node (lf 963857190736281630) (lf 846766894060372004) (lf 963857190736281630) (lf 963857190736281630)))) (node (node (node (lf 1630343) (lf 126458199195655) (lf 7674737350748855124028) (lf 1630343)) (node (lf 97318390292621) (lf 981880382318624814) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1022424876948422668) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 7969786151448175050766) (lf 3178761) (lf 3178761))) (node (node (lf 5435957261) (lf 119852807667740) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 7896161325630509187124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510288983) (lf 138003608764448) (lf 6510288983) (lf 6510288983)) (node (lf 3440955) (lf 7969840197942238478356) (lf 3440955) (lf 3440955))) (node (node (lf 3825475609) (lf 7822203200455068467230) (lf 3825475609) (lf 3825475609)) (node (lf 139100905971885) (lf 17046683702) (lf 139100905971885) (lf 139100905971885)) (node (lf 811051) (lf 124809335324742) (lf 811051) (lf 811051)) (node (lf 3506547) (lf 999889287967440928) (lf 3506547) (lf 3506547))) (node (node (lf 88521290481808) (lf 139648580960286) (lf 88521290481808) (lf 88521290481808)) (node (lf 14564270277) (lf 14362001486) (lf 14564270277) (lf 14564270277)) (node (lf 1859795) (lf 7674638245168773726220) (lf 1859795) (lf 1859795)) (node (lf 11543830572) (lf 6936768496512700645414) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 1384601) (lf 16912523388) (lf 14899970110) (lf 1384601)) (node (lf 8707655931444491223180) (lf 126455514775598) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510330785989) (lf 1022425976594284558) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195157) (lf 990900779202691086) (lf 3195157) (lf 3195157))) (node (node (lf 172051) (lf 981896874993221660) (lf 172051) (lf 172051)) (node (lf 9002857885867424759972) (lf 126455917576244) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733439179) (lf 1022435873809694758) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227975) (lf 6936696430122569564182) (lf 3227975) (lf 3227975))) (node (node (lf 3959660555) (lf 963857187447685150) (lf 3959660555) (lf 3959660555)) (node (lf 12685090977) (lf 8043735281518988918842) (lf 12685090977) (lf 12685090977)) (node (lf 1663147) (lf 6124958620587021942796) (lf 1663147) (lf 1663147)) (node (lf 3359103) (lf 7969822190140798730272) (lf 3359103) (lf 3359103))) (node (node (lf 99517413531813) (lf 94564442882092) (lf 99517413531813) (lf 99517413531813)) (node (lf 12249124497688531386436) (lf 1035945576267169876) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 974935) (lf 999902480764993548) (lf 974935) (lf 974935)) (node (lf 1144013270325116980) (lf 999913477626265638) (lf 1144013270325116980) (lf 1144013270325116980))))) (node (node (node (node (lf 1335429) (lf 12482723847) (lf 990906279042613296) (lf 1335429)) (node (lf 12416524455) (lf 116559775957036) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898132620) (lf 138552827412566) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 14020088513050675347516) (lf 7231790287708884205582) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 112709673787531) (lf 94561624227868) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071953480082866318) (lf 837768490630168628) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 48934106587159) (lf 138003608666132) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195173) (lf 990879888884105236) (lf 3195173) (lf 3195173))) (node (node (lf 954846693886673028) (lf 981902372551442460) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228358203) (lf 117653516173366) (lf 4228358203) (lf 4228358203)) (node (lf 1144036915530088606) (lf 1022435875017654328) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3178841) (lf 6936804516513626652694) (lf 3178841) (lf 3178841))) (node (node (lf 18144022421519) (lf 963857187447881758) (lf 18144022421519) (lf 18144022421519)) (node (lf 1459208065340948484) (lf 139650460008506) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16040911023) (lf 6936651388628737638412) (lf 16040911023) (lf 16040911023)) (node (lf 1105948) (lf 990910676015448096) (lf 1105948) (lf 1105948)))) (node (node (node (lf 1155205) (lf 963886874261880837) (lf 999907981276004408) (lf 1155205)) (node (lf 12550758563) (lf 9372080991117006307372) (lf 12550758563) (lf 12550758563)) (node (lf 14027423944) (lf 17047535742) (lf 14027423944) (lf 14027423944)) (node (lf 17114783967) (lf 7674566188674247294990) (lf 17114783967) (lf 17114783967))) (node (node (lf 6420178585566483398790) (lf 98961281417244) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550840499) (lf 112162266251316) (lf 12550840499) (lf 12550840499)) (node (lf 122609976533143) (lf 1022413883174158368) (lf 122609976533143) (lf 122609976533143)) (node (lf 3375413) (lf 7674638249566820237332) (lf 3375413) (lf 3375413))) (node (node (lf 7895918115861830975622) (lf 17046683676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860061) (lf 126458199195702) (lf 68723570860061) (lf 68723570860061)) (node (lf 1108016365720846534) (lf 124809065988158) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3514795) (lf 999907978994302998) (lf 3514795) (lf 3514795))) (node (node (lf 122056462221454) (lf 1035945572643291166) (lf 122056462221454) (lf 122056462221454)) (node (lf 118210990497987) (lf 13690994764) (lf 118210990497987) (lf 118210990497987)) (node (lf 2023669) (lf 7231862344203410636812) (lf 2023669) (lf 2023669)) (node (lf 126454441500702) (lf 999902482375606308) (lf 126454441500702) (lf 126454441500702)))) (node (node (node (lf 1188963496839135236) (lf 1144031962157006934) (lf 990906279847919676) (lf 1188963496839135236)) (node (lf 103915728511141) (lf 837765193437495342) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134419) (lf 124809334849548) (lf 14430134419) (lf 14430134419)) (node (lf 3293449) (lf 7305739393590442262542) (lf 3293449) (lf 3293449))) (node (node (lf 9731956877) (lf 138546787041308) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 9371900851529957670964) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792317210438565912) (lf 124805576114212) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3277119) (lf 120956211675156) (lf 3277119) (lf 3277119))) (node (node (lf 10805780631) (lf 9371729702649489375262) (lf 10805780631) (lf 10805780631)) (node (lf 69823216705591) (lf 8043699252721969889338) (lf 69823216705591) (lf 69823216705591)) (node (lf 1941731) (lf 1022435876628267088) (lf 1941731) (lf 1941731)) (node (lf 3408249) (lf 999890387479085088) (lf 3408249) (lf 3408249))) (node (node (lf 12013838499) (lf 9371729710346070769708) (lf 12013838499) (lf 12013838499)) (node (lf 5302231115) (lf 126458467663950) (lf 5302231115) (lf 5302231115)) (node (lf 2007157) (lf 6936804511016068513804) (lf 2007157) (lf 2007157)) (node (lf 95661135872007) (lf 7674674288259443916838) (lf 95661135872007) (lf 95661135872007)))) (node (node (node (lf 1006739467) (lf 1144052852743716988) (lf 999913479773749318) (lf 1006739467)) (node (lf 1433647) (lf 8043735274921919152174) (lf 1433647) (lf 1433647)) (node (lf 134705007239381) (lf 124809469083662) (lf 134705007239381) (lf 134705007239381)) (node (lf 3326229) (lf 999917874062229518) (lf 3326229) (lf 3326229))) (node (node (lf 14161191059) (lf 1135019264605519900) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 139650057355316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1126020867820241098) (lf 1022420481317765168) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3375437) (lf 990879889018322966) (lf 3375437) (lf 3375437))) (node (node (lf 10404224882845128212490) (lf 126454440837150) (lf 10404224882845128212490) (lf 10404224882845128212490)) (node (lf 1548449) (lf 9371900854828492554298) (lf 1548449) (lf 1548449)) (node (lf 892973) (lf 7674485122781442850828) (lf 892973) (lf 892973)) (node (lf 3473791) (lf 7231970441589584003104) (lf 3473791) (lf 3473791))) (node (node (lf 810742502000967812) (lf 7527109346167288709164) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724082829) (lf 119860995244116) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986667575) (lf 122055186432012) (lf 7986667575) (lf 7986667575)) (node (lf 9060335670) (lf 828759092620623920) (lf 9060335670) (lf 9060335670)))))) (node (node (node (node (node (lf 155655) (lf 138547391594550) (lf 7674692308155511570480) (lf 155655)) (node (lf 1324087979878400006) (lf 102266124582956) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 114912724033677) (lf 15436775508) (lf 114912724033677) (lf 114912724033677)) (node (lf 1693418338862694456) (lf 999913475881435148) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 13624254603) (lf 918821190502694940) (lf 122060556337232) (lf 13624254603)) (node (lf 34637770743823) (lf 9371900848231422787630) (lf 34637770743823) (lf 34637770743823)) (node (lf 134705007206597) (lf 1022418280415428628) (lf 134705007206597) (lf 134705007206597)) (node (lf 3293463) (lf 675621312126959636) (lf 3293463) (lf 3293463))) (node (node (lf 29139004465171) (lf 6443089948) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638307581975) (lf 981886979388424246) (lf 34638307581975) (lf 34638307581975)) (node (lf 139103053717709) (lf 1022431476434206768) (lf 139103053717709) (lf 139103053717709)) (node (lf 3457359) (lf 999889287296352278) (lf 3457359) (lf 3457359))) (node (node (lf 1946329101) (lf 7822257243650597011486) (lf 1946329101) (lf 1946329101)) (node (lf 103366442483872) (lf 9371909862027747311674) (lf 103366442483872) (lf 103366442483872)) (node (lf 16980484269) (lf 6789068428839538032652) (lf 16980484269) (lf 16980484269)) (node (lf 3624108037) (lf 936836688792502304) (lf 3624108037) (lf 3624108037)))) (node (node (node (lf 1204363) (lf 1144016568994218042) (lf 846777889176649784) (lf 1204363)) (node (lf 1400875) (lf 9298122878036193493036) (lf 1400875) (lf 1400875)) (node (lf 12322920481182758551566) (lf 1144034160576036954) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980549821) (lf 6493929531958414721038) (lf 16980549821) (lf 16980549821))) (node (node (lf 918828891447050372) (lf 94564442800156) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1369121227842879504) (lf 98962489393204) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 122610110882003) (lf 1022418280549646358) (lf 122610110882003) (lf 122610110882003)) (node (lf 3211559) (lf 7231862348601457147924) (lf 3211559) (lf 3211559))) (node (node (lf 47832447049751) (lf 119853210615836) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126003273486450858) (lf 138546787237942) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 193520556769312) (lf 124807186726972) (lf 193520556769312) (lf 193520556769312)) (node (lf 3359067) (lf 7674692293861860409366) (lf 3359067) (lf 3359067))) (node (node (lf 4228112399) (lf 1134993975838097438) (lf 4228112399) (lf 4228112399)) (node (lf 117111747289283) (lf 112156629123148) (lf 117111747289283) (lf 117111747289283)) (node (lf 974965) (lf 999881590043754508) (lf 974965) (lf 974965)) (node (lf 810734797835190279) (lf 7674638258362913259556) (lf 810734797835190279) (lf 810734797835190279)))) (node (node (node (lf 122887) (lf 14228185172) (lf 999917876880801848) (lf 122887)) (node (lf 33538393350181) (lf 1035926882019082286) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912656949392) (lf 1022405085738827788) (lf 114912656949392) (lf 114912656949392)) (node (lf 3162371) (lf 6936723447322287325198) (lf 3162371) (lf 3162371))) (node (node (lf 1187857) (lf 1135006070465789980) (lf 1187857) (lf 1187857)) (node (lf 837768498751226002) (lf 963869282075787316) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9076798002144061571222) (lf 1022425977802244128) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3424567) (lf 828743699457835028) (lf 3424567) (lf 3424567))) (node (node (lf 1677910037) (lf 6862963501421172195358) (lf 1677910037) (lf 1677910037)) (node (lf 12685107381) (lf 1144034160575987766) (lf 12685107381) (lf 12685107381)) (node (lf 893027) (lf 1022431477776384068) (lf 893027) (lf 893027)) (node (lf 3408241) (lf 122060555862038) (lf 3408241) (lf 3408241))) (node (node (lf 53328528777233) (lf 9371927861033094037534) (lf 53328528777233) (lf 53328528777233)) (node (lf 8486466154191170060422) (lf 981901273039798350) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056439) (lf 747674508118507532) (lf 2056439) (lf 2056439)) (node (lf 810742499852582956) (lf 999906880422182948) (lf 810742499852582956) (lf 810742499852582956)))) (node (node (node (lf 1187973) (lf 1144034161180262490) (lf 122058944577598) (lf 1187973)) (node (lf 130304007577741) (lf 9297996778346138517550) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972254741) (lf 1022405085873045518) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326221) (lf 999902480899211278) (lf 3326221) (lf 3326221))) (node (node (lf 11879456909) (lf 963872580610506780) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447589) (lf 9298122882434240004148) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311374647448) (lf 124809335046180) (lf 119311374647448) (lf 119311374647448)) (node (lf 3195205) (lf 999913476418306068) (lf 3195205) (lf 3195205))) (node (node (lf 14563877013) (lf 98966650126366) (lf 14563877013) (lf 14563877013)) (node (lf 69823216672815) (lf 963872580610670650) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056431) (lf 124809335472216) (lf 2056431) (lf 2056431)) (node (lf 3219847) (lf 7674638256163890004000) (lf 3219847) (lf 3219847))) (node (node (lf 29140078338083) (lf 8043591158634331406380) (lf 29140078338083) (lf 29140078338083)) (node (lf 14698520779) (lf 139646433230926) (lf 14698520779) (lf 14698520779)) (node (lf 8389566517) (lf 990893082486964236) (lf 8389566517) (lf 8389566517)) (node (lf 11678031918) (lf 999902482509824038) (lf 11678031918) (lf 11678031918))))) (node (node (node (node (lf 286731) (lf 102263641718842) (lf 936845484885524528) (lf 286731)) (node (lf 783718705347707014) (lf 112161729380396) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306960629957) (lf 981902372954128470) (lf 130306960629957) (lf 130306960629957)) (node (lf 1007675) (lf 5903624714399380570126) (lf 1007675) (lf 1007675))) (node (node (lf 1155085) (lf 981871586225405980) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 9371927869829187059758) (lf 97318524477583) (lf 97318524477583)) (node (lf 9003002018649834406084) (lf 1022424877485293588) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244315) (lf 6493974571253223391252) (lf 3244315) (lf 3244315))) (node (node (lf 83417800140907063963435012) (lf 139646433083420) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 1144016568389681206) (lf 1515577) (lf 1515577)) (node (lf 138553297895628) (lf 138003608895536) (lf 138553297895628) (lf 138553297895628)) (node (lf 3375445) (lf 999890386807996438) (lf 3375445) (lf 3375445))) (node (node (lf 33537319477269) (lf 102265185058846) (lf 33537319477269) (lf 33537319477269)) (node (lf 13624713411) (lf 9371927876426256826426) (lf 13624713411) (lf 13624713411)) (node (lf 1040495) (lf 7674512144379207122956) (lf 1040495) (lf 1040495)) (node (lf 116557158711324) (lf 7674728328156437577760) (lf 116557158711324) (lf 116557158711324)))) (node (node (node (lf 1597587) (lf 116553870327813) (lf 999902483717783608) (lf 1597587)) (node (lf 11745468587) (lf 9371927868729675431980) (lf 11745468587) (lf 11745468587)) (node (lf 5436465229) (lf 1135033564565307482) (lf 5436465229) (lf 5436465229)) (node (lf 9335178535360133824700) (lf 7969669057857863204878) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 43433863667727) (lf 95661135872028) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686289) (lf 7896044232040197341236) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881943) (lf 1022431474689376278) (lf 122610110881943) (lf 122610110881943)) (node (lf 3522861) (lf 6494001592850987663380) (lf 3522861) (lf 3522861))) (node (node (lf 84023517546408279848181766) (lf 1144034160575987740) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 137451504287914) (lf 116554675683382) (lf 137451504287914) (lf 137451504287914)) (node (lf 811075) (lf 972880880249536572) (lf 811075) (lf 811075)) (node (lf 3490139) (lf 936831191234363414) (lf 3490139) (lf 3490139))) (node (node (lf 122606352326799) (lf 954849988864278558) (lf 122606352326799) (lf 122606352326799)) (node (lf 954873085387358340) (lf 116561923440716) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 974947) (lf 6936696424625011425292) (lf 974947) (lf 974947)) (node (lf 837756401035460638) (lf 828752495550857252) (lf 837756401035460638) (lf 837756401035460638)))) (node (node (node (lf 1171591) (lf 981902375571374166) (lf 120958896029756) (lf 1171591)) (node (lf 90673421184014633310388236) (lf 918829986595913774) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107619411) (lf 1022418279878557708) (lf 6107619411) (lf 6107619411)) (node (lf 3416479) (lf 6936768483318561112078) (lf 3416479) (lf 3416479))) (node (node (lf 5435957263) (lf 5234933788) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286613) (lf 126455917428788) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777753) (lf 124809335013408) (lf 1777753) (lf 1777753)) (node (lf 3309881) (lf 846758097967349780) (lf 3309881) (lf 3309881))) (node (node (lf 2214797333) (lf 6641611579735509680158) (lf 2214797333) (lf 2214797333)) (node (lf 12685058221) (lf 139646433230902) (lf 12685058221) (lf 12685058221)) (node (lf 909387) (lf 138003609059396) (lf 909387) (lf 909387)) (node (lf 3359091) (lf 738678303980027936) (lf 3359091) (lf 3359091))) (node (node (lf 10625756950164750401552) (lf 1144001175227203614) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14027399367) (lf 1144030862041055310) (lf 14027399367) (lf 14027399367)) (node (lf 2056419) (lf 6789194529629104635916) (lf 2056419) (lf 2056419)) (node (lf 954857687928700972) (lf 990910676283883556) (lf 954857687928700972) (lf 954857687928700972)))) (node (node (node (lf 1253521) (lf 1884165) (lf 122059749982270) (lf 1253521)) (node (lf 130304812884109) (lf 9298077843139431333934) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510599237843) (lf 1022418280012775438) (lf 121510599237843) (lf 121510599237843)) (node (lf 3260687) (lf 122055320649742) (lf 3260687) (lf 3260687))) (node (node (lf 14027202705) (lf 1135009369000722460) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025301) (lf 9298140896832749518900) (lf 134702591025301) (lf 134702591025301)) (node (lf 1558312547387064394) (lf 1022424878693253158) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3342661) (lf 6125039690877872898070) (lf 3342661) (lf 3342661))) (node (node (lf 3959676957) (lf 918821190502891550) (lf 3959676957) (lf 3959676957)) (node (lf 11732696719070832476190) (lf 1135009369000886330) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1859755) (lf 138003609223256) (lf 1859755) (lf 1859755)) (node (lf 3441021) (lf 6936804522011184791584) (lf 3441021) (lf 3441021))) (node (node (lf 1315079681447600132) (lf 9371756731943835041836) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 981896882577490058) (lf 139653412798542) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16443416757) (lf 7674692288364302270476) (lf 16443416757) (lf 16443416757)) (node (lf 981883683739484212) (lf 999906880556400678) (lf 981883683739484212) (lf 981883683739484212))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981886982408585274) (lf 999906881227489328) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 11543363628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132676) (lf 1135024762163822678) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056379) (lf 6789068429939049660430) (lf 2056379) (lf 2056379))) (node (node (lf 81000833945388945089052676) (lf 1134993975837704220) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792729753094504590) (lf 1144009971320225838) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 9003002017000365523092) (lf 120956211978260) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244321) (lf 7231844334202947633172) (lf 3244321) (lf 3244321))) (node (node (lf 117110136283283) (lf 126458064961564) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405154423445291032) (lf 13690830902) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 140202699579551) (lf 1022424879901212728) (lf 140202699579551) (lf 140202699579551)) (node (lf 3408215) (lf 7231916392896497319958) (lf 3408215) (lf 3408215))) (node (node (lf 2214846487) (lf 112160789856286) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 1144016568389992506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523735087) (lf 5903633720499123699724) (lf 8523735087) (lf 8523735087)) (node (lf 229381) (lf 7969930276531855818784) (lf 229381) (lf 229381)))) (node (node (node (lf 172037) (lf 1105998) (lf 990899682509619256) (lf 172037)) (node (lf 11745452195) (lf 15436447788) (lf 11745452195) (lf 11745452195)) (node (lf 5436448785) (lf 138553901154400) (lf 5436448785) (lf 5436448785)) (node (lf 1720444884832141374) (lf 6789122473134578204686) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 96216999387275) (lf 98959670804508) (lf 96216999387275) (lf 96216999387275)) (node (lf 3959857203) (lf 9371783757939645825076) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631447) (lf 138003608682518) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244337) (lf 6936768486617095995412) (lf 3244337) (lf 3244337))) (node (node (lf 118208171548823) (lf 139646433230876) (lf 118208171548823) (lf 118208171548823)) (node (lf 68723570860085) (lf 981902372551442486) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859747) (lf 124807723647038) (lf 1859747) (lf 1859747)) (node (lf 3440993) (lf 7969876227838769135638) (lf 3440993) (lf 3440993))) (node (node (lf 122056529404054) (lf 9371900839435329765406) (lf 122056529404054) (lf 122056529404054)) (node (lf 1468220762288046086) (lf 9298122895628379537484) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 811059) (lf 990879888347234316) (lf 811059) (lf 811059)) (node (lf 10604290078) (lf 7674692301558441803812) (lf 10604290078) (lf 10604290078)))) (node (node (node (lf 139271) (lf 126458199597142) (lf 990900782289698876) (lf 139271)) (node (lf 103915460059301) (lf 95663954509870) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916691) (lf 1022425976460066828) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 990888684574605326) (lf 3211529) (lf 3211529))) (node (node (lf 3288604689) (lf 6442893340) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025198314593337364) (lf 954862083492184116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288981) (lf 1022413883442593828) (lf 6510288981) (lf 6510288981)) (node (lf 3522875) (lf 990895282047123476) (lf 3522875) (lf 3522875))) (node (node (lf 5972959257) (lf 783713203023888414) (lf 5972959257) (lf 5972959257)) (node (lf 1135011022429913260) (lf 138553901154358) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 614443) (lf 124809469542470) (lf 614443) (lf 614443)) (node (lf 3539315) (lf 747685503234785312) (lf 3539315) (lf 3539315))) (node (node (lf 2617548835) (lf 1135033560538775582) (lf 2617548835) (lf 2617548835)) (node (lf 14564335817) (lf 1135024762163740750) (lf 14564335817) (lf 14564335817)) (node (lf 1859763) (lf 7969786150348663422988) (lf 1859763) (lf 1859763)) (node (lf 1135001673158066220) (lf 990888686185218086) (lf 1135001673158066220) (lf 1135001673158066220)))) (node (node (node (lf 1646745) (lf 17046741118) (lf 999913479639531588) (lf 1646745)) (node (lf 8707709976289488486540) (lf 1135002771931119662) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510330785941) (lf 1022431474152505358) (lf 121510330785941) (lf 121510330785941)) (node (lf 3227925) (lf 990906276760911886) (lf 3227925) (lf 3227925))) (node (node (lf 188435) (lf 112156629106716) (lf 188435) (lf 188435)) (node (lf 9002857885867424759956) (lf 1135006070466150452) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956933029675210) (lf 124809335062566) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260743) (lf 720658407912374294) (lf 3260743) (lf 3260743))) (node (node (lf 6107389981) (lf 981871586225602590) (lf 6107389981) (lf 6107389981)) (node (lf 1548473) (lf 954865382027067450) (lf 1548473) (lf 1548473)) (node (lf 9224444023323630321834) (lf 6493893502061884063756) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3383707) (lf 990893083829141536) (lf 3383707) (lf 3383707))) (node (node (lf 6641602578041397330052) (lf 11543167020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249124497688531386380) (lf 9298122900026426048596) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974903) (lf 936825693676224524) (lf 974903) (lf 974903)) (node (lf 102258474139653) (lf 990910676418101286) (lf 102258474139653) (lf 102258474139653))))) (node (node (node (node (lf 1138823) (lf 126456320532538) (lf 999913478297354288) (lf 1138823)) (node (lf 11879653541) (lf 9298113870836938735660) (lf 11879653541) (lf 11879653541)) (node (lf 8707854107422429315212) (lf 139652339056726) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1711436586065756220) (lf 7674512145478718750734) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 112711552835723) (lf 837764092583575580) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071953480082833550) (lf 918833285130797108) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 48934106488855) (lf 1022405086409916438) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227941) (lf 999887088138846228) (lf 3227941) (lf 3227941))) (node (node (lf 7822230218758660702340) (lf 117654187327516) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094124075) (lf 119852807864374) (lf 4094124075) (lf 4094124075)) (node (lf 139652943790238) (lf 120958627897400) (lf 139652943790238) (lf 139652943790238)) (node (lf 3227993) (lf 7674674279463350894614) (lf 3227993) (lf 3227993))) (node (node (lf 34636831121431) (lf 981871586225799198) (lf 34636831121431) (lf 34636831121431)) (node (lf 1459212463387459588) (lf 9372080998813587701818) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 17114718383) (lf 675616914080448524) (lf 17114718383) (lf 17114718383)) (node (lf 138547391594524) (lf 999917875270189088) (lf 138547391594524) (lf 138547391594524)))) (node (node (node (lf 1220741) (lf 963886877550231636) (lf 7969930289725995352120) (lf 1220741)) (node (lf 12550758539) (lf 810743594062610478) (lf 12550758539) (lf 12550758539)) (node (lf 114912656949392) (lf 139654889193596) (lf 114912656949392) (lf 114912656949392)) (node (lf 17114718431) (lf 7969714093854136991758) (lf 17114718431) (lf 17114718431))) (node (node (lf 711647915559436422) (lf 981883680853491740) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12148170915) (lf 1035940076561465396) (lf 12148170915) (lf 12148170915)) (node (lf 135804653068439) (lf 1022418281220735008) (lf 135804653068439) (lf 135804653068439)) (node (lf 3391797) (lf 7969786154746709934100) (lf 3391797) (lf 3391797))) (node (node (lf 963853893275631750) (lf 138553901154332) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538661785629) (lf 1135024762163740726) (lf 33538661785629) (lf 33538661785629)) (node (lf 1108016365720846502) (lf 14764761150) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359083) (lf 990906277297782806) (lf 3359083) (lf 3359083))) (node (node (lf 1318945) (lf 981871586628550686) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 1144026463994642508) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056437) (lf 7674584201973245181964) (lf 2056437) (lf 2056437)) (node (lf 1134993976576671774) (lf 936838887815757860) (lf 1134993976576671774) (lf 1134993976576671774)))) (node (node (node (lf 1187975) (lf 14630821978) (lf 999913479102660668) (lf 1187975)) (node (lf 97318390243469) (lf 8043618181331607306286) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 138003474382860) (lf 14698569923) (lf 14698569923)) (node (lf 3326217) (lf 846754799432466446) (lf 3326217) (lf 3326217))) (node (node (lf 10805715087) (lf 139646432886812) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740181) (lf 8043744285419708792884) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441764553) (lf 1022424878559035428) (lf 119311441764553) (lf 119311441764553)) (node (lf 3309887) (lf 122055723302932) (lf 3309887) (lf 3309887))) (node (node (lf 12416393367) (lf 810734797969588254) (lf 12416393367) (lf 12416393367)) (node (lf 34638576082975) (lf 918836585008037946) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056429) (lf 120960238510160) (lf 2056429) (lf 2056429)) (node (lf 3424633) (lf 6789194540624220913696) (lf 3424633) (lf 3424633))) (node (node (lf 11476983971) (lf 810742494550982700) (lf 11476983971) (lf 11476983971)) (node (lf 6107537483) (lf 1144034160575987790) (lf 6107537483) (lf 6107537483)) (node (lf 1024117) (lf 828739301411323916) (lf 1024117) (lf 1024117)) (node (lf 95666571755566) (lf 846767993571999782) (lf 95666571755566) (lf 95666571755566)))) (node (node (node (lf 106507) (lf 783713199668314140) (lf 999917877820325958) (lf 106507)) (node (lf 26941189349391) (lf 954858784957300782) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510599237781) (lf 1022399588717477908) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162391) (lf 122060555796494) (lf 3162391) (lf 3162391))) (node (node (lf 12013723795) (lf 1144026463994478620) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796951) (lf 1135033562015170612) (lf 31339772796951) (lf 31339772796951)) (node (lf 1126021967331868874) (lf 1130506872374657072) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3391821) (lf 999887088273063958) (lf 3391821) (lf 3391821))) (node (node (lf 10404369013426501074954) (lf 1134993975837900830) (lf 10404369013426501074954) (lf 10404369013426501074954)) (node (lf 12416589985) (lf 8043744288718243676218) (lf 12416589985) (lf 12416589985)) (node (lf 8389501005) (lf 5903624713299868942348) (lf 8389501005) (lf 8389501005)) (node (lf 3506559) (lf 7674692299359418548256) (lf 3506559) (lf 3506559))) (node (node (lf 810742502202318980) (lf 837764093925867564) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 121509793849541) (lf 9371927890719907987540) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114783975) (lf 7969876222341210996748) (lf 17114783975) (lf 17114783975)) (node (lf 116557158711350) (lf 7674674293757002055728) (lf 116557158711350) (lf 116557158711350)))))))
set_option maxRecDepth 524288 in
private def p34918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fa054c03d0151047e01f811e8277014409d51b9807e048a2a0c5330a8114fe299853e8a7b14cc29e41f7808207da0ffc04103fd07ee02081fa83fb01040fe43ad80860eb21d5c04307550ec602183b0875f010c1d743298c2e0ca2195c61706550cb630b832ca14f1824853462f8c2218ba8d5c04f2355468e30491a2a2b718548ad515f8c2a457a89cc0532271439e02190e68c8f191c00b51b7817a02248dac08b0aed365e6cb81871d0146ce2b7823f047a176c8d8c45b08ba00ca8d7c56f0ada023489351ad9faa3fec1828f12a357038c8d351a987260f128d3c08b017d469602780530535468e306860f1719468629b856f03f609d28cfc3dd085a109a8cec3d107aa0e5a8cdceed031a38327bccf551d3e0b447bc51639cde41bc211906a9c1f35cc0c38e0e8c471824311476ba2c61daa30ec6090c3946661f09096a1433a3c0c38daa8c3f182430f4e8d845a42826d4cda9030e3a32383c74b0e0d1b460c081871b5d188e31186d0a32f0b1c2ed51958c1e08b41ac8322a31b463402e432f851a0cba8c9c05d231a026a393c7270eee1ccc29246598eb2196402e51918e3a19fe3b2867e8ea31db43a885baa31f072c8c1d1830d0519d63b38674a31b460432b518b8d2e073a8c4c0f3025543f60b0813a8cc343f433046c78ec21b1a3a9c7610ea616ea35fc76d0d7d1c7e3ac871ea30f1a4c334c7650cd146160e5871f23071d6434b51818ece1982406c33b066e1f1a3f5c80d104e0d643f5486381da01ea42fc86310be01ea8bfc70f08d5196e02e865b0e4145f638f87590e151a7e3ac869ea2f721dc43c807aa2f3038c03d461b82da01ea24cd0970bca152430d44918922170c24c5177838214a28bac2c5058644aa8b9c60f06ba18da860d0c10e4d1c663b08718a117114c84547098e7a1c228b8c0ef00f545be37186d6a2db0aa414c516b85520a72889c60f06ba444a8b4c60f05720d6c19151678e6a149a8b2d0c50ed1458e3b68734a253185c2cf857707da0fac894832e8e071da43bb8702a2c3038405f5129858644a28afc56d0baa13f28aec583012642fa8adc3e708a6140427e50918c2e423c196909105860b148975159889e13ba345c7650d15455e34c912d8cb60172847c6170aea08f411f908e8d9b1d6436646cf8e621b3a88ac44f09451d062c786328ab31d042ac47758c2e176416182c5225a13fa327c64f0ed51ca621785a48ca718343ba87790ca6193c3b48729222a1524310511f8c1a0f7c2bf911ea2ab185c11c832aa2a708e42bb51518c2e08e42cf86410b9a0cba8a7c5c50bb2124a8a6c4cf0925452e3bb87268c73182c31c514980e601dc0ea46ff8dfe193c8a3c7350a5142ce2ca86388e77185c85946378bf618da328c6510e7545162c785fb0c65450e3188644a28317ac249513b89a2128a273c581227618ca271c4e300ee139a89fc45508ae00ca89ec617065d132e30b9124898b132c2e584c4a277442431051398a6614dc108473f8ca61cfc2ac472f8ca21cba89bc60b2266186c89ac7690ca61c9c3ba90aca2670f842ca860b0b4e16ac319844309dd44c63b68728a25f0fb4896c3eb006544ae1f483e50065110e2218728a2530b1401951278a6a14dc019512588b2144c27f51238bf218ca380c74b0e0144862be842f07ba024c1fb4745a12a1d12870c58921c1447e3bc864f0e521dd432987690c3616ac277511d8b1e18d63058634a237078410b511984720a72884d1090ee9445e2ac872d0e961d0288ac60d09de16ac30f511385720c8a888c54b0aae169413f8426a21f15e4886c6090c3518ce30586328dfb1dd43bb86fca2171c9c884c7770ed11ac63a586b0a20f0314061802700de04f2882c20f0b3a084a881c053041e1674867465b8e86196a880c38d07890bf6020821903b207ea179c2f30b8a0bf2051c03d04c6028a87fc67521fb1d9c34a50fb88b213e287cc0d1039143de07e80fb0bb543d6002800702f90c9e15e8326a1e70f3c22050f18b9a176426150ef894e12b42ed50ed807e059403d50eb8a6614e42bb50e983b207e2872c05521c9439e29a83aca1cb0e4c1e150e383be0902870c617046615da86dc05321b5437e029821d00f54376117858907ce15da86dc21300620f1a25ac4bb096a176a86cc3cf0889435e29986130bfe176a86ad0d3014a162413950d3807a028a34ec7670d39433e10c90cea1a30dfc1ba9000a19f014c0ec82128de31d9437846238ca61da431150cda19a188c3b486530da21d3c19185550b7543362a3854b0b760c8c3a987610da9432e07c8120a19301bc27250c788b2185427f83eb078943163bb86d0a18742a429250c18eee1cca221c64f0ef110f621e8073088542fe21683dd07ed423684684fea17b10b429450bb8c2e08cc1a4832aa173161c1a98276a16f0af417d50b589a21492859c329065617142b1862ea1631a0c3ac866ca15f18541f384fca15b182c2ca83e10c6616c427750ab8c2216141f3862f0b8613f2854d0950e65429e2f3858106821872852c60b0c6e18e42d385450c39428e3bc86d38eda1b4a850c2b70645427e2168524a13b182c39387290ca6193c3b487790c361514319509b8382149a84cc5df0afe187284bc60d089a13ba84ac7770ee9424e2f5862ea12313f42ec832ca11f13f4846c45f08c200ca845c50309ed) (ReplayFast.packedGroup 6 0x1db2962c1d703d14b0e12f81f8a58318942f583af082d4afe1a285810c414af60b391b8a57708cc19552b980e6075295bd1090c414ad6268810d2567112c23552b181ca02a2957c15d02814ab606f80c2a55719d43404e3b834638ea954c6c105ad4a9e15a92a5821a0b5a951c5df0c3d4a861a291d0a53f112c93751d18bca474294ec6650cf14a6e11c913ca53317cc88e5297856a0c2a92cc22924b1169e3bf87730c7244742a285a722194a562f785daa52701bc08e463786d218da948c2b50ea54276226909ca51f0cdc3a4528d86924882945c5e50c3d4a262a5861ca50f08bc14e5285845e15da941c6430a1546ce15e91b3064d4a068869109223949fe37b8778a4fb180c2ed527b8aa613ba93cc083006549de2cf8640a4eb1604886527389aa181a938c5df221947a62f391e8a4df049c936c4d3094549ae0ad813aa4d3180c29f5267857a0ca2932c37b0539498e11f832aa4c308e4907525f868649762f3861ea4b71c4c3035259815e16641455257832e066c7985255828603fc19452538cba1da2928c4a305fe181a927d1570391493632c866ca49701e403a84eaa4930e3424a51dd8bee4772923c0af0b32467a89dc44b227549162ef91c4a48715d413b524182c2050291fc21d042948f6038807503a948ee0b481d500e20c6291cc073075948de1e683aca46b11442495233874e123a918c06f088d48be15e82f6a45b477c320522b84d615da914c15d0275487e2ca90b3085a487c8cf52278cea1952912c06f09d542762f9909ca44742a4293522184660cb290fc1a10a51487615e85da85971bbc389875308d60b2c303521b8112031290cc233241d485e11e9215847e44fa909c08521a548460f98272a41b4834293520f868e0c9a8e7c391075542762f291cf213a13bc3bc9208a41b1cd4399864f212a44342a28632a417425427792098a9e18ca903c3b3094148161d9853ca4071de4327910ca403114c24751ffa21218728fec59d0a7947ee0ee81f6a3f3162c2bb51f7871a0f0a8fad1c5085a46268c48772a3e71c6c32f51f18b3617fc1e8853ca3df166c2ff853c816f08ec05b829ca3db04ec01380c4a3d744c427751e9868618728f3c39b23cb1b8402e51e382be04ea8f0c02f0789459e26891cf22cd477e2b5832aa3bb177c26b91cf0eba181a8edc29d053e08dc10951d98d76195a8ebc1650235475611c832ca3a743dc08d51d18b0218728e7d1310c9e12628e6c12d239719fc32651c98a02114c27b51c7a182149a8e2c57f2219470e2ef857f22b2442c88651c181c6030a888c3e12222425a8dfc4d70a4946f607681d4a36f06642945193895613a28c4c6510a494566227912987be13ba888c72d0e0e109a883c507075d435610f81fea19b0f8427742ad855e0ab403d50c78dde1caa846c4c50986117409d4e8d88b213da3bbc0e101851db61c683c68ecf0f7c84b4765806a464a3b0c23922511d7e2cc911089cf182427347598c1243323abc04f236d126630484988eab1854846474f807a43523a5c055218d0cbe30b832e8e93183c74647438092462239ec60d22b11c4602891068c6f182c31b4123807a048a087c037021d07ae01c81ea83db00e40f641e9807207a21cec03b07390e6e01d839a873f00ec1cf4099806a026204ac0350129025e01a8096813700d404d412d809204b2095c049025504c60248130825f01240974129809204a2089c037022502c602380b08167011c05940b5808e02d2102c04b0409081e02582068407012c1014115806e04521d0c03b074107be01c81ee8413012c1044111806e04421dac04d07690ede02683b6877701341dd43b9809a0ee237bc76d0e2119763bb865c8dd71d0c37546ab8e861aaa350c7430d4119963a186648d731d0c35c466f8e8619ba37ac7430ded192e3ac864a8dd31d6437446a98eb21aa2341c7590d0519de3ac86768dc71d6437a46c38dc61b0a357c6e30d5d1c6e39e871a8e2b1cf438a45598e961562398c74b0e911c4e3b0875e8d831d8436046ef8ec21c4a370c6e10ddd1c9637087248e1b1b8438646fb8dc21bea36fc7310dbd1aee39886ba8d5b1cc435646a38e621a8a324c7670c911b9e3b386e68d1b1d9c34646478eca191a36cc7650db11a963b286a48b771d5c2dd465f8eaa16ea32ec74f0b75017632f805c8caf197402e46558cae0172326c65500b9005e32680168c97192c00b46498c92005a36bc6d70dc61e0431a50b38c1642ca191c60f064518863048620a133182484c44ef8c1a13ba8d4c0552351469e02791a6a33b14d48ce50fd80a243f28b0c04f22c1446e029911aa2070864881510580a64412051c0e70145424e3089092a203015488051bb8b2a448a892c615224943ee30a90fa864f185c19350e9843243a2107c053041d084602982108427014c109421780a6085a1e3c055078d0f2e02a83ca878b01541e243c380aa0f0a1e4c055079119063098640842b014c10a41f9808207e227dc61509f513e630a84f889ff185427f44f78c2a13da27ec61509f9422e30a908aa157141485540a7807a029a052c03d01490e5e29a8396824300fc090411d807e047208dc03f0235030602780c0818b013c06245438a66150a865c03f219504f6028813c827f014409f414380a2050a0a0c0510281030e02780c2817b013c05e40bf809e)) (q (ReplayFast.packedGroup 6 0x175c2b7832d1a6233d469e828106025112532c5d70ade0cb42998d1319f633b468a8281063a2992653c5d70ade0d4c2c3827304ee50942e0862f0a6e329c17b81fb05fa01e499194292886511aa0dd41b1925511e68e8d31059e3252a14d429288634746ae8c9519ea342469e80db02a2012c18093caa8871814a1cccfb0b46346a653c5870ade0d4c13b80e504e650942e0862f0a6614dca1c943d28124cf41648027042602942059443194e181465854438ade159414c85d7065a510c3028d1319f633b468a8281060e511618e8a4ca887012468e8d5d1a9233d4684814b01b600ec18293caa8835094a1fccbf0c0a3332a1ec15b01f20472a1dc605197d2a8e1828aa2990750ec64582cd190550ee16782d119b550e603a81f5237150de69685231a6150d620580a4a86706140c08c8aa84b0e0ca12542fa85e1952a18c0d101b2316297ec67525f950be33a8114a85b14cc6608c4719023324662819307e623eaa12c58706a615bca12838104e5509e2448411076150962c385c106a618bca1294272857102c21e5429806e00ec64754278ade0e0413b54258702501417583532833507ca0c941b2816063c2d18cfca847007c02f80a4a8430baca02541f9992168c65e541d810603029f6c3d127d9506e2d18c84a83334b4649818f2815334e66994179ac6148c6b55415992a148c64954138302331263fcc91093e31faa08cd61281f168c685540d8a66306aa05c533127150260b191b8a32304ac8c884dca787056c9e154078d2619fc09454058a6e4f4aa01c5331265500669093ff8c0a359a9fec41727f7009c05253f9829204aa9fbc04d009232b29fac53317e94fce2e485d50a6614d41e284c8a7e314cc29b8212a18f431c23553ef8a6a11ec1d753ed8a6614d425583c6a7d710141e983aca7d30c1464f53e78a2e4f961eb92e6a7c705948dc53e180ba1b841d048c58a6623129efc3d301d2101c22353dd98ba063464c53db999e060c62e53d984260a62991c0e9264547668ec82a6a7af0bf414c53d581d210fa9e9c22103f54f4665f8cb905a232026abcd571ad6127c65a53cf88fe4af29e6c0ef0889196e32d84dca797195c9e4c6cf062d4f1e2ad856305394f160f082c6a5f7058497d53c381f2046a9e0c4b90982176a9dfc21d04254ef607c815b027d4eee0ec81f6a773039c86953b785123f5296bc44f25ad4ed617e853ea767058c08d4a6b886a10c45354ea39b76061c75153b18b1209e29d7cdf51f7a092480653ad89ae4d662f993590a4d4eae028804f03794ea63ba93a4a74f193c8e253a5a74644f23bac5d90ee94e8e2ba823d047e1d5292dd25b0ef54e862fd8634a73f0f9c27b539d8a66180c94a539b892a1044249529588a24a529ccc75b0c0d4e5e8ff8632a72b113c885539382ba04f2847c5d909e2423c89e510ba21a442c86650c1a18246fa9c8d25b0e6d46de21883e10b2215e488687710ee61c1c32891b7084d4e3e016820ea71b1444320538b8bfe1f829c4c15f02814e1e037813a8eeb13fc1f68774a31719648c544cb899615d489e53858a0e424a9c1c50321254e061f39124a6ff198c04a537d81a60a9c04a91810d694dee84a936c8d7f1afc3ae53798c6a154419144658d821c4c3a982d708ca181a9bbc6030a794dd615a865ca6e71c1c2125371a19a1cbc3b98620a6df08ac191536d8b1e4dae2f98632a6d309cc13c82af014948562ec9343242a0cb29b3c3e707d60eb29b2c3a7072d4d8e2e682f4a6c30af485b82f502ca04723a6c57924e11abe357874ca6bf09ec13b81f3046a00ca9aec33d0c414d6e2f383370c394d6685486328e8b1d1431953578af2179c8865355886a14928d9c61723654d4e2f2910ca59700b4013813525954d4687b933ca69f04fc9a6c10101fe176a338c6fb0ce14d2e106859d05314d26999864ca68f156c2b4841a884310842b08418a68b10542018576a6870b0c11e832ca683043c99fc3170d9e19ea98bc38b02224c5c1cd533d82c6047299dc6a30dd94ce614a9318a66f057c10e8318a66b0c1c10353338cfe1a940948203032a09f405e5331806a0354326532f81a200d402480f30caa19d4995532d8ac615d420e532b831a0442994c0f503020442344c6fb0d111fa602680491e791f862cd86408fbb1fa43f0835d0fb9199e1cd86e10ccd4c9e03a84e8a64b03bc22353238816111a990c0e908894c7e0948013040547261f391c8a63b16f42e58492a637156c2b4841ca633162494253178dc219f298ac16b09d14c4e03c807108894c462b0857504e54c3e2c3930d8bda18ba206c3fd081a15da985c0390092052c896530982a603cc24f812c890311c424085daa60f0b0418c530581e60442981c1dd03f54c06172811aa5ff086410752fd821e003404a52fb896204fa97cc49b09c94bde0718440a5eb03d40c38110a5e712f41e152f1860a075c10352ef80fa02cc04b866ba30219aa976c10f255604aa975c38d075d4ba623f811ca5cf1114972c06f09d14b8e04180dd017d4b862d785b7214718d48518322a5bf021407480a4a5bb087c0fd52db844207e296cc459098d4b5e2fa84d5094116ce2d98322a5ab03340658f66a5a7020405952d181b2033c71a52cf806e00ec01c8ea6a59b3dac810852320394b2e8d884c6a59317342ec84c6a58f040c019476d879a) (q (ReplayFast.packedGroup 6 0x53ce6e89477201553c675b8037009a53bc06c86550dce009ca7852f99d6e00dc02694ef25723d8406c86550dce009c97c948907aa400ca78c38b294e0e7297cc073009a53bc75b92b91ec2036407892f91e265394675846309d54be602694ef1d6e00dc95c8f6101b244b433c864d0cfe065c994874308c64be295cd4ef1d6e00dc010801b02d6536c80394f11e260124a799005201a53d495c945d00f6374406380df2662393c334842300fa02cc0d49000a57305ac95c54f5832a06bc72780cf0102108ca45866d016553ce80683d102d6464aa78c16b29e240141e884b109d153c6a6d900702d653bc75b803701e2008400d802f009a463480183d529ca517403d8dd1018e01fca458ceb0cc6118c04b94ed87e20eaa8c6c04d006e53b46e8818700fe03548c6949ea9db05ac01b802701ca53b40ea9465032a393c067948b0cda4b4aa6dc3d729b553be75b81511ff6053ca5454ed8846403472781b1017d53ae1e19004a9d3061c6e854e781d2102c96f874e84f7119ca518411200509c6138856304f553960108181030e3d846e8815d28b9535ea2d842329ad538e01b8027030e3744a3280a51c9e0fc40679474a9c34014979900ca9bf12bc80654dd89620f0aa6dc16b01da5222a3cc02f28f24032a6cc06f0631535e0ca94aaa9ab008400d80c700f605b4a69cffb06064002a68c40b2015533e33f812ca99b04b4a65c689076d53266e884112015531e01390d2a98b05b418c54c389360f0aa60c523200e0f3c1e154bf830e526aa5ec1871ba20394a5dc411014952dea5b8dd0a80f501c0e454b98042006c1e98862a96f0fc4a5ac0e5014952ce0d6900ca963043c87f81c8a95f037c05f54ad81ca434aa55c0bf1c9d52a61c18f60a94f0fc41f994a5814a3742a51c46308ce0eac80154a1871a0f341d5549f81aa0fcc04b549d8c0a5262a4dc07f012d52661c18ffaa31f05240cb918f0255525e22984fca92b1b3c343549387a20f0aa48c08301ba0292a47c0f9027d1f0e22984f88f831f0c3e0807aa91b0f5c274548b809a1962a44c01b004201eaa43c1dd058d0bb687b811c85bb0bb416e85daa5fb460497e548580de01cc274845109d5520e0248197249d52069a69454a8ff0f5ca3ec0ed087d51ee1c783aca8f312ac1e15477882211ec1d55475809a0e2c8f3547385ba07ea994c14f265151c604280870aed51be1eb8161095e1392a36c037039e1a5434b86750cb2001c088546b851202c29ddc219277551a621180b2a8cf01d40a04ceb806e33aaa32c1ab25c5518e1c583b4a8c30374869545f88a21332a2ec03d01ca01ea987c3d7087d1bce37386f286ab0d54987428d851a0a442bb545b893e04aaa2cc0f505a2043aa2bc249013151560b084af0279514e3568206a8a301cc03883af006207eaa27c303062d513601580c0a19301cc86441ed83ae07b237ac6f5225a000c1dd544b81120a3406051f7879a47daa24c28f042200a40605447807644b2a22c3d3080a12241d55443810202c2177c2ef09164f8aa20c181030a3622a1fc1fb04e550de0c2943699b315bca1f4c839906336468982d3190d31de0658c76a87f09e48738276a87311fca1e542d859e05440875429828e03cc094542586020c5aa0dc53315f54cd600981e89a030b4c9624cf582ae053c64a4ceba25a19e40884001800233ac99a8d0119ea502a96ec0dd010602f267ac58706a617043178185264633d2680d3350bae0d4c2c385c10c5e0004a12825f05ea502ca198d01030a4f3c96e533580020d4ca0592e9830a060c6285107808200f413c4ceb800250942c385c106a618bc2b7940b286634048838277030a01cc67e92e9014a102c67552e980ee009c08e847f25bb1814698510786a60004a05943300ee01cca1285870b82175c0c2818318a2097c17a811b2372009c9c280a49a0306146894a6581a2231603f8094800350942c385c106a629943178d010002329c1c288c4a1cf14dc96e4d018b0e17041a9862f14ca0004653856f04ee4c8ca05941b031233d667e8ceb8b4634b2462c5d70b820bdc65f8cc11902062416788c4994f059c23f84ea800314d42c385c106a618bc5328ca7284a15bc2eb853700e601dc03c800119d609dc13980a503f6009c97482f699d70f5c1e880790a6e090c1c28cbf198233146648cc7009a33ac961942d188e11fc06a83f3287a327c0a5818b0ec933ae6608cbf0bae170417a8cb9279e0b3464081891189000653283d100f214d42c385c106a618bc65394250ade175c29b83f100020bdc0fd8273070a331466393d119720e2c12181ef26760e72000c06500da14d42c385c106a618bc5328ca70ada0f5c20d809f224e03c428384e307a201e403b8073284a175c29b93cf287a0bd496194390b921754266849b0a6614dc109856f0aca0a642eb832d070e07540d78195000233f46808c6d19d60c04144944480034fdc69e90e7029604ac67a8687007600043568d37266a33ba873c5a3195d34f606d80cd18ed33d689685a30d0a04ac6574ca787aa441c1d64a6586a6161c2e0862f284a29946538ced870a50fa653c56f0bae14dc29a85c104ee09cc208942721ce0bdc03c81fa94cb50942c385c106a615942ea856f0a6614dca20838504ee09cc0728ca7270a12540528163004e020c08d928703ea084453286051a12) (ReplayFast.packedGroup 6 0x462c01d9003013603e478981331ec204d4a64518b805e026c0998f6101b203e47898149032e0124078864d225a19fc34c812b0936462c80283c307a2402429181cca35b0f4403d518b813603e478980f102663d840a481970cfe04ac24d812928b640240b3900106063fec18c811709c5079e0409468826b060c01a80d90292520a099c09b0042058c0999007026a5224a2e8dd101f23c4c06f8e4f034601fc01a80c70092079c80294690cda402c32c814d194e40220f3c0f91e26068c01a804901e200bc0f39009029a4ae20f3cca7201504d604d80f91e2604d40a59498826b04d480483d1200a0f54801803b00e604cc803809b02c60754a7a900c826b01cc09990070136058c07c8f130092009c016802f029a079c80283cd200600ec39281350936403497c864d0cd207540d78e4f2002510c13e820f010251ac7ea4135807603e4789814d009203c40958685026a44b20f3c09b01f23c4c0a680730266401c078802703ce19fca2d8725832a068ca5541e783ce400c07c8f13029a01cc0248027266253b20f3c0f91e26127c0a6807301e2009c1c581e70de219fca6b83ba83cf00ec07c8f13029a01243268135a8f24032099c09b02c603e478980f10042006ca6d80ed2972402403d9003029a0f3c802849f071607540ca94cb28b5026e07880270042006c75b803729de026c8048725235a04cc0ae8135200e03b4a5c807b20060f3c2339005009a51d467583f1030e529209ac7250266057404d90091d6e04d4233900303ce013402390051c9e0f343c8c0df2911079e0138eb70266026c804813508ce400c80594bd235a53bc01b802f0caa46040f3807301ca528c6e8827b87e2526a0f3ceb701e2009c39281330136402409a84672006402ca5e94ef235a00dc8968679021e0b2432a91810c9a1a94334815d0042006c016807b29760f346e8900500fe025412181f71f4a0b440f38ffb21a209ec72781ab017a09f410293371fa909ee0d39468826b04cc8d6872529de3adc01b8027026a53940c380731ba2402ca5a946529760fc47279003008e4f8209ac725026605748d694ef1d6e03c40138021003633ac088804d008e00140058679200a393c33286eb01be01ec1e69003293e52dc1cd4133a35a1c9404d900929de3adc7b081810266401c29181352006119ca364135830203c409a8ceb009a401480684bd23ed04d62918181006e04d41e69005009a462a09ad00b030200dc01794a304f60fc46e8807f012e198ca4594e082673adc3928f61030246b404d900929de00dc078802f0266374403f879107a604d432a8ceb230253dca5141358042006c017804d008e401472780e3078604d403d4791a35a1c94080809b201253bc75b80f10042006c017900308ce33ac02680470f2240147278495079e038c2de807b25e64b2c1e141339d6e1c947b08181235a026c80494ef01e2009c010801b01d2530c801846719d6013402390051c9e0f3c03d8133017d530e07494f2a953032c0688e4f261237428d6c0c70e4a008400d91ad00f605747b080cb01a2393c6e89309201946b603b80270e4a46b46e880c7201a4c2472780cb1ec252760d681d4a61306c497151ad818e03440648f611c9e06ac05f472581364024a778eb701e200bc7898049293a46b4801846719d61c9424d849f201a401497cc3c3079e530c8034725822219f439286730cfe1d0c26e8605038652a47fd51ada93a3c4c024809b201253bc75b803701e24c248d68f6129f2044497c8673200e19fca788742a9f353e4984804929fa53eaa7cc049006e0f4c80380d929f153f68058037005e528c13d83f1080a374480380d12662522c3788663012e00441db54fba016118c0248037005e40141e694a104f610146e8900701a253e6291918aa61300bc24d849f200a0f341e151ad804e46b46e880e529a946b68d69005079a5274789804901364024a778eb7006e03c401786051ff605a4a4480c701be19546758e4f230253e28d6d49d1e26012404d900929de3adc0788027005e53ec8d693090d0219fc33a8111201652ec6e89331200e0f4c20294a2a9e7009ca7951ad9e2646b41d9802d220a084c29e85cd0b96040a8d6cfd5235a0c1c86854fb806e03c40178073018e039406f948b19d63744727866329f3528c03e94f787e2025aa4eceb7030252747b054f3880e0292a4ec09b293a4022a76cdd129ab52ec80554c381b251e47b052f981b24be2a3cc0d5019e374472781af25c54be6291865aa573193433f8cffa98604aa04dc09b200a0f44a3c409ba5723d84a778eb701e2009c026809b200e0f5ca798cff1e260584a4480c719d6118ca37900c99ff009c75b92b91ec2026c80394f307ae53bc0788021003600b467e8cff29e24be406380d129aa032c03d8dd10252393c0b686870d023fec3568675021e0b241688fa503ee0964a0e827d29ee0a54a7654f787ae103421f52f9a5723d8404d900729e2009c75b94f325f153c60ca94f0a9e706346e8900b286b03a4a1a54f1804e066472780e3017d53b61048fd4a5f30134a778eb7006e4ae49278f6081370134a778eb7006e4ae47b080d9225a19e4a45866301e200bc97c807700de05b47fd94f1200653cc675809b08c653b2a79c18d29e5026e95c8f6101b253bc75b80f1005a00bc08782c905a23e940fb82430136)))) (q (q (ReplayFast.packedGroup 6 0xf0401954f18ad213faa77c1610279348e6918d1f0cb940de8228ecd08ce40daa76c27729220a5aa75c27729224a1aa73c5d909f9539614c91610541538e87890fd09995386161913ca3d7448c22791eb0ef14d8e2de9362a42308c490854df8b3a14faa6ec239064d536e07c813ca9af4e240a0815b05ed53561f384faa25f1764160912f09fd534627c84fb08c20fb401954c988be0fac27b54c3872a47ba8b4c61d22ca45a2a60c0a7010a0caa8ffd1ff0c694a3e9ad9165251d4dbe15b833326dd480e2bc9202a97b1714946523788a248da37ac04d0de94d060a89340a5831614960526f8bfa49ba36bc5fb0dad513e0a4944ea00b17cc802532f82924cba935c0f924d54b862a692e0a53f17f494f51a18aba4682a59c2b9296504b60a6812ca8ef0544a3b486380a2218aa2cc15128b1079e06781e6a8af034ca2b545b829a516a8c6c3eb231951260709448a657053c99552ef81924bba3f0c5ff0fc1529e0b094a6a97305aca46500387d2400aa39c22128e533662ae8cd894cb060c53252f3879e4bca961c21f25854b5606792d4a5a3036c9684743828e1d0a091c163024551860419460a8970384a2552eb879a4baaa0ec0dd28394fbe1ea93eea70b16149c254b7879e46a2881c1d9220544061e69100a1d3010487446d786ba1b5c88954b384560d741915203a4064e829d2c2c1274952ae11782988a8b15142a590a28fc3145c3f0461b8446186aa54c21f03ed529e259813ea933036c326533b81d202a21d0c0a521a60fc412183a12676526223cc479091a176a096c49f01ee04b2a52c6030a81528e016813ea933075c0f5548381c20304a2591b4a8f308ec14a91b48dd300ec374865900160e6aa3bc2d1022951b633081cea8d71a540e454698332510aa22c55b0ad609ca35cc6b90d314e9615f8032a5ff076497f531d887a141c3225237a63a124491b84c890c70574431521d8c2e4872982c0e10ead0fd61ee83f4a4a747a415a9252a5cb0f3c1e2429f80e64b9214bc29f0ad60a5a53ac59f0b3629d24d0c9a117a7145c5e952f9845e0aa49e382768f031e0431c52cb89f613f422c8520a5730df417b4dd19ba2105a20cd2eb0831463e29a83aea31b117c27e518b8bb2423c9d250d18af24d6a802c5df272d400e04f8fd5846a0232746c10d1da939f673e9085084641fa6e8c58921a61082392c5131d1904ce0a39304826304749ce811a8137026c099900502623c4c25e900c813700bc04d8079026653aa1d5c02f29b904ce1d581311e2603e475b809b00e2009c0998fd504321c940c081871ec2402c6e894bd29ce400c80394e308ce46348044725a01a04c478980f91d6e00dc02683ab013604cc7ea82191f4a08747fd94590cf244b4a548f61035a1c92099c09b00e2009c0998e4f21a202fa8abc24303f943460988f1303624032099c1311e2604cc86880cb29663d82868c19502623c4c040804d075603e475b80370cb219b4a359000826704c478980f91d6e04cc0c090d0826704c4789804d075603e475b803701361c947b0819901961964331866d026543467b08725a47a026a1d5c1311e2603e475b809b00ea01e40a9900929be13a213dc66d288504c6098809b00f2126c03a827b09d2402213dc1310936026c03c802f093e53aa104c07d041104c61d581308413032404b413184f63d8404d80f1200e08240a3814b029a3adc7fd9009043a3f5439290d1034a0c1c0984725813608847d2821d1faa01c403c8027005e1a1c34086a30dce1c9480194a7074207b423182c928111c9624183ae8413012404d807101e2009c104872502561a1433f9447266253b48014725813601c4013872484b309642bb4209813601c4078802701aa033c6e88e4f25c6434ca48819504860fc409586870d021a8c37382091faa08647d2900b2976400c00ac39d002a07aa104c0f1019e393c06a8dd125c6065409586870d5a4004183809b00e2507413e8208a19300dc8964cff83ae080a13dc27b200e0eae989809a84f701240a480f1032e4fe43428cff0d02460404d8079005e03648c785232012402ca23900328ee11ec6e8827b075533fe04d8071004e060c6e8900b29aa0294801840b0076401c06c912c82670204038807903ce401c21f83f1012e53446e8409b81e2026c07c8f13009204cc7b081970292462c80391571c9e032c67f9009259603a46e880352192472c9fc50c98936432423f900a99ff4be40998f6122ae393c065918b200e026c07c8f130292065c02480f1005e4ae4802900b288a400ca23868519fd4ae60998f6122ae393c065809b01f23c4c0a48197009203c4a2d8685288e4ae480152f982663d848ab8e4f0196462c803809b01f23c4c0a48197009203c41e783d707a64014804900328b6511c3425157a316401c07191571ba25344a4851578136462c80392cb20124ae480180f91e2604cc7b08149032e0124078802f01a2060c8ab81cb288e1a14095945b0936530480252cb8042006c0b383d700f5455e95c90030076026c07c8f1302663d840a4804922ad4ae68c59007013600bca22900aa31704cc7b0809b01f23c4c01381351ba2462c01d900325720374a6a52b9a316000c04d81331ec2036407c8f13032e393c95c900503ce108c33686e307694ae68c5803b2006026c01783cd25720eac244900aa573) (ReplayFast.packedGroup 6 0x2e4c66584d3169a2d042bc910d0ede1da48a589a11695134e3ac8b9106b60d642698a95186e27346659555182e167c5c98c25089a17fcac68be50e564332269c75917220d6c6658b9313962f4cad8955508c6138c15c85f70c1e1784adf876f182a112c26987530a1635925e9c5e10fc24e2c2cd85ff0af244343b787692b1a2f4a4e5c5e1137e15e4886876f0ed2452c4d089ca99972e4c6658b4d168242745a74ccb97260d74aca8c26972717843228b93169a34fcadd4b938c8a2e4c1ad8ccb139a14549c58c36999749b428a938b0bc2183c15c85f708c6138cadf876f0dde24cc19e8c150896134c697875306fa54e466555bf8bc2563c499526d86b626e422595bf0ede1c6438994f7060649b2adfc5e12b1e2242addd58f11ad2e4e5c98b4d06b60d741ac89cd1872555454a4b93972655a49c6859b169656c61ac8a92972717845c98b4f251317cc2bc910d0ed2468e84a87409727118c1ad835d1726273a87dd34d02852e4e2898b3988b213fc8d190fa94531b4c327928906451d665c98a2916721914ac88b4b126630dc19e87591829564622c938d0a2253c28d1c3e70a1d2ce630784630c8a4e2c288851509c62ce45a691a3182d2ce69c585150a221784ac888d716721dbcac75591ab220cf43ac816f1371564623184e30c1e247c8f98890a37716545f24b93972656c45c08b950bc246ec2cd85ff2b22443a8ddc4632b62138c5ca8b81161218245cb91bb16d556c65148b930c8a14449c551bb89a6112c2fb91bb0ef61c643898d3b2b62128aa86c15f027d480e2c792029a77178469d51d1a19e0a628d1d1f3139934fe3b78b4b16734e2c2cd85ff0a22563459c4a29a3461784231850b1a7e5434514844d2b7e17dc3a9876f23a205dc8878b94a3a3443c49a4a29aa1a118c2858c251712249c5a091d1067a28a4827834f06ee2bac1889032aa1b56eca8695bf91ae56f60bb8b08ab772e2415c8b40a2e745cc9bc877b0a9a1d4aadcc5792b6f443493dc76f0ed21d4c8a5927aa3a308ac19d91d122ca0c8aa86c5e105722e542bc910d0ed2452ca8649a1889a4e2c2cd85ff2b1a43344d055b5824256ce1628328ab630bfca7b55af8d7a0b5a392c3e70a0a1c92a89c3dd2a2534ee22584d31a761d4a265c5130eea132aad6c515275147ce15c84d3089617dc2f0835b24de34ec8f955ab8b1e448a9bcc60d0c661dec9bc87788e930d7c3a442d9856e0b62ab3c5852acd56a619a833913d1569e2fa95a4a1470d842cb822d214556962f0844b09a619748bf55a38ea61cac27755a18aea0a72acfc7790da64dbaacec59907ba1cfaa9dc3e12a75460e8c1812eab3715ac13b50058b024012accd10d0c3e16044f48343114d565e2ca8632ab2b05dc49b5593923e229c46090a712661dbc2cd958cab2356343b7551f8bc22bd460a810d2a3d563e19e861eab1b17d4269844b0e3248142504d2f8bc2112c26985f51a5e1d4aac5c35f015e39aa8e8c33b23a15626a7b8c14a893086ca24558786be4a3aabfc21b056126860bc89a0957755fc55d558583ba176aac1c62d205156062ba83eb07da441c019557f885e2b2aabec0a7010e13f2abdc6010bb555e628890faaaef144c87d5575845645a2ab9c043007e40daab8c2e10bb555be22c851109fd55b60c08ed4aad7010401f82faaad3167c9c6c6012719536e0ad94daaacf141431753798ea644c493d45bb8c1616ea22fd15f08be13f2970c6d525c116ee2aa85bb0ea645bc970c77b26f115562aa92e0aacb01f40648098aac70f5427555618b861332aafc4c7098a116c1e2555d8c26167c8a9552f8c26167c86e458392ca160c4bc4bd3a2962f4aa86cb8923322daa607c5152a192f4e607919917a5117e22f84612a5e15da8e3d1c72331556e1e0853ca18310c48609198a6eb17dc9ba55598b3614f2942c58700024a12aabd05b0c5a420aaaac6010b3e554e28b8640aaa31804261554f81be1d5aaa6c05f0065547e225951eaa9701548d893c102055526a3880a6aa8f44bcaa2c56d0bb51d6615c85e50eb144be15f912eaa874e942ed475988961d62aa0c17902de24baa9fc1871b6d54f608687f4aa7716642ac47598bfa1d62a9cc18108d554de02980550a851aae2ba82748407080c3558684aa6b01e410844658bee11922abc3df07ed119615a84648517066427785570515347e15a8d1eaa67461c0e5446d806e00ec23653fb80de4feaa98d0f70241465e0178031232d54be11d8237006554b621783f4aa570414235552988ce3e7238ac7150cbd347e68f8464a9ef1784a7b5527875e1082a92c02702391abe35785a4aa471b7c34354ed82ee271aa75c22f29da53ac8818272aa43166c2ff853eaa3f134c23544658bc2119213cc5610aea09e220cc421079a1062a8ec041007a09c2a8dc16f02f224b2948c2010a7d49b62fa926c8b0717dc94842518126160c1285519843e07e2a8bceb9030e374aa8aced71be606347c155138b061562a88c1931f05543e1c783ee8e53164439453a3a7461dd4196550da27a15ac2ba86410b9613faa85cec1030e3762a84c401082615daa83cde303063dcaa82cf770306379aa81d471014954063349498a9ff039c05454fd8ab615a420b54fb87aa0ebaa7cce651f06067479554f78bea134c30354f59ed6060476054f39d9a061c6f343c180aa)) (q (ReplayFast.packedGroup 6 0xc442f182d705aa0c2c184860709aa089c33d8687026605bc3a1422783ae5602100d57506620d7415c85f7093a4b8438986c70d822d3485185bb08ca089c18686d70622178c16b830b0612181c100854509aa29dc5eb937717d9151615c835d0a8a165431a877d0e021c1c8ad8723112e23f40d1919e8e471c8c4cc46d7a4fa25ac463430d936a05bc48c42278b1e2a241a78a852aea0cc41ae82b90bee127497087130d8e1b045a68545214616ec36b8635044e1df43bf87010ca2456c53782a9061a2edca7391bb17ad0c3628991250ad20df414c830d036d2ede2fb8bb7118e24948ddc3110bc649ca5dbc5f723760c442f182d70c0e061c26a90bf176d46ee5608ae7085a2b6e26a852494df22cc53b8a4914de0c442f1872305ad2a26542957506620d7415c85f7093a2d342a285bb1432165431a877d0efe1c04328915b142210b445589e393c642fa542d57506620d7415c85f7093a4b8438986c7169a428c2dd8465150a287c1a782a9045e2b6c18885e30612181c10084d505322a245fb449d8b760cc424e8b4d15ee0cc41a78a33045646ec36b51ff86ba539c2ca86350ef21b4ca5991feaaeb0cc4a7b54e795a20d3c50c496ba4fa25aaa59c33129660d3ca7388aaa4fb0d3c93e88aaa3ff2bbc0bb88c6a29b440424a4b4d8bee2d32665d22702252d362ef91fe893b178c24e49e78a061f0a4f1c1830a511c8e0c390be8b770cc4232835306a216ec2f195750e46114c4f145bb86a20d4c19885bb0e46279c45481771455279e1ae8cca8e4753dc4f38177113516ee19885f706ba0ae42dd844925c21c4c36087230a0617ac4f1831105ae181c082914c93c7140c1a8835306620d745a6822b13d2278c8578431087a41b2391c33106a20d4c232957506a611941ae8ccb1439127619885f706ba0ae42dd92e10e261b1c36090a308ca0c4416b82d50c0e0c2c1848147093a075c26e87232b031ab41025575958a55d44f244658c62119432255758456165436b446589a60cc41a9835108ca135c1ae92990ef21dfc36986512966278ca8fc4310a4953de1158b4ca9cf52cc0bb8a2ca9bf17dc8ff496b82de25aa511c5e10572288a93ec16f129526660b78998a3ff0ae41ae85450c3a49f48ff54d9866a29229bbc60329bd4a9e03894d8a54b180c1df84c284a7094c1308576a5430fb40525259854a496294fc603098d4a262f09288a52f4dec3b4529186224a5a8ffc54523fd49f63b48551218a444a7fec513172718548978b929a3f178493e4c97845a188a612c76f221d2e4e2998b92982f16749bb4a95885e241a4dfc177137d2a262b4912494470c44086833505ad26e607f81428c47188c1914763867655d2361c5690535160e2cd85ff2521134e2698b488aab0d1c93344d389a6178423185f7254a190ca738331068e155457b893506220ad408682d70d7a160c2858c250c1a113464b4583a54a190c2aa8c3709a6539c1a392a50c86155457b83110bc20ad41988935021a0b5c36187632716144460b4555a54a15549c584d329ce0d241a383310bc256643b78af50d82178418882b505ae043449945558bc2134ca73834706924a9432185552b321dbc2c184630a16182426994e7068e0cc41bb89b915e9160e26994e7254a190c2aa84630a1618241a48347066217842cd85ff06ee56643b787692b1a452c4dc88c115d62b8422684ef02e2145c2a98582937317dc1888d1e8aab134ca738349068e0cc495285150a2215544dc8a890ede18242fb85e10c3a4a842a389e9114e288c15a8a9495131784360871915ea4a7c18892a69373134ca738349068e4a942f0859b0bfe0dec1bb95990ede56345708a2313722a24152831106ca3ff22aad2a509a6539c1a483470aaa14442f095990ede1c4c57a83112b111556952859f09a61444a738349068e17fc2aa54e789a642eca7354eb8ab653aa8b5c59f22d553ae98d841f07a61112950d0a72542230294fc891253e247aa73d4f709a64a9432194e708c656d428594eb14662bdc49a810d067e3b5aa75d4e709a617dc2f08329056653ac61054e789a64a9432184632a3e143c19583290aea539aa8fc4d329ee4a9432183e706560ca4ab7856b0b9a30cc2f09599186256043b74555ab2615543b786ef2a3e5606ac68c12a9ef499c26954eb889a4dd630695b8a54b4a9461a52a980de0ac2952d2a52176134a952c645254a134c231834b2b6a4dd4548836712622bcc9548a30a6eb134c1a59154a553043419f8ecea54b134c3228d238696499a64bd3751a464f8c64b527d86220ad41a192a4a4db0c44a82520582d207528b9c051009e06ca60bd4f7182d4276954876e8aab497c57944d38aaa134c3218c349a7f161c5e9430d840204941864555972215546108177126134be22682b90c1e45ca2aac5551691332eacf92989727116493e44f787ce1414ab385c309ed15565c98b9108ca0cd4498446586220d7415c85f30c1e4b842aa846497272bcc5c98c3097cb0ce4a594b9397220d7415c85f30c1e134c30884630bda0d445c98a310b0e24c45f284e325321dec69d8c1297cb14cc30184590bb60afc160886b2b0205bc89289c897a70aa4a754b93972208ac4988339169b163c36b4a95821a56924e6c13703a206da4e5c10d0cba56ba4d0c42f16d51d661ee92050849134e2f087591722) (q (ReplayFast.packedGroup 6 0x193c3b18920931f135c2cd85bd1716144428a8b83131e563439b927d0a4d19f61f384fe893348949c59206873b494c26b839d238e49ba1cec5ed08d2135c2f682c90bba1da48a5876f0dde11342358181073911a62bc9352873b113424c876709de1dbc1f186ef08d211ac07a814f0cfa0e72903d253240d4b860848b42a50b070446c5225a44a04245a8527d838223b2939d20f0ad61902912c5c5244a2e62937cb6d02122c8a604c4af09c52e6e1eb93cc8bdb17b42f78c091736494e2e29225868e0ca25cdcb5302122e6a906c95b054a252a903cb5502122e728ffc5910b2629e288fc8e9021223522a2c54526d916c62f284d70be648322d3d11f0b4e447439785b1225147ce21e9086a37714548e4519b886215e4292876b2219431e8cc810d089a431a8cac353270546462869086a31316ac886516587ce55ba354c6830d524c7a86ec07d0161426e12e93baa12f0f54021804f01c2186a6b2c0271ab701bc08d4c3f89aa47d260fc77123892f960738420933b113c866495da1fe0452429c0f319d51d8e2f2958e8ebb185486e4753831a544211ec23d29c11d4630892848e2f0774a3946e580964d22165c5e305951b862f3925285ab0aa416a46bf8b0e424a323c335067227ba311d19b1f411526045950e8a630d6c4ae452f889a49ec30e85470a921d4c3959096838f16043b14109838e042422586e10c46178426984d70a5e14c428a86472b1e1dcc328816f0a4a10c44ce46478c46042422589208a63042422586e10c464e2c60d452f8c460424225844d18210c4e0ef8216838f04242258623183e1b82084c5e10bee0ae432386190dc2188c23184d309c6135c38b85470a5e14c46b2910d0a1e1dbc3b983f10dde1c64389865108da11ac234860706260e7437286e702121afc0ba86551272071c21c852c8213248442981088e2f17843078be48c8f1c5c370862308c6134c27184d70c86191c60e47178bee1b8430782b90bc21d4438b862309a6135c60f864324de1d740bb8c3b13a630be615859b0bfe14543204c1f8c8630723aec175127d191e2a986e10c1e30ec2cd85ff1ad256348f9872b13a61cf428a8c2a82eb17fc9039558821304240ba86468dc31d7422586e097f7141443cc58514511d762f085f70572183c3ae8753184a21e23aec46309a6135c31184e30eba08045e18435087a356a3aec4d309ae188c23184e30c8a359428285530dc208043ae8c2d22621cf243cc201187e134c26b85e10bee183c15c87530e6e080443c9355178521e615c85e10c1e17dc3a884d30ebb135c2f085f70eba181c188820115fa17b41a89567127a05dc61646e18402188c60f46bf809a012425246238dc21afc311851108c62ce2370c6430d7f191437086bf10f12756039922490f308040b789d48d7f1b8410084d309ae1afc57e8623040217b443c88771ffa30f2514c3512619288e9c885248dc3080449e46238dc2178451184d309ae2fec31182b914520d6c4e2899f2b1e10c48c44a2982de27144cf833d086228a4384c7350a49188e5fd8a230dc21c24aaa87e10c460d6454646238bc20ae4546822d0c4630ba845d16517ad2fee321870894471b844944623867a15e431146e182ee2fec38481790c861b8444b470984021c2461646bf8bc217dc1888a230d7e181a525c35914951c2610086b382ee24f2214c4290e121aca69dc6130c02176c26690f102c234be9a6813a97f717842fb844d0c1e0ae45fd85472b6d2fee2268be58ea63092370c517271630ea33ec6e10cfa043a5ebc2b923292ee607992ec976f08b419147298af61ca25d4d08b0ac2424a5c9cbfb09aa2fc25a6c231041d2b8e1c683ac95b313545fb4abd8862169255cc5952a252a2629284d512492a1630a85330b3a437253bc4310a5129be21585248d731ae40e449e382da0e1a100c201228516ee0a69190823317bc247849307520462113c569083d0806100835d13c64e142c792990efa1dfc38087310ca2089c2dd8a6f11f21e6c3cb857b07be10d42d283f70a4a14a40bc80d309b6493a537c9310b7705dc113c5bb125229bc1ae92990efe19443be87010402278c9c285bb177215ec1138bda94df16ec61049e393c629bc0bb891494df278c2dd8bfc93c716ec26984d70bc217dc1ae92990efe1944697951f17b516ee10085bb12d7114c2818723a126158427e45bb840216ec39190ab12d5266621a917692d70d7448a8c0113c64a643bf865122ee26c2391c20121560d7494c87790da616ec10085f7057224545f2896b0bda1c8c60084d51331278e218843517412666423884517e6144c5c98c068e474a643bf865118022ebc50e8d3f13321c8a4b5c35d25321de4369891517ca08042fb82b9143a34fc56c83350e47428c54045bb8b76134c10084d706ba4a643bf86510bc217dc3bd87130c0e0c444b585ed2ace1c8a4ccc435030a14b24b5c8c32136259a2ddc2010b7617b4ab384d306ba4a643bf865109ae1c8e29286d7886210d45d44635886a2ae22ddc4d309ae17841ae85f70572183c94c877b0e26181c18885bb157a1c942718d3b15c516ee1ae84d7253215163bf865126a912763bf86512a3d11961ea84968233046403d430d8732125a16ac22f04e5089e21689e2840355d4198835d057217dc24e92e10e261b1c3608b4d214616ec232820123fe) (ReplayFast.packedGroup 6 0x34c10488c486e702cc62a95db2302053c532886304120dcc69440b39a0202ccaf04d018096578a059c37f1a0602cc96d886381ea576c33a8189021e0b24169940519bd02ce0b480b301d200f4aed869d02a6051c6a48cab07ae437c4318cef0442337c1ba8d29048e3402af0c0f52bb619d46629413029e043c164940519be0b4c69495e106e70dcc68155e1998a053c01b80d70cb219b4af08c7328d20a0caf1d5c119dd578601e81050baa175c29b8535009e020c019810326123532059c0b32bba340a96dc3751a51082629b824304924b6c66f40b3abc2578c63995e518aa01f4aed869d2b8233bcae7804b1a8e460401b814f031a082432c86970cda02cc0d08d36816702cc21681caabcb0dcc29b92c319be576c33a8d2905a603d40c4810f029e5782af1d5db0d3a570467795cf0cea013caf28cdf06fe33140a795e3007a020c89380f12b9a34a4169818f021d578eae08cef2bb61a74ae795e519be3154af183731a51579611195db230214dca0281f925860b9c1218c551a52064c46255e3849a3402ae7cd470a6e036c06780d51a0631cc62a95cd2586573c6948cdf04863402aedd5c12bb557861bf8cc4abbf0f146a255dd8b46351aaedccef0702340c02580372bb6195406b95d8abb7053caecc3831989575e0258654abab0e1466255d3860234daae8c5d70b82097417b90e6ab9f020c9dc55cd8106028a35cc0d70d720a9aae5c0cb01ae31b2aa0d541032e066463255c98302493aae3c5330a6e086c10953e9a7d232fa913c115009a489aaa0cc9f0346319aa76d54129da22625cfc1810c392ade5cf8b01156e0cf44644b9fab8e0d0c19a8b9eab8f250419b88f0ab8b15942b78298a7d34fa465d55b1ab6222b29f5c53527d5570e66f81ed19dd57062998537277d56fe2998535078956ee62a8c5b08ce310aadcc2e927c5560eac18d089497292c55b55b7ab6228f4456833d141556c6ad88b9f068a23c2ad8c33b06722502accc1832b31546629b9518ab5f32f41238cc0ab5b314469483f31a5956966238cbd049232e2aa6c5370a6a019caa6559f997232fc1668cc0ab33061c64055959a16339c1248c5c9a2b0e6424a4c8d99ba34541688c8c880f101c1d643c78a6614d425883c6ab27120caba558f85a24d02ac6c2d119c92fbe2c88beeab13037403d5583990a119c6815581886a28d2abac3d5231d30f62998c3c84bb14dc12e9518aad715b42ea855d0a6a17041e983d5083a124c1d85567801a4caa7ddc2cf05a23eeaaacc9d52a7b0f5c22247a1aa7a1e828d9c39d2ad646caaa3c0d1029e06340e4554589a630128bcc3d722f14e662f985e116f244349cc554396f2181aa9bc4512281427611f80c10365187684e861caa3f421c73f842321014e7e2828459273d544e300845929cd544638491310c9e44a42d591c4a9e3019403084e8893b1274a68c59526d553262cd85ff2a6d4beea6494d087570f441d592faa9cf014402a84cca9c71734a7154e1ab064102607cc0f0b9a176490551ad80aa46b2a59c0df254e0e1aa58c5050c8951ce1a595670b8a0cb29c8c5870c5d4dde0868eeaa6ab10b421e9084a6a718349b885b52a75272e306844d0bd2272a9a4d26301794c7e0cc8e6ea32b161c8ca530d821a3ba2128c57b0b260a943578250a5db0f3c1e352e1873a18542b683ed2a854ace30a954509fd4a261ce861508b2144430095472add45b6117916ca50b51c4051527d9bbe060c7b8526f83f20bd292cc34b0c8945b62cf916c894343a429f42ff894244541da82ff0d1204a2252c5f50c0e0bfc252464b8cee192c02c810ea4a7145c9395251931604244bb4b3f967e04245c25225854e1adc34f8659001207a2905d4f10c81481e13c841aa40701c405e4b4782122d1a594c1091651471e1a3832ca2d32de429344a5894a44761d991ee92b70d844ad5117963e08045b44b2f96ee0804597510da296482a221d1990886565a85ac20116553f965b2820116352de626b84d287bf0f7c8f54a8186d60d9c44149f9867227e24c7c20111b9211e100897e8ec741d40d08e7e8e5f13449594639a01639941418fe48b6718e488e85510b651bde28a92768cbf08b4a9d45ef8dee1cd22f6d1172331151e21893530ed642d224cc0f50853053ca58439d8bde0e742148c0b0bda17742f7839d09322a045988367240510a61ce85ef1662126454085ed0b7a15e42a39219241e28742b58c010cbe26c41b28c070a7a0ecc5e48593015e496421884288cbf17bc42388450bda1774ad6865e8a8f17b41ce85ef0af217742a389b10e5e197e5fe865f17911cbe1ce85ef0a2a4e2c60345478bde0e7424c8a8116f208b459885ed0af217742a391688cbf44343b4914b133a301c3f08bf28a8f0cf448a44998bde0e745988499073a17bc59885bd0a8e2ff4930927716f214544d8816f1229126624c8c0a8a8f17142f7839d0a8e26c40bc929b16f1151e2fb839d0bda18242f785dd0932302caaa8bf3089e30045e484d5219a442c395872f0a8e1c6438992510cbd1266100926116f10e762f6928909a612641ce92530bda4894903898f0212471c5a1859b0b7a144428a89bb2b1a1dbc3b18892a38f48949039253073a12648e392e1131d471e2f68499244a481c929839d131e16f4288810909ae166c8e392850a4d471e39b87352b1a))))) (q (q (q (ReplayFast.packedGroup 6 0x352e1838cc29a8b118c33dc3f107610b9e6a2949084bb333c1738cbf1a02332429b853527de33340ac941f2ba24b0c12e95190912311c660824307624bac06a83f1198e062c026876485cf3404664853704425014a1081f905920b9c6408d4b199a054c667867b1a9b1044a48467b806e3304121856f0aba311c13b80d503264bf4aeb867b1975352e02780430ada157429a83d527de05b41d695890839352629b8535009e020c0198d478baa175c0d5810287f30fe4a054d458822333a69bd1011aa1214e0a388529a57069c6294d298d06075268bc51703a9340e6b3849f19652eae2ea85350b820ec41d683d509250fe605983f91756333c2038535284e104464083ad031201cc66080a904c6507a5d5cc472b32062cac98ccf1982333424495b928750fe605580b30a6a0fe45d58d03191612248c783b1287a02ac8a481bd1a2e14549414d17a9621462681ccc527de010c2e485d518aa13248d780f919170df45f6cbed0312061c6284bed9886062c6454bab8156010c299910117da01941ea8bab2ad52fb62b6855d0a6a0eb420e8bdd81da11125d5d1af01e203e40238d5518ba359c65980350192068c0a691cb28b51a0e02185d50a6a01dc03a806100de05ac8c78bdd07590fe60598533220202cc6818d2b0166345c072808f0b9217542b785d70a6a1a0c9f78411075a02a403b91490002527428684c9227a145461e8bd50bf20fe42998bec87f314cc5d5857f1a521dc43b48701212a48241fc4d29a6ba2db2341cd1701ca14d4341959307aa05ac1d6949d03aa34a40ca80cf09d2126c64c8cb325a642c43a14bdd82323512341cd171a6e34a46b3868301ca2f7491e8d452292463a6a2c5d50b820ea424981632912046a5eecd1717b91a0e0ca81ad03ce32cc33680f70d06516a5eec5d50ada13f42b785d7238e2f7269bc5d50ada13f407285350b820ec41d680a9014a124c03b8027023648645eecbdd0b92175469b817702e213240d689849a6f359c5ee817702e22d9c4c2849f035a32ca5eec53317b934ae059840701ca358c6958d351ae2104405482630b463432695c5350312326ca138d709a2f101c29a8d1706fa34b40c48c93284e3582694c4070822358268bc5332202108c681c5351a06509c6aa4d03992206241be8d2a880f14d41e984069a034fac6674cef82d60752662c3cd2b7d32ae07281d4991f18b42864c73842633da335c66b012931562e485d500a201542644691809e49e2347c5030c8905fe0b3948c816702cc6628d030c8a3404a0540b398aa02cc647816319de13b46a685330a6a06540d781ad0a260f2c6398d371956351404080f706fa34a418e817f0d1e1a44341866f28b6079c6a494b91a8d34066808d4a9a07353462a85110a6602cc647851529b632ac69b8d03198a067c4e84d039a9a31540598c8f0a2a058c677c38503aa340c07695dc98ab33bc9638d490c0a345c979940b1a96190c1c183770a1a3314694840b18a94bce9638d491a8e181468b94130a465762963d2f328164b1c6a554138a6630c29f8c0f9224d23ee29988faa67b54948694cefa81619146a58d0119de3312963c0b3191e11fc31685091a524b1c0c28cc4a5e702cc6478d4b25db11fc2854c558322315296dc5c90baa147c28c913983621322677c0b3191e000489c8c55031633ba963c0b3191e000489c8c550a0e50241a8818b1a514ae6205933aa2734ac4072850721a6009c99e4d01830a33be3168d2899bf17041be862e90c70c0c9e543738a6614d497641ef96f21372059c1ef2826218c62a80e506e6337c68180b31a2e054408285650baa15bc2e08d371a0248f40ea93f102ba05ac67782991956352424a8281060250940798a5314ae1b2426894ce9a03218c62a803d19be04142b285d50ade175c29985370a6a34040298217053a020c0d592c69a03337c68180b31a2e34dc4318c5506e604142eb85c119de57141408301257228fa431c1ef031a33140c9886299bf0e14a0981ee86e702cc68b853705920b441678cdf1a5209a40fe41ef83de351c68083730cf202cc68b8151006e14dc89c8d0325b6337c07a810f05920b3c17e81fd1a5233bc12182692bae31548c088c4a5b70dcc33c80b328b2345a89cc0b31a2e0414ae8945919bd340606d80d92baa340a1b9c1ef1a8e1a841b980db019e573c6818c7319de1e1610d867b851e44e21b9c0370166345c0a8912d009633bc0598d1706e60bf466f82d10f090dce08285d70a66170486782f883df03d40598d1702a207bc164810f0cf61b3c08285d70b820be429990cf1a0107be07a80b31a2e054401b853506e6043c33c86750d2a07bc66292db1a06035c0e481971a9a32ac9798d45009a44b296dc0b3020a574407a8d1702a20dcc08786790d42571cae141ef870a4b6c66f80f50166345c0a88373021e19e43328d0303de315412488c483df07bc99d840b1a9507be96d8cdf01ea02cc68b815106e6043c33c86a1048607ba96dc0f50166345c0a88373021e19ec36782fd1a0333bcae98316918b01fc069809486e702cc68b8151020a00dc29985370a6a0b441678cdf1a5257440fd81fd04d2340c03c824318aa034c46283730cc5218e1be8d2886e7522caef42098d2e1a5433a8151006e0b4408780070cb102ce1b98cc52bb646040598c55030e08241bf8d028413) (ReplayFast.packedGroup 6 0xee4a458c56839f088c05980032b264fbc1da840727ba017467881cb029e073a1dcd1810cea559c04b43b580ba02cc00193ef281e0ee202ec05d0166000c9f7959317560fc4aba84630446072c62e80d126524a74672405d8166000c9f79593193202cc001957508c64fbc111805d087631ec6b8932927da19cc6aa86691a010176111814f01660174001957508c60f54ac980430baa175c02780830f0a449c0788103078e32fc1da8cea877302cc1dc8002887702cc001840707734fbc6b043b581660ec6203800327de482411141cb8166000cac993ef193104d6059800327de088c0c78d3280bb02cc00193ef2b26471a001c0b31a8a4fac11185350006357402e8489284e316c09a943d196101760018cc51aa6072c11180b31a8a4fac6ae80d90a6a33d464a803729161a5c1da84630762104402e8c5a876b000c64a822319ea1a0c66283b5016635149f58d5d01b21c720e5c003016635149f582230a66505c0e58c5b07721db497584bd08c61224658932f28290ee6341830f03960ee40018c5b044602cc6a293eb1aba03641da843b07e2137409a8ce51962198c32c943d19e913760598d4527d6088c231848919ea505432a818d2302025c0068cea8877088c0598d4527d6357406c85350762118c2448cf50e3a50520e5c223016635149f580031aba03643418535284e104467a941507620eb423183cd076a1c72001c0b31a8a4fac11184dd0446000c34180b3198a0ed40ab8535039610ec37183b0887702cc6a293eb0446148c0ab84110cf631620e5c2230006148c34180b31a8a4fac66283b502ae0c3c29a94150912509c1d883b918b20fc437a40038d0602cc6a28cc5076a088c0ab830f0a6a000c1f883b108c6122421d86770772196432d869709361c2c6218c7f0306072c0ca93888e170ed40ab86e388c61c7233bcd4501661a0c662853500060fc41d88463091210ec33b83b50446055ca48871d02ae324463184231a0219b441986588cef0ed4111815701664fac3908c93006e196a21dc0b327d6088c2dd94912861000e0598d4527d6088c26e8d450d06331400183b50446055c18786770dc60ee421d86f58caa460467246e381664fac29a94270822324c64884232922318a33bcd4501661a0c66283b50446055c01b86590d2e017421d841107f110ee05993eb18b2168c1c08c4c80bb088c0c681ce80070ed41118157061e02cc9f585350006118c1d8841128620ee432a805d23021c3421d8ce518b10ee601b8039006a4b1c62143b5ab8232fa001c22302ae02cc9f583b90dea1c8421d870b0cee000c1da8489265232421dac5331805000e371948b00060ed2390c22302ae02cc9f580430ada15bc29a8d51009a127c657871d1926509c6a3926f01191c760c0918e8deb02cc9f5822309bb031c2dd9431010652ea1dcc15709ba1c7437886f501b20ee46a846f589ba1c8469486f51aa11a0e0598d450eca088c34193eb0a6a347423184891a6e346c6278c8701b2104401b83ad079a346402686550cea4ca269bc0b31a8a3474244915704461a0c6a68d450166122423193eb044618146ae80d91a6d463e07a8ceaa2af00dc3028c949a9b02cc6a28765008e181462d8d4d18f134de11186550cea18149948c949a3b02cc6a287650a6a0ec4208928318b51d9611181830eca500a672c18329351d961118683016635149f58533282e49e4a0a8d371a3a1d946a9876d25d612f4231932f19611d96111818d01a200d40598537009a522c32a86630cea1d94231932b022a51dc00682c919ca455c04a4765806a195433a85370a6a463c1d8807907e2025c3b2800d0486043c0fc958c9a6f088c0598d4527d6148c3028d1a8cf7088c0c680b31a8a4fac06885331a6e03d403f80350a6a0134a458ceb0cc6118c33d8096a4f3088c06880350d0602cc6a293eb0a6a12241d892eb07e201fc0c180970cc6522c6a985231aa1331666280b29a8b088c6a29278a58f3124a108c4ea50718146275279a8164ba41bb9400a4df126c24f8caf1ac606c4a6d520981b235828e3c22322fb060464c50ed8a6621ca84bc1851a65351e02893f09a8b502c11180b3080e06146b08d3306f6503a694c43b22fa1372680c19903cd33c606b80d1189932fe026804b19e131de6818d548d07055c0aa8d1c8b77036463b43f98a662f02111c0b304460fe465f80df009e010c2eb85330a6e14d42e0868306fa3404ac983d5070a01ec69483831a8e0bdc01985bb0176085c1124d018706500265fc22307f202cc1be8383070a1704021856f0bae157429b8535197e1224a13918f281209dc03c926e997f175c2e082f70b761b96641941a8b7715bc2ae853703f607f491e8d4904ed0fe611183f9016631ec9f78c7907060b9e3028c6e84bb03dc2dd422387f202cc6338d01283e0b9c6648535044603546239427199d088e12e8cb90f0a32ec0eb80e105ce564c6668039009e010c29b85350446311c041803301e203e464f814d0dc9088e65d804b197200e429a82230cae1ab41c08cbf1a8a023c65d856d0aba1074244943d25e2327a111d593199a05640a68cbf193e088c8769097075250f284bc5351a8b0ec42448cce85cf332464082e7188e0354a0f8d4502a2054c65f90971999351612e8cb90f0a32ec02580390a6a19548c08675297e351497a46e58dca)) (q (ReplayFast.packedGroup 6 0x88c121826504c23cb478382cd03d1088e14794490a72520a103d105250e083a102d2bd073a0bb2101c1970292501a0f6d0cb03af11cc24285da82f7134c48940ad84aa484a02dc31123b9005e287867d0a15004e02e8017193e004c65780db070a3292009c0132856016a051c55d19bd016e6598017802602b400b933b081651840eb81ec802f080c0568017002600f400183990baa175c29b85c102f608141eb816b040e125c02d92c304c60ab417a80210235016e0bd820708c6005c063820502d607540ca80ad0026016ca5c849b014604ac34086e7039e02b400b80030b92175426681af044651fc1c583f10735028e07880a303d9088e68280cd18e9081e00b80c7040a05ac0ea80ad07ae05ec2e485d509ca0e140f681cf035e1332102c17b015a000c1cc85d50b82123c09a83731ace35546818b7927e905ee00080ad002e004c0638003073217542e0840b014a143c013947f092a05ec0b1834f023505ee0008013015a102c28780c7014a009c2eb85c10baa5244101801700060e6429b849502c6046c17a92c304060814066817a840b34243028cfa84070e0c00b41ed9a16033463d40ad815a075e1c28016815b02b400b8013007a05a46a492e2815b004c00b80ad018e075c01390d302c607541c280010b9215940b481af03d7190432241d782c6175c29b85c10146046c0b492c306f20bd2056c017002602b4051837f02d334f463680cf1a0d02b6a1080170026031c2b7802706ea0dfc3a740178026017406380030baa15bc2eb853702d203dc00b8cc9019e036c6338cbd01061e1405194612586573465d8103048632e419681eb015a4f8c23183a0815b3304acf93e9153a0cf445b401780ba03dc009820300ba004c29b80a318ce03340408cbd258632e4ae381cf00060174663838b00ae00ec65d81d7002e192437d86a728c602b41024169802601742ae85c103da081c0518c67019a32f40b480012676102c1bd862e840f07b402e80130407009ca1a8cce83db0174009856f0bae332406780db18ce32f43c294612b9a32ec0008cc1065a330c183831d161907ae02e8cb90f0a32ec0eb82c9258a1a6c0f58cc282d355040d989d2814700f429b85350d21004e05180d302d207b409a83730026341465280d31a12127c0648c6d00ba32f4063820302c607540d78d0c8407034c00183990baa170424a8c852b06061c488401380ba080c00995c706fe327c6a58cba8027080c05180c900ba004c3c2837f18cd004e10181ed02d204d41b9805d00b6000c103837f199a32ec663838b093e0edca6686f90026514a103c20300ba0dfc64f420382d2017467641358b92175409a84c883db07b40514169814605a40f6c0d500ba332406983851a0d05a61eb80c7088904d61e793f28147028c62b805d188e073c09a410f82c60752051c0a300ba311c630810f188206bc0f68c5901b631343c28c4b0406310c6228003073217542eb85c102d205acae88c4f2b76125462482f905a22a8a101c05d188e031c0ea41ed98c20174623810f188206bc051805b018e07b41f88cef188a310c0798003073256ec645931683db06bc8a492f6821f028c622810f00ba311c0668c4d1886016c1bc8c5117da34ac5dc82c905a6439c624410f819e31640668c4d00ba311c62180030716126c24f8c5b02d60f5c272846306f22fb409986790dd60e7a051cc450146017462380c7021e04d662c80db070a3132051c0030716311402d80a3188203dc69594cb0255028e02e8c47018e31840b181af03a90176063800301a20174a1881cf18ae0e2c0518c4501ee065c08783b70d124fe2087c1cf18ae127ca9e8c5a8147017406880cb188214cc629819b13a206c4630405d81b214dc02e92c30146338c2dd878519e6075c027803d0106449c07895cd1a5a016c69c81350d361a8433c81eb195e351ca198c9305a6043a0f5c05b018e0c1c999413583ae07ac12193b88147032c051813500ba0e040bdc2e718f104d606580a300ba00f4063853307ae04d463295c718d621cc30d8c6f060a2d4209ac3d70006032c05181cf18ea0e2c02e8537258631a401e80c700a2058430d807b18de086c63581350dda0e7c231946f18f904d60eb86ad0d46081c18881ec8147013c01e8083224e01743c285372586015c06385d70a6604d4060827d065e073c0bd80a319ba2e6418e837b19b505ee07880030ada17542998ca1194632b4a1a81d7071608145cc84fd02f61a9a0e7c5330a6a4b92051c08300ba00f46a393090146326c041804f007a449c0788785039e0b4cae68d348147028ca1941cf80b6043c33c86a103da33e20bdc003007614cc0eb864902f630a209ac05d0106013c01e91270a6e4b0c07894350269072e1c583ba826b01743c2805b018e339c67b81d7032e030413e8d41060e02ce101812880bb035c06c95cb19e2341c04194351a15000e059822300ba000c1d88cf0800702cc001957508c6072c1118135265219e49f783d5078e3554026814f219104d605982230396053c01b800327de04d433c8cb3009244b209ac1cf0446072c0a780370166000caba846327de32cc02480f30266044c09a81c1059244b4342942906ee3484168830519ce0bf467b41cf8446072c0a7803700ba02cc00193ef2b262eac1f8957508c60ed42038cf127ba33140e786950d2e) (q (ReplayFast.packedGroup 6 0x1e0e02a804f00a23cfc0d4c1a90f051fa624f8e7c8fb3147c3ec47e79e7a108c7a047d98fb2013c02887b31cfe3d1c0d490748fb30154027951e8fa70624a1642f9873a0be23e8c18128b11f3e25792408f9300dc06b819b2b911f1e8c281ee8f6f2de44d784d513551ebe0af813b028212fc9a647a1883e10743cfc3d30f33038c22247958496062c4624793a29213a20ebc16703ae0812095c19702551e3e0a880d1031a082487c478b8af22d4a1cfc38b073d1e160d6813a86db04a4a91836c8f0741a4736842320d91db61eb93248eb3034467245838b221c1c217875886131b1c2fb83110b060c223b3d495025d1d9614282831fd51c8672b8e4b050239b2386c43522b2452c3998ada8e170aa494382972206511237dc0190ba645d48a946f9829a052c82246f5939e25e41ae898c8ddb060ca368a648dc710d44d046ad84720a62353c5870d4309c413b81db03f502d60678423016901ae181942880cf39dc1448ff2807b00ec1f991e6803b385475782891d71006601e8019003a01ac03388708d3f15d420d46198af2561a2f6c57907430d64947406985a23d22033c20f2a41010608684d71dd100f601e8876807f0f842f6403d807e18641d0801900d2019c01e804100d6201418c86a105621a7c1a587d10fe20a941888ffb1f4609346e746a1900a080430c858706a6441c119881a807f00fc402869f8402206a344c5890835186613288748b670b4c1688ddc87630adc85143a180321f9a132c619228500fe01f8041073a0d1c85b406da18a42541b185b280870124429401980864a5c00c404380da010c2c092708087010c00c82650f9e1a2440882010ffd0996036826524c21a243e3878324be1dbc3608d1f0f91099640d801904022012036c87504ca010c416884507621fc400c806900ce01ac036880507420c4411c947310be1a462269398876349841d0426587621a44034806b100a0e84930826506321fc43e883110f3200fc01e8093021a361a348c0431089101e233907a8763010c42483f100d201ac203926106320ec4021806900da13ac287957287bf163c1ef4683892a114c286467d8092473233bd4d122124912223d09f21525342021c043003218c40348067007e0104035806d105a21a42238435100a080440d92610fe20c641888fb11d920b4c322834b2051010e00c8631008619121a6c595272d010e034803f008601b42f585070922125c22884e880330d3400c806900ce01ac036917a8777092c7d6401990d2190c43a85df00320eea29cc4d50bea181a1e3c5df23350eee3db9555106a21441bcc4d52335006e227937080331a0c0ca8069007e006c021806d003213a409e837908a612542de83bb00d2019c0ca81d50f3200fc01e81c11c1e068c6cb4379807e01a403684e900ce06540ea803d0f3207040b8867d109900663418677007e010c2289569003212542e285dd25360de43c991b70f150de60ca816f0a72205200cc59f0c021904255801b032a51542678067003202fcab484510d0619dc01f803d0082010c03684450d221a7c1bc86a1078e47bc356841b278e0e0417986a7103d1ab62cf819500320074035857504265392353c80d0c421dcc32881790a4e07043c946a186f201a4033819503aa19dc30c803f0086143424b839d10362034a7c469f8b3e01ac1bd869ba3de476a348c23924ca0caa341c1950b3e019c00c868304721a441bd80bf05391a468aa86828d130d241bc46838f2a05bc40c46778cee190c4364677832a01a4033803f007a01b40ea86430f3e070433b84e910b219f626a867b9d36061c6da46778f3e55a40b888648ce7068c77f466b9e960b4c7b746698bb2125a324c5bd0b96125a30dc5d9092916ee71d8ef68a8f15e42a3453982ee05c43d7452faa7e3a72272cf912a523a7226ecd8903063a4a21dc1551d950ee630092d8869b0d341dc4407900e042441043b9908a0e86402810910350d361dc83a084cb0d3413243c78b021f421dcc06b00d2498418c86430b3e08e401f804300da0cac89e8331056617341bd837d09d60a741dd850b077221241d89036877301ac0348319007a0ee43ff87ed24da1e3a1ddc06700321bdc05f43b98bca00fc021806b00d20c6403684eb206e1824033803d25161da48a5844508420ee429787670bee1fea1dcc80306221fba1dac3c323dd0ec640383110fe50e86404884b24c21fd418882b50bc208e43d0832b06620d2c1a4887d0fb2160430e407d80fa032433590dc86ff0f14266437985525472132c22f0b0e441a04ac04b008e3c3c719826506f2369c04a90e91e0e088c78d82490fa5088e070957e83d3038c87940958fd202541e78222812b07a42c480471c66025497b8f4086f30994023941d1c650dd627f850c865f0f3457142658fd2012c78780471c660a3c78d81e90b463d0407183cf088210247a341e9808e38cc0f480e3044702547a041e9808e38cc0258f0f0fd232dc0f48222812b02542d18f1a8447030401580290112022c8759535078907a60238e3300963c3c1478f1b0fd2168c86c8f40812b012c78780471c6632d465b87e90446012c78780471c660a3c10d80e1056202541c08f22812b099c6d382651e5a011c7198243000a015c0f4869f0cc602540c883851dfd0b9e07183cf289a0f120f4c04b1e1e1fa40048cb7196a) (ReplayFast.packedGroup 6 0x322612685b0969f19b454e4a9980e601e415846e38dc62d7c2188b58952f3edc1248dee94c309246f84a3b863a4162503cb4f06b62e5a4edc9db06ce27c24eeca0713b928e601d8039006a36f251bca37172e2d3c1ac8a96946f28dc5308367161128de1b0835d14ad28c65128b0f06d625b2515ca6912a60da4526453186ba14c2512c36106b20d7c4c04a1d8502254250bcf711e9e0b4474a4a0f8bb20b1c09c84c893bb27ec1ac89dc940f0d841ae89d893ef1dfc32890bc9293179c19b94de91530cd41d845e98bd2431a3eacfb5204e0b44767465383824eb22d8c8a90b6228e44fb8a3714760804503834b0b1e28c43298a2b26d61df43bd877f0e021bbc328854f141e4e1450e84d7089a4eb42f095388a9f15ec21a854e8ca728c44fb8a3714761f544a481c10c6e1dfc3288a990a5116c651885b10ca628aa2d8c8a9146e28ec4fb85fb0bbe1f544a4836903824a042d8857f143a456c50749eb857e07e2329c9f7146e28ec1008a070bf615544f588a90686194cacb8a168fab27dc51b8a3b0402281c2fd87d50996155451289eb142e13542f1831124b6534251bca310c8628e42ef8c89144a285c51b859b0fc24e344a491b7145532263218a390bbe13548cd8a16990b168c56d4c7f88b22132602c0c5018600a4038820e9763009c9c34bab87d62eaa3b5c5290ed61882561c60124ed2a662188a1694474404aa84a218bb6123c509c3990005272e19f8a0a83cb15540f2864315f921ae2f095428fb31f645df843117591f6621a842f17cd1c8e76c82d11f791abeac08a12864f40a482583011fc1093e18885f70c0d079685d81e50c8630b4193824f056a0c442fb8643069624f419f86af127a0b24605810d139632249f18d108d5f190c1a59385186a2f0c21a825122aa2a62193c643147507961a5832703ca114c39141e586960c9c0f28587297a18ba0f2c6431816190c1a5832703ca1abc3ed886a8d5f42ac5e1893d021a0cfc0498ed718a637ca193c5030c860c9c28281e5069642ec6028bb1086a246c5108093067e53042c9c43d1bdd09461148250864f14143218bc309a62de40f2824f0bee0c442f484351445093e3218b5483cb31f456186432a8a10d42bd8c7f15ba498454387d91236164c19381e51442024c11482a50d5e093a63fc643127a0c9c5618c7d0c86551421a8b790aaa27bc29287390e02457456943278466190c1a5832715f931f61a5896a9587190c63e8555158531f63218bfb15f91f661a595b30fb12d362c28587169a4cec314905c969b18a46f94a4b8a060d5240fc0772461119623284928d530924532411fa92e13f407e811e8cdb292c1ae83671481199e1178b4c8c9703440c1820281eb03d4ac74009801600240038005031a192c9bf412d8092472c096454f8a52060c2ab4323866e0c8a2a6c54f0a9a568a1f9c5610ad2100ca3894b48167527c1f98666801f0d1c40f400d8d5219b4058800d001e02ca63dc4af035a536a63cc303025d31be0649533101131b6255851898d737f41268fc298d305649e54c678a1a357a632c5eb0929318ea0492b11b2131760e981d100f531661f2839698af0c141014c53814e02a40139292984b00d401d8de10c0a37fa38ac035007200ec01b8eab1b021044753444b8f6617a422545e58af24adcad542d98bce0b62225c44b0e2911b62f28c2508d911061e98440984b1bbc61242d9807200dc19b82d888db11342364c4fa48a1c0c9234c4b834a31160a58303106a310ea4a831690230a144084c41842a085c03c80310789006600c8d4697db00648bc4bb980324a225d5c01925c12e4e00c91ac965f006497d411980320462571c0192ab52ae600c8ffc954700649d44a1980324e8a265c0190995117e00c845e939f0064aa543c180320f024d5c019225d268600c93a4922700648c548c98032423a462c01926bd21f600c921690ef006490a477580321dd243ac019236121ce00c91a090e300648d742ad80320ab2436c01922e91d8600c876090d700648484869803244aa432c019227d217e00c91268eab00643aa48598032437a019c019006501ee00c807a90a7092c1238dbe90a327fc50c833d11450c362ea830d00052136309957a90970a7c98748498baa172c2e885c321f508462cf859b0421211600c83d722e120d60a5812890670fc49aa482d81c252ca325c0370c95208630092528f2705ac3c946ed81a21bb2101c0f7040508160b38204903f0af48d9481b8bb2538a40cc4d3165d197e306865e902b0574a4e47d381ea1f4a111c28f04450ee628883b89023032ca34480d8b1e47fa404c0c921b9201e1ce922e900b0e7490e42f5873a0bd217dc39d05f50bde1ce82f6812b012404a48038a22544a145c19b05151b8630486e08fff15a4a7547fb8c1a49ea3fac39d29ad1fce5bc8b928fe3182c55c47ef8c1a54ea3f6c03b28e91f661ce93608dd315eca964663845e45aa04bc2f1213500461f986e90cc6025c002801100791eee1f987588a970d141a088c88647193c36982b726b6152c19147b38bd24ad20d4c1a90f751e0e02a8053294906a64358783086206a43c1478d8b7a170c26441a9809e06a23c1c86b004a01943c183ad10521ecc030805f03aa1e34a1181c11b6e3e641f98f908f071f641f392ca835339dc02a804f00a21e0c21181a91e75)))) (q (q (ReplayFast.packedGroup 6 0x34f606e80831a793d260cb8f409e7b037404194ab01813cee2d18ef0822b04cc08a4e258092389275cc0491d71385606b8e149dbb4e2c2cf91da9d4f3b7474c4e299e1e38a47474de99bd2385208acea702293c5e300938b1e2d387e0a78e1e9e4705248c181c89e2f4404266419d833a3c6a787c5a300873be40218e9881eb0c0c07a4de981b637a2008c463008600440a58e9108fe3dda008c4630086004421e8e1d9d3211fc7cc4d7d9b563d947788d7d1ecd366e2158e1d0086366c02180111e2d3c2e06380d3088236ca783c0d51c513c0e29b85da9e03265c21a89c89de7011c75d4edd8b463a3a765c5a31ebd33ae78f8ec9265e378a36dc15519d51b3636686da9d7700e49f04ceb9e0a3aa46df804901e603446754eb9809a012c7854e258096011c7124eafa1ce087cac281fa9d4f3a9c78082d31e3919ae33582cf05a23d32753c2cf05a23c0a74bc1a703463c52414c435086220a274ac5232045388e0218e53008e388a744c0431ca6011c7164e53806e50ba21dccc30875067e76d819f1d11392e36b8c30828f05440a781471de538f675e80431e3138ee0218da09c3b3af46c28eb51c763aea637cc6f00223872637cc6f086210d49774e3b82aa00426bfce991d223a046bf8e971afb052c0084ba78a62296a21bcd4523dd10ce21c843708662e9a6bbcd7701a203646ea4d779b5603547b340c99aee38d40648daa9ae735f46b98e3a932b10d421889949ae703540678d729c7736cc0648e3c9afb034406c80cb1af938ae7ff8303201d38a60218ef0833b067472c4e1f82aa05247414e15a5aa4b447294d7781a2032c6bb4a0d9d5e0a2470a4a07940e2832709ce991d12067470f4e0f8aea0e5a6ffc04f0112076c4324d379d32066c76d4a73847646d414d4a6d9d9234dc7444a6b94d629cc5364de9819a38f26f0c055079a01ea6e2c027027d36f66d0824b1e4d36d665a90cf05f5369e6c78e891db600d40248149033e493a16ec39d061a05b402981d910ca119416e84e91abb180c8674d539b421aa47824d51829e07226a6c03701ae053c9134d4b808e38aa6a4c2490b61351e06680d31ae535168fb83c3072a125a69ed277018134e629b85d703f20be24aec14f12ba551a69bcc4b1db534ae14082851c2534a60b0813e9a3f4c8c9ef83d70929347625e8142989703dc6254d1b82a24cfc08a46eb829e4ca438e867900161bac1cd474389d213ac24d84630e864aac0994d118c2618443224d0d8776276a338c6130c2a14720f3c55d0ada106a0e5c42303ce19c40e54d0b831636d2172c39d05ca176a684c2cf05a63eba058c1c9230e02c2424c4b71091341e5c991fc9a0b102440f4d03851e086e10d820e9a030a34a0e4cfb8606513c36486cb0cfe1a7499a81289887051c1818c4300d533e6931803290370b1440d4cf789ba0644a204cf58c061322679ce3903463bd2368c189031635fa26ec6d109b916ee2dd81a70336069471145bb8b7606640cb8e28801b0a0c006467399e219cc0cb8e3299e319cc7214ced9b9e061c75a472789aa1c9c4ce490182122402673c8d90b520804321893c8e5b17842a6c44d0a9a4de22d5c3a7006516a615e88ec84531604114860907c216642d485590e5a1dc486685ab24e916a62da85a9221524762ef8378911b4e2c5cc460f857a23b4307888d0b9a0c843078ce72aaa236437b89310bbe17dc2e682b3123a2414481844f26e924762ef857919da47f41d9870319e22472381c4310b220f842128703221d33c62ef9395125133b62bc85df12564e544914ce791b20d6445848d390d2106a446c643127521fe9c286448fe3161c322460f91b20d7449e44e78b2a15fc19d822b09ce18842d787f10ee10c8667383210c1e0d8c3c3c35b11bd183e44c835d11050c86673860f0f0e0c8443f8643112d21fe1ad864311b91e1e448835b11ad183e307835f06b622ba307c87f06b2220a190c57919ce183c16485cd0b3e19043c385df11a62234288888f1112164488583e1221e16d43b883210ab1234e2ef84d5233622223c3c35b0f0e1e242ef8ced11a617d426a85df221e1dbc3b987130ca22b6c3038527087205549e54ced8a2223548db88ce99cf0af42e6888511960d941b488b111e249dc32188eb11de177c67388e709aa466c4714ce78a2223a48db88e293ef27dca684ce5a39604a2671c86921c11bee2eb86fa99bf0e74ab847518b3a1d4266ec45109be12525f6c04f17d933260a580f3059e044a663c1db03ed09765bc825c998b17142ec848e9987054c0ab81591d2132fe23b850a997b4d349c94673833219ca65dc0752551290e4f282a514851cbead5927f0e5d32de7e0903305a23b7264fcf8b03023b724eec029193d276e4ee89da996b07841094cb186b2237a657cfcd05a2410a503c435140d2c661ac83611631276e4ed8a0a995b061c0c18e94994b034c06b80cd1b6606bc6be49bf994622444df898c9947328c47581711711328e0b78179124d32866ca8de905a2371264fc027058d326e3998526992b1c048904c93856a17ec9bc4c8b8e0219442a74a9783ba07f2429c853152d31ae76f90511bfa064c63543bba75e0eec123824d1bb50eee1dd8dc498d73b7c8288fc318d6322a539c42f14e52a5654a88f6942b0d9c4584a07885e285237ac6f506c6281a645c2d31135) (q (ReplayFast.packedGroup 6 0x3ebe08b88709ea306045364ea98cb2168ca7a4dbf831636ca665c0f319952a46786895e8daf10f436b8d6084c33aa47a8818d1b7d04f62b78272802304f41308485002218f43098a910a36456ca4b915f0ac215d41f6912726d13cf6618893913a2392c0e08f98952304f400886bf04c20b760b38fc123de439a130c01104c20b744f1d1f1262a278c27442dd827a004435f82dd21ce1e4a2f6cb511f5e2a446198b910bda2bca16ec261027a004414f863f070e05b42748079225e0b7479e851b08a611941ce83189e7b01e431e861322b206ca16ec613283a020c79e822f0e9e0b7417e5159870e3ef418c88bf873a4d3a130cfbd027a004435f829f2a7a18fc30984cf070a0e041549159283a1ddca41826b0a2a09842c482f30cb23c0c46388bb1182544445f5159827a004435f838522b247c48f783ab078606cc8c6851aa2b30a7c49c8fb104d6456c9509496a2af0954133857697c3196478688da827b004409e848502ce13a48f887c327223ec236bc6d717c21b5c2178bbca27f15742b78276a24f059c87b930103ad351632c8f0d11b104f614f953d002204f489391f123de13a46a291f7078601d41ce802b00620e4c0fd912b04e1449e09e8011224e05b40b58386a24f04f400884e907aa19248ab9127227d455e27483d50c9219a409e801122861e4c1c182f7037a190413f9444a287450c8a9c1b519d5450e0dc9240a27f1d4c320413da7160e14008813d09d205846d39127225d04f61c2801107aa192409e8d3d225d04f60088385225e099c09e8da6a25f09ac49c512b9ba20292893cfbd0c26524469e941d0c7619242009318a21306047695107813643fe2d1905ea1e73d842d18f7ea1bb158492147538ab6566a135c75304d63a723a9d5150322063c6c9426b8ea636da008c61304d618f414f953d00221214241816709d201e41a7811b004e43dc2ae856d082e02941bd8872802309ac14f863f0c263ef4008826f04b651c42bb80a507ce387c1a98fb0a18f53d42d1907ba18e3e6270fd1f120f5051e70f814680230d4c0084549836614542a44a95846a030235bc6130d6b05849a74659952a10d421888f2802309ac87991f10022146c8c683b4802343cc1be837706f643741a78243036647c42748145053e54f46bb91ef2a4247dc1e182fd0056030413e80111b1a168c15386b70d6a460471e80490cb138f66a98ef88023108423194f51c7a0042879c26b06fa437414f90f31c76369a879c26b21cf14547d843c987a20f2212bc257245543860e08c30a1bf120421050dd86f60d3c1d5827f23de1aaca4b8fb0a19306047c750b7830e36ca851c16723a5427e67889d0a1234e2c2cf91d084d70d3c1be938b04d609bc84893c3036e426e9718da6a12304f40db92e32716369a09ec29f02c213a47d683d50c9234f432081b90ad24ff409e426ba7160df41a7829f04d6059c08d93c3004e06dc84f426ba7160dec1bb834f053e09ac2e5909084d70d3c1be837706f6426c14f8465092e13a40b090b704d6428a863c1811dc9428e0db84452716428c20e90bda34e33aa85bc4450d5641a4851c1b727160eb4015909f817e369a84dd38b053e16f4848c6410ab615aca9e827505fa09fc78548638296218a847c22f243541ee309952123de439487550698b12107281dc1db03f92fbe2c78beea06f40dc8f74fa59f4a3fec1688eb6957f00a404493d894af295c560843515ed295e55f843515d6470c5704a4f949e10d452b452b8e7214aa81bc4ab271540ce5508431154d3ff616280329c5738ac78c4307a9a63c4a136cf1d204e0c1c7ed425984da0962355c5610d553fae4ee85da9fd311c47a683ac9a373af48038fff059e346a7eed487223608927dbc03310ca0e5a7d8cc3b0af2177c60d8c29272a2fa213fc16109d201e4a5181fa848b091413f807c9d1734f40dc466b8cd63a2c74882cd1d253e9e79c85a49f1f354487f93289e073e3c7818ed305a23eda034ce8f00d23d7a7c7cf03059e0b347544f73986210c45664f659d7a3ffc1688fa69e73291478ac2a50b613c3e807819b1ecd353680e8d1b207635347b9471d829e1c72781cfb11d920b4c8144e49809a012c0238e489b1b00dc01d80351b1936060fd93031e0535de6bb8d809a9701346a54e8189560a7c86c40f59d323e1c7b98f5101ea3be20a3c1471d02052c7484d9b8336065c78a46db9e1e1b6c6cd4e53809a012479c4e3b8a36469ca4b4da7836633ae2dd89d095772aec31ac4310c691b6e2d18ceb1b4e1b6c71d82d1049200247294e3d9e1e35dc6cdcd9b1c7910de8f884369e9336047144f118732000ca3d91f89e1f3d940a481550b463c42782c04b00923bba6d5c13328ee3c126bbc0d71aed36066bb80db01a636ca6bec037007200d46c0401188c635f42d18f8f1b663be40698010886710cc6d54f0b9f5e30c2783c5a31f3535f66bb8d7d1ebd33f62d18f4899af56942d84c4d84e2313467e8c8919ad10ce78784331e1536ae7538f671e0e36aa0cec19d1ed93f3611083189f830f448c94fbd8b820c327d7cb511e1a10c45f44f0d9e1a40c479783051fd13c367d78f1f06023c327d7c303060e3f72021cde9008519a62e286689f5b0f5c9904f658292055478f4c57a0623cbc62b8fe899f70b3467d485f8206217a7a6c535232d3d2e54c8cbb09d1) (ReplayFast.packedGroup 6 0x1e4c1c18815035e0f548f885150cd20ca48ed821517c2278c52b8a6b0dc60cd431c45498c8618fc2f6829f10960044198835706fa0ddc1bd85490a1a14543e78cf9018602fc0158abf292647ba67eccfd1a3f06040c18d8e99fb36cc0c38e1c99f3446467bc23d0b763c04643c20f1e1a25bc441895104a225122a4c37d0022190c1ab829f190e38ec0d885490cd24a6c89e8cd9847e03022a4c63d1f7a18fc00886130902152419291f884c3098412a8ee50f1e3812665cdd9031a3b02643c37d0022190c1ab8c870cd244f42ba94970a3606cc664c3ab192347bc7d84c879f7a18fc31e861307aa12041928f1098af15742b68416973715742b6841e93d727ac17b45ab90d216ac7db406b80d63a9a186c30d21bd285e9a195b319f127ae4f582f283233e6482e81911c09278e82e818b1c09217e1448fd6908b175c2ea885e8e2f268417b46eba77a06da368d0cf196a0bd2344cfa505a60b3c7d144dd860a00321bac0491a950c862dd889483e733f40f940118022138a12acec9031a378a129cdd5031a3af2108c1d9042107ce0cb8f1a83bb54f421040698302060c6c9401183ba00442f6847d08fe11bc0348d1f03e6094c1c183812831094e2e485d70c260bdc6c086e483e707cc2c481dd002211bc23e861304aa15ac31d85db04a60e0438b827284a7004403481f3080611bc23d82550b360f241cb82530c7634f4309847d0bb6027c0ee8321288a0e148a143218bda097c6c083871342019498a425584a600440f98069080607742f6847f0c264d1412c8255046219042e685ff05f6531400885ed08f611f40f9850700d2100c04f81dd053e11fc2378d1f099e0e1c0df816b0f262e4c9d58fb7064230ec3a687730ca214b461843219272441c61d83431ee5094e008806903e6100c04f85ed053e11ec237847d0c2618f431f85db268a08c4129816d260e13a45c980651f6d094e008806904aa141c28081dd070e4c548f88fb083e70774008829f08fa11bc03486132922029401382530a661724000850d03e614543c994551b4d094e0348011053e0294043846f04a613fc1ba425380d2004414f80a5010e08d4a4881dd08fa184c31e863f0aee099c2c3850d0a2a1e4ca40838702da13a48f88da683bb00441bb837d08fa01a4137825b04c611fc2378d1f08c6094c1f88403064215942e48003283e190402e93ed0dd60772190c6130aee18ec2cd863f1a7a450a129c0110c5a0df4034826f04b60a7c23794910a1a029401383ed09fe1454a2a8e1f1b4d07cea11850d09fe4acc2b08575010e26ac9b480a500e23602034c0692716004403481f306421a2442584dd23e213a40b0816d262a166c299847f0c86184c28682a90a2a13cc32c877704a63c0c2dd82f311011a268f8847b0b121a2420d8e8123dd1a2687291ee89bb07cc008806923e24c5423f827886eb190c286432183e6278c034427999ee1b4426e41f3802201a41a7834923e211bc23e91ef0bfe184c7a683c2831f332c7a44069802211ec23f806903e60a7c1ba8381031e09e417b85cd0c8254f49a34279831e16241ba80110bda01a423d827900a2058413f8845240d09e60348011064211fc13c8cf7127109e61ba801100d233640f9818f0b1211ec190846f08fa1a2413c8b9b08351a262c482a90c263abc31d81b72906427a0c7c069002207cc1ba83810c8611bc23f850d031e0bdc2e6920a831f0044321850d00d207cc237818f04f213fa0c7c0690022212c0f9837505520c8414f847f04fe06dc0618e4b20be16ec7cd818f11290dd619080110c8607cc23d806908de43741c3816d09d20f5c3448374831f063c0c88d8e864300442f6864303e601a423f838529720e0c13887530c82433c2e6928d05ee07ec13f81db04ee16247258f0d20be2aa446c833506862c320f9c01108f601a4237847d08fe184c31f8643053e0c841c283810552285c2808c5705e60bdcae881f30582094c43491730a35315e2c4863d0c263abc13c953d0835285e1c2863f0c7a184c28684f30a2a030c50b82f32ba2094a50bccd9290233aa190c0110bda190c31e847b00d211bc23e847f08c6184c89f90dd04e2176c38b8d8105820e1c6da8793262a06b4032919d0642162446245ed80f24c9a190c50d0a2a1e4c1e4843d1d7235dc2f68cf70642196462b45ed828e35dc6c68ea71c5244b426e91591b2e19e46648eca80d30dec1a7806883bb000c6488c8702aa1fb2034c29f2a7a01a400881dd08f618b41a483770b12106c2ba86ab05fa424413f85ec83bb0d3c0ee41138ab615ac2b28cdf04e901ae0a38ecb1e760124079912d0cf21a14089806b142d0776008846f0c5a01a4286829f06fa13fc0ee827f0d5507760db90bd09fd01a6008862d08f611bc23e847f0c2618f40ee807907ae0df41a7837706f6360435586890a1a145403441dda5ce18f4008847b0c2645e42c4841b06f611bc23e856d0bb615d42c4827519be077499381faa2f30d3c8bc4ccb828e35dc6c68ea71b2e01246655179802218b4286851506fa18f4237847d08fe184c274837706f601d46c08069927201a4870d0e113a101a68ac8abb0b4601a28bac1d705c6428a678c9d11862070467851719f06062c6db516b918224d419b88eaa2bb3dac2d18f98a2b342dc75351279dfa06947c547658eca1c82873c1891d79))) (q (ReplayFast.packedGroup 6 0x442714043a3de084a008c04300220a7c03590d30056524c013946123de04543c994ef19e20c8208ac11502d604fc0de41159a5206d2035c04300220a7c054915b0a3601ac9c290d30056524c648406b853e434c013946106fa34a40d94043822a4e2c0c7806b03224f9402181f308f649049a385ed053e11fc08a8793002219042e682fb03f200a405f82790641063e035819127ca07cc23d924108fe04543c982c908c60ddc1bd938b031e088c0ce41f3808609440f985ff03221e4c8978043265a09440f985cd0b9601ac1ce84650bfe064492081150f260a7c274816d05f20dec84880c322a50946241825083e7010c08a829f0ffe190208ac04303220452021c04302ce13a48f8819108fe212c3c98f3c833f45c40c281831be506760f9889480870644021924110961e4c2678643053e47bca49802b017e16ec7808cfd110d010e42581910f2601ac1648463099e0a7c0ce846f033e095413083810c86143492082790cb2221c02191a709fd010e6bb80431c26053c7444261833e17b4035801113d509560cf819d0bda0a7c42581910f2601ac1ce8613099e18f431f851b0a0609e444488870b7636d405f80c31a8a0e0455f419f8bda212c0c8879300d60ddc92081bb1a8a392c67e419d83221e4c89783770322067c035839d092e114c28d92410c9217b414f884b0f2600441bd92770376030c0ce8be0833f17b4035801107aa13a40b689eb00d617b41ea84e902da06ec3218191248211ec1e4884b0f260b2423184cf06f609543118659110e10cc7868d4d033d09561ea847b0322146c8c683ac8377433c65a82f8832306440dd848308fe09460bf8420837706ec8f888bd0b3617fc03582c908c6004414f85ed09d24c54a9e816d02c212844f5837b1aee063c36d822394ae168c67e41bb853e54f40c8854907aa13a498a8161036e0f5498a829f2a7a004403581910bda13a40b689eb06f605840a28399000611c423d83c9073a0b24309863d061a337c65a89391d7235dc135915d1afa168c32b82551e1a4f220c8c26102ce11fc425829f0bda2e4c8f7827f03760e0c49c8e4b032106ee130827f02ce0a7c2f68b9323de11fc425801104a20e1c16e948f0376088c7258f0d03222362128c26104fe190c0b384e900ca0a7c2f68b9323de11fc425806b00220e1416e825105ea0afc5978fb084a3059ca47829f0bda2e4c8f790cf03f2076c8488e4b1e1a236461d85b114b22c5c1a2825085bb098432182dc84ff09840b3837d04fe523c0db427f80d60e7413082e308fe11cc309863d0dae176a135cccb1ed5098603580110bda09fc130826b13d605b435a85cd086e0bea35ac6130c8206dc2b288be84d70984035827f0bda00441bb8d3904d6173417c843783f200b4a5381b684d70e7430986b5036d0986035827f1096065416484630a2a0984321850d04d6196421b860f05ee05b427491f10a1a44ba21bcedb1f0e25746fb42618a2a18f4035827f1096323c1bb837b073a10dc3098fbd032a0e7435a8ea90bda0b242318261031e3d4449c42619f7a11c42408cdf196a09845f0427f8bda00441c1837d13d501ae03593c308e612140b3811b01f6435c241847f02fe108413f8027053e02fc3c98da684ff09fc03593c3036e01ac0b385ed109611cc242811b01f6435c01693c30706084c785427f80d611cc2428167023603ec86b827e84a717b4a62406b84a601ac321938b23923ec2035c06b04a604568ad851a80d7225c0358115075647bc3e746398c7a4d3a08ac897036e01ac0ca88970bda094c23180110c7a09e431c847d08de11eca6285ed0c260a7ca9e81e70bb647ec1c38f4b04fa051c3098631127247bca90949304463d346b9831b190e072434986950db219d41b781151b1631bc76d4c879ae6051c6bf866b1c4518e6129889700d609e414f953d084222f449c406b912e0a7ca9e864304a60044309835700d6058427483d50842079c23e934f0c7a18e25a5d38b127101ae44b837700d60a7ca9e837b1aee00442f6825308c624e445e842108fa11bc86b91fb0db638a2035c0110c860d5c44b829f0c72190c28a8cc9112e0a7ca9e837b00220ddc0ca85ed04a6118c13f88bd1b1a108423e846f21ae47ec67e8d770b4601ac52bc1810306361245ed1f723dd09fe28a827e912f190c129829f2a7a4c541ea91f1084214047d845498842140413fc6431f61094e2a4827f04a64e2c3e7c279127109fe1298549109600441c183850f9e09fc429c3bb0b611f3e98a91f10bda118c0ff8e4b0b62214c715900721ce346a129c5490bda0a7c425801106620df43e7862d0a1a0d5c1bb889700a22a8a0ced38b04a606742d18f0d1f3607045a542539e023c347cd8253117725141528950912f303c8a880c319ed1f3e14f837d066215242f6884b0022190c1bb837b06ae225c92087ce912f0a7c31c426184c245723e7d151047a3aa406185bb190d18e68a881b9036e03040b08dc48a9317b442580110c26133c31e86430a9218e423e850d0a2a1e4c13c8659110e2224a6287cf070d2226a0594808f9f16ec8b0822300523c34a548f03116d18e62a4864310960044267863904d619643e7838721aa3c0c45d88c1117a278c4634887912e2244444888713c7177c8fa47cf82da13a48f8912e8c731524321863f0bda0a7c4258385262a) (q (ReplayFast.packedGroup 6 0x12a400b847d1a751d0e23d956284ab03d431686450e86145c28884ab206e274407a862d06fa142c231847f04a91d0e07a862d0c8a40dc30087431a7a0df46d3474381ea18b432286010c824d1c23d8f1708b2142a095c0f702551c767408cd486ff000c1cc9321173610f20eed0f7278904ce22c90ae81eb03d48af81dd06fa03d42e485650266137c1bf8641095e19e4299856d0aba16ec70992e30f423cf21bfcfbd0a6617242ea85350c8a0d449e1837e826704cc07a46798a66274227cce13264201ac21e4133aab2504207ac78f03ba0df41bb95790c8a321c315835306a20d2c38e874308c6116430a81dd292e13e4857856907da12bc25690ef087a55242dd917500d202fc32c80711a6e3c3c8fd813301ea19e433281971aa51d0e0ee878f06fa55e43228c870c560d4c1a8834b0e3a138426f84590c2a0774a4b84f9215e15a4256843d1e0255248ba87428e3b55e422c871d13aa13e49658c09234e16ea38ed2bd2ab255e422c90af1e0241ec441425584aa366c06b85a31a6e394c38e478f91020df4444878f22b9222e0cd906e910b134c4d7488183ba0df44448881110a184c3009037112a10cc863488591020df44448645190e18440ee84630a3e347c8ba860313a1220e44c88850402220a440c1dd111222043098601040a0df481b90c7112922061be864506a20d2c95e90c7111e22044458899110a178415b844d0b1e17cc9bc4889aab222440ee837d1d6a184c3008fad1c2610f46d985c51112190425785ba9b67180430984e11b653ad6aac889103ba0df464386450c22138470985bb096634ba6d9cd2f0b7522460ee88910c8a40dc4e84891885636cc2678891206e2252448c891113217cc757d0c30e8136ce1be83d70c864c8428f8cf68f1f066c0cb878f095e3cca6cbc5c51b65332e91f8cca8877053c21d4ca581b63292298c3590a6100260688008825705240954cab8112365a5dcc16319550fce2b883f29007200c5dc421184320842607c515181d0bfe2dc82fe894b16e425249cf805a273a5cfc5e7173d035601c9224807b035401e461d8bce1872571c60315c5117e30a845e95730e7455c4eab9d5a09246ca4e279ca206947134e818336350a73ac36b06c628aa3b1c7631f410dfe28f837e8daf51c436b41dd86ee0772734c3530151159e02680471ce907760ee85670c770df475086450b3e507470f456783ba0df41c7c35328c2387a0eec38f03ba3a042428e691d4219142b385650c7645d2734c37d0c221214734941122e93a061be8e81071e50f40db8ea98a2e1912740c38f06a24af2734c4ad1af9077621e838f07ae3a0424181dd01da39a2740c16709d538ee44f820111390e3e1be8e81071e38ec231819500d235dc32c8ee51f1e3e623a1c069095e3b943a18f3e9d030df47404ea18c8a3a2630095529d030e3c71d80692636118c0ca8d1f095a12ac29e89389cd3038c70f4e3b9c46384c70f438f86fa0e3a711c3d717b90e3e70f838f1c4538a61cb87449c47384c3c7d0870b4640921c7ce1f032a145c3228e13190e12bc25684a700d21844315835306a20e3c32c878f1ac2176a3c7c0690cb2384c24d8d7700d22a5c79f915d0f1e3c8c1819040871f384c3d08421071e53ea3c7c78f1f0d387e0d984af037138762de95609c2b2064aa24e1381c654f23c7cedb1bee40c43c78fbe9bd336c41248f4e90131624355841e8cdf1a0434291810cde559415288089b8b0a0c6e346d78dae434a6d9c5d30bae45d26d5d5a108bd365e14990e29b0b08045a14d7d86a24f0c0db4d47a5c633da68fccf91afa347c81285a31a8d36062ad8563053135fe7838f6c9afb35f406c80d7203d35f67b680db1f3535ce0a781109a9b4ef40da4d4ba94e06d26a3cf8f1f3535162d18ec09a5334a46a281851d3935160c48d299dae06047c14d1f9d86168c7734d1ba1fe403267ec15502923c8267cceed03023e8267bce0d03063e82678d0bb242644f2673cce705ed332e97f8217057e0bd2664d487058e078c1394cb59dae3b341668eaa9923053c7664c878c4e1912637d3c303652f8628c915b0879078602981e10b551d164d08357047a3ff22d2c7450b4915f62be85b0965f56cc2aa811a93d727ac0ff4a578052077c3a7495da176484c195426b84d63e823e7c7cf1bb122fe15693b8917b114c27f4897972a0cd457b48898aca120423e82268d3f15e42bd88fc81931a7c0644887830606046c3485fa69e06d2425cd1f216e3a623e7d00b19123eaa344c6891f4904ce0998dab1e3d1d96836904106063cfa089c56b0ab609d408994868e43077c10746db87ce146a36bc58904b615da35aca5721411a263448eb5059a3a8234fc0d71a8d19260c381891be5188e2c482768a9308c413a42278ab6089a297ce151bd1137675e8f651ffe310c807447385a2310a0f9d01d03e6033473b430d88e60c347164473834e068c79744718b3e030a237d423055a53fa0f9c1f3203911960c18e04886f4ef40d94433890a45d2190c0a504de51c2131c26329fd01a6034852e861b069473442dd8eca1c8442f901084ff3b940c38e0484d7065c7a3425584aa09867c381a51df1095679d85a304a306947b14223a5fe0be20f9cf3f20823fcc73b819d829613720c8c5630d3d063e210802b075d045614e93c70d3d01ae1f4808c8023) (ReplayFast.packedGroup 6 0x42ec4538581126e247c2f385f9069a241a46bc8d70dc337a45de81e51bd215545de8c391f1e28d42c08bbf18322be464a8c2723d21da48a5899d17cd17f62fe86e0992b456caa24bbf977a37a40f28bbf18720d045f3909921761dc464a8a349f4711549194f879c1a18b46fa4bbd982639a47c386451bd2163c1a593851842113c8918779226244a45de4f8fa17637a27c3cde90c8a3a4663e8e6989a630026bed3ab154535361a986be944317245104b89a72a2e22443c8871d21217e1a5873a836b138c14f81b510be4e1443c8353036e06e49e194611b15217e14f84e3036a217c6a694911afa067a42fcd291cd2362a0dac5eb08fe141c31682792922217c0b081b4868342ec2aa834097c31f645f08f7388ca3e627b8d3db1b293d968be8cce9b6350cc6604d8b80d218b413c4d4b8b9a4d3a42fc6110a0e02940549491004e00046a5885e8e471c8c8174cad995a36c40c08d8a9eb31414a6a4e919d22061c6d6419d819a0672144c28505123f626edcddb030e3b0a05bd105016d2ea62818ba89ea303040de4ecb9d9640027a7cecf030e37aa7a5cffb0b4640a27a4cddd030e3b1279ec579256d3cee6138177172d0c8679d832101513cee20a86d69e6b44f41ab4ec18c2a15842b483e72a0528ce7608a331f193cce26b8bc49b6b08746da83189a2b0e7487d45c18b82175468a800283cf000c1cc81e69e5f3ddc74e82d11ea52b6626b8ad89cf7412c0d28f2685cb44fc17282709b1300dc01a8d88944317042eb85d5144139b626a8bc495bf135456f4dbb8cd6148c78145b39b1216cc6dd4e3189aa2dca130ce7b04c1068e7188e6d03463cca718c1a7034a38c2791cee520820b3c82e4f2189ae13542188bc49e3f135c26a8ad49e3745549a44a138b124c64509841a9cd7495c7c481a51df538be7178f31034639aa717c1a5034e38ba5cdc00307322e6a3e9c7d31e1606947194f17845e4f5a765cfb51a9237aa71fd01b20b6380c7718795207d38de7658e3691ef23dc71f8f889e230f4c8e74e3f91ee069c71f4f0f9f3e066c83947d3834e3c2a3cac7d3253a1e5214dd3bb05353b065198ec09e1739bc0d18f349d073d1c0d29074946305340a981591d050d961b28a30834306848384f07a01a399c1418fe69dff0a048ec4ef99a224d1276dc19b263d3b2e0d38f709cf7066c0cb8f2e9467066c0cb8f3493d30c0c41a48f78336066473543df923e23dc1ef8926868328cc4f48340935726ac17b49e994660d0c1a289e896bf085c16e4897a2d6225c8b5833d06862aca58acb5f177e080458a498d99760e1a37ac6f5172e26341b48b0895ef0e0417a434191820d044534a33946624d419f8af6922313544884ba781d23b2c99d4b7b96f63da471f8f751df606747ac4a61974e3ee453090089b93372473d4ecba4261032764c36722aa22c2760c1a51dfd080e06c82029cef0e048244dc99cee148c72048c7a092181484448ab88a6456cabe433391de231c19988aa94cb01dc6e44661a1f219845324ebd86d20d8c4654a819992176a44cc8b11502226272ac89f06ba22726f2c9410a9622b26e4c06f088937061f3843c998f0cd45b7429b998e0a6a6d1cde51b460c146e44ba7974e375c1268fa8974f092c1238dc096f72dec06b80cb1ca92dee7b480cd1c7d28ae5d38a2a834339ec0d08f9c91bf135c26a8a7a913322641b288de943f287c19c8b7a9d7700a40fc4eb58f6e4222758c3d3079e0e5a0f8c1f105e93a862c085b0841b083414d4e9782122d5a740c34513c1299e19d8e3a91730cec1a088b8931f263c477495ba0e241b42918f8a86d7256c4c8836b14cd256e1b1895a916722cca6c8a669ca7135c22345ef8bde149267ecb7909aa2fe237cccfd0df23bf2713d0611f06148c82e498193023e824dbc231006526068438523211125564c98981021226da4a9c95512a204244a94847908e2642670c0031d761fb46704e1b9dbe061c6fe4cd1a446534262fccd10306317a5aecb5d04022c4a6f4cc3517232e441008b48931f263c4a04d9588664af2475cd951d3e061c6dc48d7926e235c10088ea9b8b407c7fa828120dd36ce70381871dcd34ae6958d759b660a041428d749b6737146bd4d2b830e2c666958eb10506386a538ca7116322d8a6cac18103063652444c91b11e2042446f4549858e22242a44da79f2639047c881cb1f31034e893819703363cca068c0d11ed6034c6db40d181ae03446ec4d538be6178c31b831124b51e068b78780864b0c942ed4d3b8afe10b43b54d379bd23d8a68fd133226a187a604d095215926be8868732912b469c14644f989f21072448c3e9018113e61f2952684ab15a42ad841d268e11ec28540f586f6095427c837d0a6603d49f7862d0b9215942b68891095e3a84322956f191e426c0f348918c5a07aa298c53106ce28aa27cc3d701ea09542ea85d7112213e465381029123095407a862d0b92159425781ea89f30f5c2b7844509f255322b8ce971c4d157e2af85710835223e48788e30402233a1dbc38b076d222666f94868de31bc41db48819672142a12ac0f504aa18b4322837d206e5564709847d08a222049f381b8910319146d384af075634ea3c7c517036d095607a82550c5a1914ac8850c8c7751840de425581ea18b4322860104aa12bc0b086410e864d1c31d83ab095e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c086844d1775112e0da8091008214642f48091008206d453291b902ea146422584e30bf2102c2f78b748bf3138c84485ef9e3e1fcc55a8cfc8bd310c4271908519fa4db4843877f0c5a194482f81850a5106d604880410896190c9c285070a320df41bb81b5118d112e04881750082190c2688519087a421c316905f089606142dcc52926f61cca225c1e515d20cd45c341739dca502409091b91f32009c03780a508c901061a681750122112c0208f1f15aa2b1c24e81e51549010604886430896138c0ba80910b722f140b98b671e660cd42f49557086a2e8c2828855008117a6532843d2372141402045b98862112c2718175012216e4282885510be01045b990b517f116e62258175087a16e426b8bf28b7305d42718091210618b482d83350b7242ec5ad8447170d112e0ba915b0896134621884351745112e048915b087a140c8ca84532afa13420bac0910c860d04225817508622b6c399909529a22bf22dcc18b031206146318f9689a325ac281837d1ee5112e0488643012205d41a085f909a2146427184d50bea35b42dc81e50bd20adc2258ae08b731354a68877b0ef21bbc38991310f662abc4ce8b2c89a302441a085f909c605d426a84d103ca16e42828855008210c48418a6f0e6e1c4c5578b348b7310f421885ef21062df431685b88bf30d042fc8519012205d426a873d087a1b840f28a41066a2b2c21690870c5a417a39ec51901224e14283837d211206d628c81b48dc3135424e45f9812231f422980910a0646541a0915b2afa10f40ba84d10c8e2f0c216905d210e0df45f044d18682135424e8174889713446b4844a849f166c2ff858282eb02443218acd068205d404881950bc6093c2fc84ed17cd093e2f181950bf207920bac091049e0d040ba8507270a0df426a915b0a3206d484441758122093c0ba834109aa1cf48ca850308a655f4370854510df24d45ac46e1887a2eb450d87d90dc11cf65ef854517491b860498e04849f05d41a084e30c0e1cf41278519178e2da46b68d690dc11cf65698ad71559093e1a08091049e141442a860709c64c3439e485582421184857473d979e2d9419a95ab20c21dfc1bd8651190a4082127c341049e0242303c4d11cd9093e1278bad1742178c086872e849f10f4271824f086a181cad5877f0ca22b6a303cb7109aa16e619a905a849f10f4316843509c617bc736908282eb02441a5817512d62f6a0bacacd01220d2cada834109c605cc28c8bc709a24dda0b9c091069656d427193432176498c85581fd014e10f413c8383070a3c0c7908a61140d02461a08645012205cc5638ae715ca4e2c28a85df02ea44743814173812219141a0817315a22bfc9c585150cba2bba0b9c341123a05ca0bacadf078d05ce048864506822b3c9c58515159217d42ef84d5089e443c3b7871902e902460b98c1d0c8a05cc5ea834101220d0c2f385790862466c9b8876b0b7218145cf4091982214549c58b3d0686303c5cc885510de497c3b490c50ede1c4c3b887310e02179c127810917ae136c5fa809123762ed20b9c64502e6181c1a0865d185e30ea2f7c4d10bdd197621887268c0f0d040b9925f0ee6194417fc43115b505ce5f5864502e60d0492f876f0e320bfc5ed81770aa74b5c1f1c3b323de2e6217fc5152716497c3b787130bce13541278b2482e70d04607925f0ede1da4389871917b605cc2fa914b0e7a0f8c2a9844f0bce18240ca865d09aa181c18a82fe976f177c61f478186c21e045db45e996fa2e3c26885e897cf2dc40bb8bde97c710f48c845ef8bde1eca5dfc40910952ef622787fa97170cd45cc4aaf8bc6093a552caaf02122a9255ac5e30b1e4db43bd86ef156a2fca3adcd85171517e62fc84d5089e44343ad86070bf2113c88687330a4e07142c795ab23d64de43bd817307c61c6417f49cb867a3a02323c64713952eee2f9910d22fd2dd67058eeb0c5a064c8314ab589ae1134a9c93ac915322a45ba4a41971e1c345b148b391660d0c19e8a4093db28f44f68ab4947b0cfc19a8343141127be3be8c8b0efd152e51e854b068627ba5c4c5891df209da59fc0a71aca02a259bcf6b03063762594cf7703023b32590cdcf03063d7a580c1b72786362a51ecb01067e28f2588c59d053929f659b810917e122a64548a7c95d7042458f49f3840227ca570c17717fd1bf637e912095af08045504acb82ee2eea53ccf7b030637aa52dcb3f17ed083611b820c93db0cd419c89ec926b080458849279e7a534248fc10914b51b8615b86e0920f2ca45e7487d94f20804528472982ee2f42048c57907ba10bc394912107ee02448ec46e1821a569a2fec343067a2ab21efc343067a2ac21a0c34d12660d04321834d120e24d41a0938b0a2a249c2bc891f089e177c885434d869a190c1a04309856a0c221a6c4d318020f7c61b83df06820d346078ad687bf0d041a68c0f0a6617fca6484ef07be30ca277d20f10fa20121efc5790bbe1b8492f876922963084609844f09de26742a98acb0bfa2c821a6cc33069a15e42ef83df02ee308256bc5790bbe308c60a939517c524de08b810291af134c56b48c189a6300a453c17716811b865708aeb272a2b2a1efcb8117122daa1a6c3410a2a4e2c61843418dc20d0449b88d71d220d2c0bd938507bd0d0646b85550dc224d446088d70682) (ReplayFast.packedGroup 6 0x43dc540464b9bde060c7bf400d822600340dac62d0c890036089800d036a299498e91b8836b00349e18113019e06cc322938527c656d48dc8121070e01bc01380c105520a3c70a93b90bd206d42afc335067e2b5a0dac36d14f206d41888b0a88475184154941c836b05dc0da835d16850db67b78ddd1e3a09b4325410b83ce157c87b40cf90fe5022006c113001a4c4c205840504f236340d781ad03a60e0c1c28e230c8a43641ba86a713d61a2412e833f019e0db406691d9021628c40c58d9084bb1a242d985b0801b044c2118403082a0034322862514fe097419a833f126a0e1c073895d15ae097c0c2866a926b010408986450c220e0449a8a0f28c2507485d8751173124d6a19941e84bb01040898645270a18446d8825d070e24d4073895d1a02387c0d98139096e12fc70a85db290e2a9212ecdb10082044c3228611093606541c08a0f03625184a0e822f04e60884a62825d030243ca507ce1f036604dc25e84b7097e4a9c18c85db12ba088450789dd03c61d3a006c423022606bc0d680e507060e144ae8645270a3854006801d1e06439c511870b15a9288e19a92ff0fee3c34526401d867e0cd456b870b159e1fdc34492ff031200723fbc36d25fe062458c436d819e0a14183cd091d4a0b3476340cf819e0b3c1668e10819f062470b400d822606b421183830c8a4e143128611070a06bc0ca800d1da6412c7308f2729c2401c083810b021a0a14181836d02ee2cb2006c04101ca25740d681af082a104424d819515b6090c3858a2325fe003475b8e4f1e260c1c01b81070216033c33e400d9c4a036c00687f71003397c792819d1fbd1fde18a831115c21fdc0bb88009447090c96786890faa09cc06d823114463894006831515c3476477f8adf850a391a511c20f2496288a56dc041295a00a44ee81fd190643bc511400d9d8a09b4085800c94473d2c3028a2295af2b3450244238082044c13c81af035a07441c183850c8a18a49c287431c2a108c19a8a0d1e06439c56892f915ab4eec14b4ad1a5fe3c346958a4c941b0cfc19a8acd25f209c497f8acf1a56545c67682cf14192b3e2188a5c959b10c44ff442384f206b40e881af0e6e2b1c65284228e874e141958329032217342ec874325d61322563ced3030e37ba211cf49158e1d0c188831525d6108a563ce150e6e3d247a78191268e09dc14e89db062216cc97f8d2b14a310c452845b38b66092475144239b12108c76a8e85025a3b42211c187021a35e46f68423163529fe5038a7e956b062474745e98bd206146df45e99bde060c2f44a5783b2295a552cdbb144529fe88485e884bb3b4c7428ed51d26148c12e4a6f839e079a524c19d1fc1281e0c281891d3109568aa909d065508467dd8ed682270104ac882110226190c28582548f1f134c53f411380825644108811304ab01043008517036e06e49e18d3d00d1044e02082110c861f842868a0706f61e3c09c93c30226180428b86410ad606e489e8d3d0b8a291c7098254948f11448a695508227143430085170c8255541ab81b908a2159430086131a7a044c2ed847d090e55441739346940f01043008517042206dc9e18e8b04f1267602680471cb924d676281811edd0f7e0c08e1884230104aaa8a070fc2190c0e9838506fa0f7c52395912812142c02086010a2e1904aaa893503560b741088215042e4c4c52b827f0ffe2aea49ac0410c02145c32085690ab606f469e87a1087a2aec13f43df8082180428b86410ad60df41c281d30c861f845038613133a04e49e1959106560f7c49a8e2314de2bd431a8be287bf0df402086010a2e19042b58a070fc2190caaa81d307060e144ce832b278604e422894e70aca0f7c26f847d18ba3f7442643dfab221804320856b06561144aa883b32202310424a85dd21b22bcc68d83df149e10c43818dc51491293e2fe8ad087bf0f7c577499d933a0102520c5eb270a3fa2503c0412aaa180428b87e10c8215ac2b4864307060e141be8a0700a204e49e181ab2ade0cac5c58a410a1640b48278ed72016399408682850622294a520c0410fc2555430085170c8215ac1958b8b03a6184c520902d126a388c5378f23209e402c73282850622293a537c5650ad64c6ca7e8a6f0901290602084510c02145c320856b065615a4ab781d30aca14345208e2308fa09544268a6f93ba521c3a74a418082180428b86410fc215ac1958b8b14824c4c68d4a4180821f8422885172aa21804320856b06562e2c62e83cf1a35288e76a82d11f71281e1be83830082145c32186010c8215ac19581d30082145c4e687e10c022e2c4ce9409140e142c22c83b9099a286e9258b92940f40b48278f2b1dae0c0c0868b32933b180428b87e12aaa1144a2f84c707a20f140158f50926b11445118490807b3df47bf8daf1e0a00f224fd063093e3cb248ed3b71c9d231e76c81871be91cf6245873c8dc3521c9d840ad81ce02b49a244138dc2105420984908fe7061c76b47b39f3a390414288de801b396c78e800d1fb51b869cd94710dc252b239ec16323a51cdea748eb68d43162435046e190ca08c42bb85c1080617e6a8484908bdf26043168f848bd33e643168f7e889713547ce41b588622f7a0bac4310a521cd43999131181102468868c9a80830d340488643036a01040ba844b158e2f147998bd917a2)) (q (ReplayFast.packedGroup 6 0x4f0c312804108a212542208139001a0e14463857d21721d4c118823515c630c431a8db28afb24d470d436d801a4eac089864506fa074c0e8804106da14242be8a1706521d0c22d85cd21b213322bec00d03a2074c1c1836d281214240de81130c8a0df41c281bf1c2a283c9258bed0d4e27ac6d98a4304bb09742be4a0f8082385426290d9118e283c6d98a438abe1a6621886989123224420d4935926a276a507d0b925d6064249ac339067e2d3a1b6c00d037a0df40e9836d22aa3364195436d82261914314800d06fa4e140e98385037a0db485c8bd315290db61b681130c8a00341be938528fe4f3c46bcdb30cdb2aec2af88c68c6b19ac31a436d808200341c1837d0226191431481bd270a114431284c5098e07a42e686030652235c24493b3005e00b41b68bd30cda283c49a8b99066a08045544a0fa09a18148134935a0a22e6419a8afc8cdb00b410b8383070a044c322800d00820df424d8a37184a24d43368f0d13fe283c51f83611539283e19a8b0a8cdb283c3368435153d283e0168217141e0cd421a8b60941f03c404d8a0f062209b2507c0db1e5a40bc0a5867c926b044c49a8f0d13fe2c3c19a8aaa926b29c421a8a3686db01040068451098e180c26281130c8a0df49c281e9070a0f1403c8213126a044c322837d070606fc78689ff007a0db24ffd5570c0a40a249acabb0abe346a46bc04108a2131c301914d098921fe753818921e520367ba815102aa3a6a396d2ff2206446235ecf7b03023b3a2f7c5ef0a46418a350c1bd02723f5401941b59be2061c76a4115a2123dfa067c03310ea3162006c115019e5244020843d191e003455d850d022606d40d993c314fd06d628686250c52323c35e40cf822a044c35093c3019e06cca30941d055206d41c3887f27c5033e1be80ce8d43045420a84030816003402081130c8a18443168625270a235c39a81bf286629fc35084b7097e40cc21885db15a62b2456282b30c1617ec39646a1822619149c28735286606fc30886a1070e34040d9473591ae1a6421885290e6a1ccc8989095101a46640ba8adc901b4db457846a1822619149c288d7070629fc49a9033086208045694115801a044c08a850d1576323c21e85e9037e06b40e8838304aa2cbc1b6c36d072f2be4553820115650db62948733212a0c548a28afc862b2aaca688aa084ab0db45634115801a044c08a838506f609e49e181b301c20954155938511ae46e453285e9206610c456982011559045608981b502290b5e0c18da2822b0aac9c282d7001a235c0898387037e50240d68699022a388c2be843106d904560898041001a0aac9c282d7070e06fc34c81d3035a06bc46b84310a521ce43988115217645541cb4115a70a235c16b8387037e1a642189409062a0454202836d831229b208ad38505ae045486c836c862b15f420290d906291a6646b8ad3158a163c9d6457d9e923d3c563903306063a140c38d9c86db4e1416b8387281206fc46b8315022a10ac98985290e721a84398836d072f15f44068fa6822b4e141c3940911ae06449a390b9022a0e5c71f90e709ae290a1cbc431159205dc55643158e6e0c5498986a11e720db660b8afa862b3d3c9a38ac7022a19b481942d787064f8c13c42ab82261912148c0e321b100f619a833f13e10036020800d0a12114428686250c22323c16b8385007a524407394ff036602944ae8001097e3faa01ec2d7070a0e04020800d0a12114428686250c52184421e8c8f0226065413c85e927864f3c24487d903660384a2582550dc60cd4100866b051e0a4405d82ab06da0c5401e84bb1e9a0fbc2bb812fa5d2330201ec28f08c6126c96d8eb9051a0fbc018838903f600f451c80d9225a1a6434281cd025e148c79442d78082003428686250c52323c16b9491072e27fc308838703a652d4958895d004e02140008273290e43ba4ffc3831c3d0e5e00682d729220104284850d0c4a18a43088c8f02260e5c35e83868f8b40a4793900714923982335c7d90cd61b8a35ec50908a2143430881d3296a4ac44ae808513ba021c000864797a615dc2ed86030b410e5e1c18a0f03664f0c2e042d78082003428484510a1a18a4647811305ae12b42578c6d279e11ec13c81af0706191c85d934322aa56cc19581fd0ad615d411f86890a7a0e5c019821704ba34ac19f87c48c8f09e40df843d0d7a0cd432386e317a609c456890e68d7b10f4337c73706eb168c56342d78082003428484510a1a189464782d706ea0e1cad98329035a4ecc2e68495065e13221bac00d0a1a323c16b8375070d19ae2f98335076229aa1bac041001a143464786250a12114416b86290c22044c0df81af035a1af42448375066a191c000866b0c062e62323c33f066a191c4ff8a0302ea28121bac1d1023603ec01681ad035e184421e819501363294337837519ea29e41218bd3042e29347a5880102b23094570466f893612d46938c7119523144ad68d130cde052c63c4a7983fa28e421e8ecb1e96168caab8f2720aa0564511c30302591af621e86bd066a1b8c78190e7144634fc56a46bd887a3d2456386e3062205dc589842f163d0b5e21e8113061e0e0c13c85e9020a475c3ec95b30bc617cc3718335056e0b5c8d186bc94030cfc19a864714021a445014a4da0563ca4731819d1fc528c60c18df08cd7) (q (ReplayFast.packedGroup 6 0xf54791801d20a639940e590568273041c00680b502260df4322838303a60104711813903fe114426f93851a9a424c2f580a90ac6125c1d6832f0062517c0fe85cd065a36cc3a194f304222aea0ffc139016a041c711800d02260df432283850706074c0e8804109d6492c1e88e1d0c5e4e442c280a903fe217c3a1825c827302d40838e23001a044c1be86450c220e141c181bf008204e40d594a70952217c203827f89be17ac5208496820f02d4089837d070a0e0c0e98645037e0034020849b2a6e09fc0d781ad10be119470a87351e46007476b9061205a402c8278f2b006e054c08384b781b61d3a232c43d21b216143c6862e84ff010400681130c8a54dc13f8041096e15f213fc041001a044c32280b503a60df42328491096e0f4c31793910ac61614054832b0cda09fa25bc041001a044c32280b503a60df42328385070606fc0d5885f080f385439a84071e45119621e90d90b0a18bc2de85c30985101e00e906487a716f42e184c6872f1fcc6f940e99dda101c84440b5801a010405a80e927860e5c70981b2872f4f0c63780e321b22994222811b23720f4c22e84c90b7a123a074c0b5001a01a4074953d001a044c1cb80691a5251841a98644884744e42614397816a003403480e91a52044c0208377165206e40d984b7097e191430883530696189c86989dd27fe176a00ad1d90cae195414286a30dce391400a8e7082e739047c98f9109ca03343f640b5801a02d40b9819f1a524f0c21181b282e70dec05ac00d016a067c05a800d0226010435f8173190e059c9ed86450236184407d90ef16010b1e7c581831bf505ce35f93c3016a35dc0068113008219141bb86110c4e18ac1a5817308a228842478b0103660b1c25d95050df20e5c4ad84f90fee148c23247f79b6e3e4c77e8035144513e670481831f390b1e22893c308f243dc26491d313ba0b1c880806f03c64d2c0604397872e0c44ade8b4082e704148dc8b3700ee13e42d181728d7f02d40068068871f134c42088430cb502d60068113016a34a432286a1024246e4017802d004e01dc03a806f014a0e3c86946a1a70a1afc59f438fa72207ec35040b58226010405a838f0c8902d60068113008206541bb82ab10be0d4ca3081b9036612f425b93c3228253d421d8e1512b641ec2b38dc9050a02d43a8c52303023ba205acf931d3a02d401b950088e73ba48228fcf08e63d0a3a7c3030cf91a8698892c0844339047ad8efd1eee06747b540879dfa3cbc7bb8e9d18863e2a006c2ab010e08840068b008bdf17bc350818b1b710886043800d0442108c0dc46a1830a17ba110c041010e0aac316800d070e06e40db9461026e0882323c0e712b918ee0268047133a181473943ffa3aa488415843cd881e0ffc1c683cd21d60f12314c18103063642312c1810306360a08aca07022908861bb92a7063206e411080830e9e08bca0e452d8c0a3e5a26ec6051ed110ee21d8cc31019135e8808891083601cc8d44449842e0854014807101810db626e8f18864f55b47c0412393da28f44e540cf94623e02043c113070a0df4322862906da021c20593d525be50d499d807904e600a40fd408786da0df40e9895d06da0104089800d06fa19143148625010e14242018411024618441c28383037e14b402881390356385406785330c0618ec04f8cc90e16176c2248875095208c41398b890e6a07642c68327003a0cd487387f714ba297c0ba8a68864f0c9c26b8e8c864f178c32383271e0e324c52943278d320c9c59a464797fe17cc454463b824606fca56802903fa1cd43508722819f0144308863b0002027c664870b278216842bb8231019d18ee0df8d1b0d421cd2296c041022600341be86450c5218941b680870a12074c31d809f080606f42968751018114b6089804106fa1914314862506da021c0df86470082044c006837d0c8a18a4312836d010e14b42678509070606f40e98e150c76027c0008403024618440df80c1263216344368f27209640a47698c4b021a301a436d3590d3310c4335c90716e114b6089804106fa1914314862506da021c0df852d0c8f2e2c39a452d801a044c1be864507060e144ff85a32019021e3088451270a52d49588029004e021404390bb00020b1c32343158a5a1ccc84a8315066a2c0c5878447160918d63358aba8afb4bac262447b9e060cfc19a843513f90e8e1cb95a9067e28121b6c37d070a0e0c006804127560db409c847b0a1215f49a190bb22aa0cac50b832910da40ec2b5823f08b62b8c88d822518ba0e8c75881908afb01041b6811308f614240d593c30c8a1894314837d070a003431a83fb080a1a642be82972776231c35083bb13c2279408489de8d4300f41888a008d334eac09c88710c2242e4801823119921a8443a93c118b115f61b693c3001a044c2be836d001a4f0c1be88c68c6b0db4089847b03564f0c1be8385070606fc00688c71b663854506869888f70db40d5800d2756010409c88712786044c32286250c5218441be838508a24e1431a94a728fe11ec1d585db11ae0cac7078a1691af332446b463586fa044c3229385008211441b693c30c4a003424a86350652283e19790f08c6b074c1be81130c8a4e141b693c30c4a010422884950882003431a8d3f11ad1d0e6d9855f8abe2aea31ac1d306fa044c322938506da) (ReplayFast.packedGroup 6 0x9b40d185c1005609049a241a3813e211420985dd168630ec61887031645041e006889703962e2c218830d152100de28581a3020e00da0f1c4e51e91005600680150c86147a0d0c4ad1ee104f64c1820112dd021e006888512b6021c83d4039a3ae009c2374015801a00542858039033e01a41638377278654141ea80d3060625b4064c17712ed00e600a850b001a03241bb837b06ae096c121826904de1914309863f25c604f47b29471003a03d42008039193e0544a7a92e3032210f41f7907b0a5e0e4c371856723b20d7c7804191993e3d940a894f509360fc4206907b0a5e021c25e81730ea222141c781a0810f034c04384730a46221209ed3c3024246e495e80d3005a01d453282070ca9032600a850b1a524f0c9f191b9257a299412f8386802b114400a80c906ee067c13c850d2786475c9e782ef01f61914300884d14de1322064c01508a20034064837b033e09e428693c3279e122424586450c26180431f84c914de474c42690f700ea01bc5328191027a0ac40f189dd22c1078e9e282a0827b12240c8848b21ee1b82064c01508a20034064819f00d20d5c9e186450c26180431f81e3173610cc09e84c883c710f40698f011ee504f6510813d2626299408d91d3005a12340fd8808827b41a421086ab276a4402064c38701ea003400a838706ae191431f86130a1a162409e93c3097a221c35a8cad0b8210ec0f1928707d2032498983fb0aee199c01e8d2b06022962064c0c904ba1ad21f4c6010c2616242288487109a4d342a4425d8b12090c6c6841b0d560bf47248d2b23b104f600a838706ae191430086130a1a1144264813d110e08c630285fc83c7162484782750aee0bf41f494e5018904f6537858908a2122c25d401588a2126c006801506ee04f425684ab095e137c31486130c7e4b8c99085bb03c634a42428483096e425c6d341e382da14349e7847d082a08c40918db1268a176ca38921303c601c402f93070b5508c60b6800d014221642a189d0827b00541bb838108a2003432286130c0218fc971813d1a5228849e191d721ee13242dd802d004e12349e9825d046210f48ae8f01030a417212ec00d02462e9c31a423181424c4486c912a827b0034286840b027a4f0c25e93370a86438443f413d801a4b8c2288411082a08c409e92a721a508c601391d704b904f622884c90b761054006809f027a17049cd93450b8a08c408183c113a104f68eb82ef005a03ec2ed93d3027911be95380a4802b11bc07a86290c7e11bc1ab837b001a4b8c300861304de09a4121845108c618bc510801d28e2100424893c309920e4c1f783f107fa14bc01c86f908f626fc4ad8dc9008e005232ac1f3137d18be1ab92e304de323c20180a10dae14cc2e084e1a78633aa237c00d0caa12b425784e109be18a4309863f25c64c841c3846f0c5e34a4242848318ae474a32ac6290c26180431f83870caa4f0c69485c1015a143232ac0e7001a4b8c22884c921b218bc12fc00d04be18d671389be84bf003497185bb0246225c0e5824304be256c21890411f963e6479f86f919f518be00685bb0a1a19e40564629801a147a155c2ab123912fe5a38b8e846708cc909426d897e09b479283051fbd0f4e22883d324921312312c431039517f6314867a83bb07742ed45ef8b8617442e585d508a254c22dfc87d14b906360c68e0a8afb00a488244bb897612d487b8548892f039c24b44e5831606246c344bf84da0c0c1808f08807300ec01c8fc4892f02b4a81446588a2125a110d1b9024201bca6341f383e6119411044018802543a25bc4ad2145129e77681931c1905460a88155192105467bb81511d3911ee72b90151de63eaa232d2cd1b92148c7a18ff7033a4112203d02d0316379a1eacefd030636921d1c459098a131c301874a865f06140c58dac862b176426442ab85022b7a13fd0271002400212ec5c1092a16fca38421182b2054476a41138422400205acdd503063d9a020c1831bad0036020800d2aee01040068513016a044c1c2837b036e4f0c13c4113801a010489280b504ba0df486e83830a2635f42b48575270210f408986450a06502470a88c70abe386c49a829d053206ac9dd847b04a9097605a811304ba4f3c6c5864484bb010400685131afa4e0421e80b502260aac281862d0bd217bc70a42119e261a2475b8c431ff507fe69f8634816b003402080b501ca44942b68ec0839717f46638a4e82a722fc1c340b5801a010408986450e4a524428981b8807b18946d4401d84b609bc2bb400d816a00741be8163165e010408d80fb07060e14016940908a24f0c0068113032a191430880a3270a353484985eb0bb610f42ad85630c06054c0d7829d042e18d478687c5007a2bea0a9c00d016a0df4089864500820074a0484510c2217ac0b1811b01f6028c2ed8603005a35340fe938521261a845978383070a074c0788027005e4f0c0df849b037a03046c0821300f20eb424784cf087a04e41d1855f0eca0c5209cc7cf14723b2c8168f2b20ba052c25b40cd88ba0b1408140379dae402c8278e6520c200dc0a98047019a0a149269442820f06246a28ee4803b02d4089837d0c8a00340208107027212b4253885f003a184413f401d8226191400680b50272217c08380411c4606bc636837d070a0e0c0e881bf093606542758e150e6a)))) (q (q (ReplayFast.packedGroup 6 0x6846d880e7015a53fa076c015003a00e413c8d2901da52c4a7f40ed802a007401c82791a520aa432290ab2856044c08a403986f6007600a800d003a03b40b5810b27c6456c01c410b81da007400a8615001a4a9c08594610152434c909915b004e478c1bb8d292156048c6d893450b1a18fc70a838f03ae25548028846821700740ee80ed002a00340f1851104a64b8c33183770c8634a41f49323021604520f1c01d03ba03b400a83771a524c8c3228115215607fa0eec07700f20c62085c11322b6068435e810b064e0a1446f878e8343189444b4113801a1b8c55d8433066a1af2085c3df1c71041e16e888481fb0e64001829f08022752076c01d002a18541c1837701da05940cf82ef01fa18f48e9940525d244fc66b40fd803a03b41c18377033e4f8c347801481e33dec0cb8f2481db0ddc1c18278803b005400680fd0a22007491e9149262a2f740768bb901ca4b8c40a837d0c8618f431f8107295a4ac4091802922b607dc078410781ca205400692e3177245245ee8511262a48f430a825d021613cc29f81070226096429b81fa822703c48ad8e4b061a2742085c00d25c6097430a918d22be0f0c76082590a86525c08380f181e2168c2b8811281e30c343db905a81db005407e800d003a45245ee85110c2a03b41be86430c7a18fc0858123034250248ad873d0a6603c20d0c00d22922f74337410b801a48f443981a1001a09c478b92ad22922f7495792ff0a7e042a0d0c73d281103b600a80fd001a00748a48511247a18548c683c306fa190c31e863f01da048c1cb93c3021e078c02f80df0ac247bc6d5821504da2d42076c00d21ba09c40f18f17072e4ab4a8588b325fe34aa00ec01501fa144430a800d01da13cc0d092e328560e1c321863f06ae0074134853309c2003400885c10826506a0d0c01501da13c427980fd0a221854321863d0c7e0e1c198835705fa120c0d0916d045e284c78b850f04ea122c2ae81dc83434f3c9e1833106ae0bf400681f30b76121c8ad91b902421edc03a802d040e254c0d08b7b030635d2243d3cf001a121678095070a5a18140c18e028907005407e8511110e004411844339e020d7c53543fb8a22004217ec00d08564c4c532843d07f621cc8ad875d237232b42fe87b705ba2b640e085790ed50b76269878f06be2dda0f9c0c51aca030a076c01501fa144430a800d22be190c31e863f070e0d5c17e92e30866007407686630db601c414f848327860b742dd820f03e5120e006907b09031b8c0b78f0085fb0e1c8af861500d236540f183ed1b821aac24082fd22d9120603493c30d560034062847da5fe11ee2dd81f2886718546e0801d174d0fee271829f22b64c3a0f1d15f0c2a525c27e85c32a6103f600a800d07f648f42198645215603f407292b1014a161c0148085287d03f61fd801501fa10cc322800d229242aca3e896b08e6078c23d847d0c0a38fa23ec55f0b461cda23dc00d247a1a9a239c9d519dd11be16880d488670df41fd4413991a4f440cd8181282a2212200c4ad09010fee00a800d0a4203f43228d8b070e11643168353026655f21f7c99511090fa61f4818515690fa67b081811d6d0dd629181811d7d096e01583ac834316ec3db804116f503f600a864501fa0df44b5940881fb19141f4837527860054006838706a618b431586272a0a2cdc0d081212372009c07e806f09fa469c2ba8569053a096a0d0cb372a0a00348c693c30c2a114ca4b856907da370429081a90342123c12d8dab2472469a12dc0c50b76075c152825a87d30054322850522b621521c7c1c119e50dd600a82d70c890b76014802d1ab6029216bc2a1232a0d4c855812127f646e20f9c2dd03e6255a150cb3f22b6088214dc0f5002109be075810e84bf0b5c7ba40cf819e0614685425b92a20c444a7421183ce04d4aa087b7199a060c62d41d7928e2534100894483473ef42fc416b81ca481200ac00d002a146a09cc00d0cf2039e13380e70ce2540c36d91568207168c42540fb8b82142c7b240ed84de19c400e86db2a0500de4328033273617140814015801a00541be923d070a0e0c01b84ad095612bc677816b01ca03b406f86290c8618fc8f7861313aa03ec8ed82150217041c33740fb823603ec242848323b608540eb810b020e03c67258d2c806f00541c1838506fa18a4321863f034600dc006815d22922f7491e93c3001a04ec01681fb04b500de0d1800d22922f7401b92ad01be52bc68b823b02c60a6412d809b9e2e4eea01bc1a3001a45245ee803704225324299800d22922f743008613247a126c3318b11047608dc14d812310ea33d41e080f101360dd4006914917ba50240b191d30e7a123409c4211801a48f4108926925fe096e13881230cdd08460b1811b005a083c93440378c02003491e914917ba126c8ed82151c4a041c1368f4b04be075406382a1006e362439b81b5158e0844231825a854317bc08d91e10991097e712800d22922f740a28163006e362439b81b5158e118c06d825b9a56294432d41a3801a45245ee8bb901ca4b8c40a81a30a1a02940159237006d068e00680e51a2e018440a81a325c6096c072923d2a42295c107425d94ae081a0d1c6010c26068a12dc663053a08eca5641a3801a48f48a492e317722f748ed8215006e114426483b322020f142488031020e) (ReplayFast.packedGroup 6 0x158c2b994710aea00541ce84e9290a3f0471490ee81fb0dd47b4403781ce031c909806f0ae600541ce811f006e18f4697403781ce00541a885730ad6158c0639471242655245d38575082e0d1c942811f01fa017c03894610b760ddc31e8037057e1d14120838d0d3500de2b58573174e41ec2b185752a92105c909805f28e20e742ed82f90722076c01b8875110a1edc3a88f9c81fb017c4ea80fd074e1d1208fc5630ad615cc0999548818f0dec00a834703c604e42b9926b05c60ba41a880e7073a0b2431e91750bb60104a82811f0262022465580c701da0c5c36783d501a601240f941318ae649ac00a839d0bb6010459b85bb02620a5c07688ba826315cc00a839d0bb601042ba856b0ac6014c0ef813108be08ec43a851a826315cc00a839d0bb643dc390831300f201d48f794c302620f0a0ffc1831b95078e0f18138834311fc271411f82aa047a063c0c7017d054e3b38316827300541a8864481cf0d3c00a409d8c0e3cca043c865092501062788cbe802b039c04e80870082054c00a8b3f270a088200ac0150082027404381530272191c39d92b9022a168c1f44153802a4aec04ec08706960052043c0870082005485d895d013a530209cc0e512b9021e32280870082005430b834902722cfc1108477091618fc31e8325268904e600a8645047a010404383490c2e0034971837d06ee0dec31f863d2232054c201832100e2083c09c8087001a010400a861725c619141a4823d06fa0ddc1bd863f2232054c201832100e207dc38a820f00de4ae429785bb0536050421d88f70936144425e850b1c92118c32d81c10c0a38da0a9d2b90a1a02a4288807100de07dc10781410b763c0478688bb06d9042e7cb81811dc5021e0438041002a042c4ae809d80e6017c037809d01ca4a9c0a9410b810e010400a90bb2981021e02080150c2e0d24322837d06ee18fc31e837b174e068404393c3218d021e30b800d25c644641a48ba7047a021c038820f001a042a043c617001a4b8c2dd8349174e484c6789509152e021c1108d971989021e334829b010d06861bd80150082185c00692e30c8a18fc88c8349174e0ddc1be823d0152029c038806f004e083c09d847b01ea0a7a099c51f02661482085c29b08f5010602080e78bae00542b7913c8083039c00a800d047a010491e810b22aa0ca4195820f0b9a15ac09cc53f13a1042e1be8041802a42ec30b804122aa09e419485c50b9a0b148e980b5a3ae2632020c0152176039c30b831b001a0d2c322863d06f60ddc31f86310342010413e82392536446414c85c52776474ca98806f028a469caae80b52a0a49f42448d0506de28e46bb86df0f72195a05ac041002a0d2c322837b0c7e44640068617034218f494d85c523a601bc8d3955d278608e414c81452a6242ec9dd827d01ce3654318831b0272042c0ff84891a0a085405a843112e20c444b142159aee28e410a822f04620dbc18186dd0db21994a4c8e3c846335dc51c82311a6e4762118c523030637da117c22f06de0c0c36e94471e6d08be7c481831bf10856006897a83ff0dec18d82c701a20f541b783030dbe07ce3d586568083039c00a90bb0696068432283770c7a185c6ca837b047a01045908015069619141bb81a1278608f430b863d01ce42ec198800d06f6365408280412a0a07fc03a820f241a22ec2bc825f040e11dc24585db056618744a182a5129d01069e1800d03e607fc03a820f01da22ec302804109b903b60768303060236640c18eee81db03b41828dc703063d5a103c7b70a22142a0ffd1b90916474a0f9cb37058e0f5418188ba834300541a586450c6218fc1bb837b047a42ec073831b001a01a444386b5195a042c14d843b01d609f411c929b234a06841b785c50bb2075c36c8d8d092a52645df850e81d703ac01e8301143903ae10b820f23de01c486c810281cf039c00a80eb02c6046c162837d065103ae07393c3002a003407591550b760486416934881d7039c9e180150c2e003407585bb0c7a0dec090929b0b8a474c03791a72aba07cc68280f10b4609820f9d3c301a5048607393c30b7600340f940eba4b20052073c00d03fe48f400a820726864554107923b0c2e42ec194832b03ee0b142b1856b2452553c075857101ce04842d8833f1e7103ae07582b0840f0df40ffc01504f20d2c32281e386ee221c14d823083af01a4207858a83431d8437d850c82d713544ba413992f20c444b2412184da28fc2d989d8823f052c0ac8efa82171eb418887a681e3366c1288ef081db3bdc0c18d9e81cf34ac2b840cf9f9e0b4477440398c7a191200ec0f10336069477a4015801a005400e80e7278600e4137810b0542033c4b590ab2372048440f80270bd20fbc8b085ba819f005400e80e70072042c006826f054203b406793c30c8a144408f915b237204843db806f004e02fc2dd411f8246003421e84810c95044e26a84d08217007400680e704de4f0c00a82a902160b5c96e86450b76144431f81388217007415782a9002a039c01c800d04de03b41c093c3019e042c8dc8121004e02f42dd87b70772299432285e921563c02085c00d04de4f0c8ad80c3087a16ec24240eda79e4af4076819f055e22aa076c167279e067c8af8ec1023d039e00e8385002a185400e800d007203b413c8d290c86144431f942b022a)) (q (ReplayFast.packedGroup 6 0x48f40d788712826045c9d68134820f058c07292b1270a4cf2081c047028e040c00092b90c5a0e1ca1081068207051c023862d0002040c653816708fe01cc99e8130820705a4a0f4047828e040c0b18047237a06bc322940b0a2a0054a158faf0a15011e0b581470206058c3228383023e03940238d170341047e2ae856f0bae14dc13b81e70a1a145491e81f905ea0542023c1030aca0e0c322814700060e640b581630ade14cc29b853501ca2ee440a8d17035e0f2c14e8047042e0f64a2e8225281630ec00a82c903ea16c41a2811f1a6105ae1be8103828e040c0d092ed0a221912081c139070e04e40a3856f0aba5084139810302d24ae4083cc4d01fa041c2d8416982d2502a081c56f0aba09cc0814169a86e504a0a3c1470272175c1c182f702a30054a05414781f604e600c940a826b14cc6034133835649aa098c0eb281503ee07d940a825f044c69a411f8026000c01d826d18d2344a089cc61191233a2085c56f0aba09d4aca85b0820f091c1258c48820732e4ad785b081fb31446a48cda808f01340238c7481f736c4a198189190103ae974812f0316311a073c2eb070d008601080610239031e07e8970811b092406a406b86720d144c8403796f238c200cc37d06f6031c01b8533002a0d3c1a8856d0ade14d41bb864500d606c428b851507960d3407580710bda4c4c07d816905e20064a1e863b011a118c05483f101ce507a075d3bd1a7101ae00a83510c8a0ddc063803700d61444257926b01f5039e0e28ce0818f0dec00a803706a20d3c07380eb0c8a14541bb8003073215b42ae82c90366518420d8c8f018d03ae07380370a664384a0f40e7806e004c2998015069e0d44001803b0a6e0b2421e9313039e0fc40fc93f701d6084c1bb86450a2e14541a681b328c2031c66b850b038a118c07387ed1a3103ae01b8537002a0d3c9898a65087a14cc2b2856f04260a641bb91c11a72040c09a80eb2ab1040ea46851b22be456c95c821081d70f5c23f837e81cf03b49e5406ba9b60d3c2eb853705f2519c0fc4039a87a13ac09a403786fa00dc00a835101d500de00a806b05c60d4401b8015073a00e201bc01500d60ba41a880e7059200dc3228517277a031e0d99461018d00de1bd801500d60b8c1748037068e0d44073839d24d6191431f863d22ea176c0819461174e16ec14e810b252a041a085c29d0a36114c083c88512a64b344ad82851b91040e00a926b0592031a075c6130c89031ea8282c718960f52035c37b0272184c03580e7002a0d4406385150a2e00dc08181070272184c03580e7002a0d4406385150a2e00dc081946103660d341ce94f50c7e18f45d3829d20f61adc4ad81a301d5040e1a6850d01524cec83d829f0ea2112c26840c786f6040c03581390c2600dc06381078c7e4d12063c015020601ac07392b90272518401b83510a1a02a40538511053e00ac0148027028616ec1bb863f053a031c780810b1e1a05ac4bc410386f604e4309806b01ce040c1f89461006e00541a3839d29ea0ddc31f9509174e0a7483d811308ca054464f8107053606443a882e1096a05ca089c03701ce01aca308139002a184c081863f053a2e9c1bb86db0a3613f4a4b85d91092138c23e82f8820704e4073806b28c200dc00a834704c64cec83d863f053a1b8c2198c9e81fb261410089a881d71d443d9406b86ee0dec00a835100d201ac09c85150a16143428b8613006e039c31f863d0d6a03f40d980eb053202ec874801505f20b040f08291020503f600a839d022503ae4438cad0c62065416481b3028e03ac01e80ed05025094366837081d7184c1ce92ff08920be48f785d9057e0f3424a85ed041d031e107821700f20ed2035c01506a201a4063850b00d6114428d406b802a0d440348377018e142c28680e7006e19141bd863f0c7a01ac0278613073a176c15f82c110d215dc207829b0929031e00a80e706a200dc034864506f618fc35a8613073a13c42798577018e102408140c78a1e0a6c0eb849480d71ad44438613073a0a74063850d0a1601ac075805110924d3468e85db057e16aa075c887195a16ec07588bb057e088c07640c78c2632b41ce84f10a22176c68a82bf0b7603aa044c39d1a9500de0738089242601bc2b99461006e00541a8839d0c8a06cc28b863881130dec0638573002a0d441ce808905c600e602080390bb502261bb801506a2031c01b81390a2a142c286851701ce1ad48b985750ae6158c1ce863d01fa0afc1608113036602243a285ab074e0a4420d4113a69e299408140fd8c7a145428685170a1615d42b98563002a0e7417c85db1bfe11d40d9841b14ca4d3a063c0370272145c1a685750ae6158c00a839d00d20b8c31e917501fa50f423c841f018d03f61a685750ac606cc3d080c7887a3dcc08984f8806f15ac2b98563002a0d44073839d018e2e9c909954900de00dc17180fd0082176c31e813881fb15d42b98563082e04cc31e847905d900de07380c7242601bc02f85730ac615aca38801506a20e7401b813901fa1ebc09882c1027503f600a8351018e039c2b585730ac6552401b84110272047c909805f174e518494294710b7603f41bb81318c7a04c207ec01506a20e742ec939b040e221408585a301f904c62b9839d05f2176c0ed84f110ca142a08fc0e7242601bc02f80730ad6) (q (ReplayFast.packedGroup 6 0x1ea21a6c34d139111ee3ed847b0f9512062c785a488fb26bc292447b84021f3223cc7fd0fc60d6440744778bbe443c3b9865110ae0bfc41c44758c8a532443d446590ce205c1b087e4862b015402885cd0629117e3f4907c88b30154028806100ca13ac262804f1cfa112e5bc84d5107d10ee2c88abc8867422c30f442f873a26840eb441f867a422c9ae4417a0ea3fe41409024882737ec6ec82811b9510462c883dd085e109a03ec57f0b2a18248e287710ed21dcc3808707212a194485f919f2166487c319807d050e16bcace412b8256032a206c0df021d06667b181991ca103d6321851f08a2140c206914101ea25aa206c9e70a2225ac1be926b0696279c4b5801922b624c4441888f087a10c413044018a262ea2090c34b0aaa4554090436d8ce649ac1b643f9a4524abc30081f281fb03f4259924087e739a44f389311cd200644b543ef8af2177c19e8c9687d71a34a3543e985c6075a1efc6750d2a35421ecc00d11610f5e1ce8fcc87a309c43a98f16816701fc05943b987e252421dace3b11590e66a5384a903ad0e3e3f38e328327092c0c9937c871b16748804299821226ca0b1c12302c503f60f990fc815b0a6405680fc8717145c1a0424f849e1dc21bfc517063637a21bac45917564492036c363066e01b419187690ef24292048c44d01210c1690d83050189080e328871b0a4e1494101911486e715e49ca42aba052312c793419d86e6062c0ce427f80a609fc13687de84ff0aac1c1827e833b374c6cf8d7b033a371a1b9c18b1bbd0dc619e83390fad0dbe2c8873e866708d44db416382c60cca1b6ce9f033238821b2ca3323da042a19fc33f116a32c4478433f942a232c1b088ae819728ac51280cb13250c9e5a2810917190c969de82f6864317dc94843058116076a0c8c19111c10bf64f989fc85df05c4176c177130d0bae543891f14d10b76467890111c50b5e24f905885a326444da810912fd0abe2289550811305c40bb89908003000404440ad800202b214cc001092d0a460008320851b000427742858002540a12cc00104b1095e000825684eb0004671426f8002337a133c00114e5098e0008cbc84bf000463f425d80020fca129c0010f5d0946000884c83db00040f6420580020812120c0012a6108c600089ce845f0004a97422580024c12111c00128f108860008804842b0004a38421180020a32106c00105d9081e00093c083fb000494a41f380024d320f5c00126a1079e000933883c7000498c41e1800210320efc0010ead076e000857683af00042ed41cfa4a226b20e2c985133604244b841a382ee2df20c8c201119905fe0a18141004e01bc05f4173931208044ba4031805600c41f5875482db0d1c403416b82e2546c5c64161868a05820b4c5810afe22820b1c8b9113e0cdc44d4161867a251a0a8c555001905360cc8426828f000430b880523a504e63bb81358002038444a413191a20804472412f817e19ca096c987040225ca095c6311ce902de05494ff00e202da08fc46720ed044e08592e311d502dea4880a701520a5c01480b68217042c76d81a71c85042e76d8f8c82071e1c47840fd84ce53fa07dc5970f0103ce0c0849881d726e43fa40cb832a0d92001c077000502c62ce820c814716b4252405d82ae1f1a023cabf23b5011606580b0807705340964039829e1f22009c63f036d000e03c8d068003011c0098001008a3ef4001940a802700e400080a28007000c01c8001007617242b285330c8a30ec1c1837d1a4235043208d3327da31ec1a1801319664fdc4314045807200042e4856509c611cc05195530c8900e60008ccf00ba173c000803900422884a78849b00aa014400980450002000c01d8cb31aaa05241c586f10c9900e602e806100ca00047de84eb007101760238001000600ec1cc8ccf00ba03cc7de80eb18ae05fc24d80fb196601240a491cb025503ee00084af1ae103ae02380eb07ae1db49ea80eb008e03cc07d80fd00e24c3a07ec0011f7a157429b853503f607e408b82f1118903ee000810a81d700046b08ccf0a66504c6b883f9085a03ac48540f38002333c02e804700060e6427189d52496126c079807b07ae315c2998001118235c46b080fb11f610b448440f38006000401d85330a6e05140b3816d02c232646908cb301e619f41828c7281f7000466780eb8002006484b40478002359c5bc80010b9e288409a403998aa015402880010a6631dc42b4001a1da00e41c281030072011c07580012a3204e495c812e807303ec023853701d6000407e81630262047c08981f900f251f4283943d00720dcc6ab940c823f03ac00080fb01fa040c083811f0262011c29b81e70a12044c0fc81fd00f248f408b94130a6a079c2e485d50a6621c41e281ab0986355c2688d628227040c07e80eb008e000407d8107025d03f6075862d000204e495c813101f6011c07e9421022504e6098804719a6504a098c0fb008e17242ea81a1194e0f44a1c84cc823f011c2b685d509fd044e69286051ad503ee07d811f026203aa07ecc4d022603f2098c0010bae14dc1c182f703fa1b92075c04701d5047e1be80fb81f6040e023862d01d717242b281ea808f011c1c2940b002a04e402385d70a6e03ac9618af6808f05440a38047000218b408181070c8630f41c181bf0bae14dc17a81f90b1e) (ReplayFast.packedGroup 6 0x55412781bd0bbe24241c58893015e10449d38704837b18241f89245189e1dc444981bd0a2a319a127c28b1275051e9c5814705160554484817b1262093c26789e3127d093e1ee8591055e0ecc49f924526e61dc20a3c3f1087a24240aa80112716051c84284d5126505ee14583f10a1e0a2c48482bd049e17840bd8b79218247d449642bd92120a2c15e824f9232177c8e2824f122d0af60aa83f1087a2de4841957909c50a2e32182459262242412289151ca624f2122c155121224c423183dd0b2215ec49e87970f3617cca68844713ee1df424084db01ae1c0438386e9084a47941cf41bd87ba16442bd87010e0e1cc42ac83f7233e091421d41a9aaaa224a0d0c19b12b505b64a488ce82ab0fc432c414d8af2443c88587710b6a197a0a3c643124a49141278922807f183401f41058c1a0f841b740b3837a06dc06f80c0812302cc04881e517fa39a42c7891526d61df43838151136205345e4409189a6051c0f2834b020a2de404881e5168627046a98aec81232de42f085f30b1e182c226936b0a9a11f4048877d0ef61de42db82b30b461ac489882cb23aa29141458966820b07949b6877b16f217cc24e8b790bc21bbc389886b061e05b4082846b089a2f6a0a3c0b31cd2051c2aa81e5032a0034226858f0be62de434893ad08fa055421c87970f36493a0a3c34b06520af400689288243129c83240b3816630a461881e50be6163c319877f0ca21df4380834b270a2f042a78938816b173419440b3869602cc30885eb08a2180c0eb82c5058602d493183c0816b180c8ef853c81670d2c39d80b30c86348c28e90bb06964e14a6085eb0c8606a419491550656048492a85cd058a15ac29e91f7071206846328147276602d21c4c89311323c2a059c34b270a42eca6086431a46118c0f28483001a0e248aa8329065617342b5853d087a14648fb88d9142a37f483780b320cd126624c84a9093e190c2558b8509aa00444198b6e89572b0c24fc49f0c8612a424c88ef171a1c340b88b852aaa264224fc5110c7a1bdc25484350932167c3218b8513222dbc47784d5093e070429544a98932190c5ca4499893212a45c086010b3e2dac2ef849f183d12a624c84a9086a12ac92287730ca245dc47344ab8c0210d4254859f248a1dc43b9849f0ca245dc47144a9895255a424c89890dee17fc5cc44a9893212a45bf83e316cd12a6aaa898b07c6261224cc4990bbe167c5cc84a58bfe160c60f41a183421e4c13c449989322daa24fc5831731126692287730ca20fc426a86e30a490f8e2ef83e30e05125e1c78b98892700340e7817712d9123e4b0820112bd1236474919911c5122e04f823286db351c67c810506d9121e7348b7912210176291805c890b0d8c94c414d8b1e0f840ba8431029910be2918d7e803f007c217400f803e003a1bac01f06e90cce00f83328063007c0184483803e285a23dc01f1355021e00f808688f3007c62e428d803e0a3223bc01f0e2d11d600f874488cb007c7db445f803e16aa13ac01f04e9116600f86fa8897007c5d543ad803e2a8a08cc01f02310e3e00f8ab886e3007c50c4315803e132a156c01f134109fe00f945c84bf007c4894255803e2322119c01f118906a600f8876833b007c3ba407b803e21d2032c01f0559018e00f886880c3007c432405f803e1d52019c01f0065015600f807a80a73a5480f4051a0e6148c837404f803e122408b88d2804b08cc9964023873a184c300825f03fa142a010d38b17d1007e01186430f3a122c18a80210f6a0034243801f10622174011834d06a21164a689385175220ac4f7884e804320dc18a848b0f3a0184032834d09d20082011c31509161e741a683150c8a0044011885b004220ea011d4c9062a11da010c01f090e015402780510862117c1c7401f803e1e740a881a8803f1e7400c8475062a1464010806300be0954158879d003e434c23a81a9062a122c1a68053009e014401181b3037e0e0c13f8371033a140c23c89db0896334419c882680470084031805f04aa0ac43ce801f21a611d40d4800d073a0c54245834d00c2008c012806508ca0dc443c847b09d207e41d68a612402112a232c48b009e0144232827f070d11963ce831509160d34243806100ca0e0c2748e2684ab06a4029804f052e0e148b9402188ca1e740d4800d069e014402f838308ea0b2418a848b069a121c00f84830c8a42ac52580a5004220a412a448388ea0c5428c44758f3a06a4006848b00a6013c028851508ca0df41c283830c86155414b827f08ea0c543ce833d0bbe205c4098373101d0dc63ce83710f9a0d144114465a2e606a6232864308ca01843ce805f03aa0c54243801f0352147431685030a0a0084052827888cb122c3df84650f3a0c5424587b500c2017c03180650f82179419e8343068a120c3d844658f3a0c54245834d0f7e532423b431589160c543c187bc862b45cc030879d00be0754006848f06a212342aa85130a2e013c0df848b00a6007c028838507060a5c2428315270a02940ce8479146e11940ba87ea862b01843ce805f03aa0034247835100ca0c52247c06100be0754754848d80c2017c9d581d48917018402f819503aa013c02885ba890f017c0328444862b0084275831505ed1216030805f00a207540ca804f070a09fa0c6cf9f031a3baa241c7a52432))))) (q (q (q (ReplayFast.packedGroup 6 0x2cec46c800d17f62c5c5a484d50a890e5e289872511b22c5c006835116922ea41c5cb311ca62c8a1b7c00d11b101f6273807c8513222c7cd4281851239341408e5886d708fc019433b843a086417a42bb828e23fa081cebd02050ae6226910d0e1e17845bc81090d220b5423582b705764d0214ec45104a10a66935923484ef005444941fb84e211dc0fd4267801a230a111c23b04ce088c14e426584864eea12acfbb1f660b4c816422ba0ca08a677682cf2091080e0dc810b139106a625f8bfc82f70a645cc405180a23e320abc8790c8904660c28892813f09541104087a2b624a2022c501125202842aa80871186179c04f89310232429c3b887730e0e194448483e1086208a48cd91b70b22109c294808102ae01120a6c76f0e261dcc2fa84d5155e080a08cc17b11450286498850701420464490865d1219046628380a1013e250447781190fc224fa08cc1791125028604f850701420464adb88ad121e160411592a326e21da42da810482330284498811906760534490844f0bbe4a8c2fa84d50ee61fec15c8202829b05e4449822b06761604aaa88b10bbe4a8c219877126a6233a08cc0a11262228c2ef814d023222920a6c5df1d424e5208cc14d236e06a445840a1813e23c447183e31261027e13280878a0e24ea030c39d1f4616241ce921100c208d41998117010d01862c4921104e609dc0fa809f0142018408c4341828e23f207ac6f501e907fe7f69013050639ba0f3c1e703fd0ba62a58de485cf0b9c174412b832a04aa18bc61307f10c1ea398090837b0f949b24073837a0d02000c5d30001000e039800285e309c442942e9a83a135a16ac60d0a9908c60138230858f05743c242a7961e0ce44fd41ff9196237419d889c83cf079c19e89f883cf27c41a28b0c8363114426f83bf19e906461ce8cdd09be0ea4507418f81fe4f120b5c5c50c35059e19482c52451059618387d482b30e7430a81eb08f5032e065812b06d614c419e896c8267263c53395b08253051c0c8406b80d6252a092cf2d034a414204cc13b0282117407f8250806b00d4971803528c202641a7800c813300d404c8125025241d2092c1af024904a601a8099001a04a41648125035e3d1c1c1839e824b0034a3094910b120492094d46129221624a3281259a525074073c2a901ce0b5206cc1e7283903468b6941c81334b8c01a409782920362044c16b011101fe1478776807700a4681403582520df40c7803524d606c467b403582520df401d84f906ee00d4024c0191c1900ee0948377024a04a41be818f07aa0b1c1bd80d1166e059c07b80d32a0a27a462586870d0a0b2435d800d023600ec13e82a704864eec98583c48077009c901938e806b04a41bd812502520df40c783d5009254140a580f701a60b1c4f486850d02460403f81830cfe4cc47b98097078a00d41818b3701a2515c01d83f103d23e4a04bc0e305e2025c9dd80d10486511c04c8f9107e21102094c18f033e037c0998129001a043a094c2c902ca0e0c0cf4125824a0e0c0c78129024a04cc0ac82c902cb101c1cb838b0316312c827415986fa0496094818f033e07fc1749505024a0c04163412582ca07fc0c78129033e0bc41e282e92a0a0b8c62f82c9024a0f54a1e83b706de13e40ac83170d921b2c352869d19fe4b141bd8b370492104a1dbd3bd031d04960928019036d05960c78129033e0ba4a8282c924d6034c1ea83b707b904a60c793c307be067c0ff80d307aa012c07b8129028a0594a8280ed106a1a141bd93c301a600343d580d1225904a60c793c307be0f5407b81ff0096034c0cf800d02360fbc07180e11ee62cdc1bb9505029603b409487ab0cfe52621f7c027001a02fa1efc18f001a10321eec18f1bf6060c2068f8a83ff07fc7ad43c59ea6060c6e14397872e36921dbc0f718890e7e6259048872f062c7954089811227120c7c06906fa0e5c324818b1b25020e041818e871736946fd8c4b1bcd04461ef8110832f0d044e440d981ee01240cb80d919c90846a4894610b120ff4108941c87130b0417a436f896607f21b2c2490dd90b0e1f8843c857b066c4494135887a47042048134831349ac5dc85ba81eb272449882bd002a006407a926701d605bc5c08b09024e3c940c58189030a367c7438bb91ded0af64e48931057a0b0c1b2810b247a45240ae827f1c350d964e482bd12624b8c65682cba47a45240ae879124510b0e78592e31c350af69358a33021e037c78540f5849e39a407a8644849f24c430081bd139239a42289591057a06f44e4824f04fa0b0c06192ad00de0d92161c6010c8215ac0de89c92b22042c1be832b19450abe22884c7099a137c1e2424f849e06f44e48601126239a422882af24ee0af600a822119450abe0b88a8a849f1804288927727162a4a0dec9312aaa1f8454987e1001a1804321851724e62e64734800d186e184c30081fd05660fbc1ac8803114d06862ca842682f724f42ef893923de0ecc3818930828f0a2c49d81470cee24220a3c147127905563418490828f0fc421e8147051624240aa81bd116205ec49f859f0bfe160c498873907e22a2439c85170a22224c28685250a52133c0df81a082f705ec231890907ba16440aa857b049e2edc92287710e021c1c1fa8425076e1bcc1cf424f9212177c2cf84a5126506f60a3828b1212) (ReplayFast.packedGroup 6 0x2c2059c0810c890216040864506fa000c0068081010a028485580b1a70a223c44481310be6110c88f40858102000c006838306fa074409480a10109029609480a1862a0242042c2672b660c5408d850d0455020603d85172aaa02cc28b8081087a1804321938b0006099c006838306fa01ec0e8802b004e0abc08d850f0cb23c8a040c003001a5554458807b0102180474486430a2e4e2caaa807b070a074c0158029055e4e0428587ff1a7a2d7a040c5172aaa02ca001c38306fa01ec0e881d30006184c28b95552716180404082af005602ca040c39d041a0bdc2ec84cd1436131a001c36f0c8a0214734800317f610f428982c90706126c03d8195014210c48218f41010241ba050c5550cd608045b64003837e02142aa80031cd22fbc05093ad17fa04c40ba817716c90286444866b035243040d140038c8a15540428e690c220e741c1837d00f60e140e881d3037e0654301820d05e60bdc67385d900064bfc052805509d62f740fa80a1253e16340d780b10d323c3415387c481634eb45fe81751791029630183bf0a81000e301807b0b3a028423c83bf00061322050c1f509410216322837d0802024432280a106fa4e14308807b070a074c2c38bd301620294042828504e607d42d081b108f102c62c3837d070a48441aa839d070642e486e8271046a07d423c80b1022e122411983bd08c902c666e83a503f502860a5837d0c8a4e1422882c9070601ec1c281d3037e0654054813f01420bcc17b81910b9a51f42638133099e055c05881531e1a1abc21a82fc82a7054c4fd40b1816228d20abcd1b0672055c0498165086a37a20b2cd8f1bee378c6218da082af2d8c58a81538b1e4d62050c37d0c8a06fc9c2814b027e2ea40e980a901423cec0a9857b086a055c164838306fa126c03d81bf032a024c0b28339171e1bfc2ab41659bd636740408ddc814337a40df807b06fa0e0c322814b270a059409f82c9032a10d4228849b0a520284399847f212a131c2f8874082cb4e1409f8ba9031504fe289813f02ca062e4378b5d02ea2c520b2c165086a16e20b2c0b106fe4db437e8b6a827f144c3ec8153027e14a439c870117ce44840abca2f02ee282a0a9cacb16c5052e1be8645270a0e0c0e88ce7165e04a609482ba827f0dfc5cb4107857e07c2058c9f504022812050cf4720ea4124040c3030296054a03dc0a103560e1403d8081035a0df41c18281052e22c4006855501624e2cac8818a81630a0453188b1001a041c0588644820f0a04083835d02ee2a3a083c17714a902c623d8ba9287902860d5838500f60a5c04081ad03a20a04458800d06fa0e0c000407b86fa06b41c281d300f64bfc050938b247e085c6658a57047a099c9e1864304e202c2050c07b25fe02040d6838503a2074c0508217041e087409f833f001a0cec17985d30bb2041c000838926c60b94a228ae30fe20852083d2ff05e6276c08383ba827f0cacad9856b047e2b8c09f40a1a5fe295c11e82711a1901ee0d581ad03a2074c03d805510b20864050955502ae003417983850e160bc4083c1070c89055e1058938814306ac3859155010206b41c281d1277a04fc000802704ce52b405086430163058c39140a1801a0eec050407b83561c2c1c29155010206b40e8838300f6003413393c327761c8c18e88ec81433954456407b80f23b7400086450c221b449e3859d0162180c1df8223000601ec261408187060204006837d03a200040d5838501420a5c040800d0aaa06b40ab837502ca4e2c0ff818b94c605dc5464165801a15541ba829703fe298c0bb8a5504022a3a0abc1ad20ea0df4040800d0b9a0bdca1e84c10c0202842aa81ab035a0e140ab81652002062c6e94165852e4c740b291630b7d05960b282831aea062c72f41659fbe062c6e3415786fa020400685cd0c064d8c30085c704ba0df4040800d05ee02840d58385052e191408385a104b10286040800d06fa02840ab8d5d26c5055e0508081001a0df40d68157287a0bdc17985d90265055e050837d010200340d581ad08a204cc0b284b102ae50e41794157801a0de40ab8ccb0a7a4e2c2ad8a290c89055e93b870b02ae02da0b2c1ad206a1814839413384324bfc867847900064a92040c081070602861be81ad03a240d482880a104ce0006000832481430b2416793c31dbd02061c5838306fa06ac0d6838503a640d482880810e164bfc7e18271288a0b3452b8267042e4d8c302853d096241ca040c1d303a20e140d681ab06fa0e2c1cb8e6f010241441c190352026092c6fe80a902ca04cca1e8087014241d2099cce705ee0bcc2e685a925fe49dc099416584ce4f0c9dd816484974144125937d0f2a0ed413e8edf2716332c9e143978aaa42ec597872d12ba31aa1c5c1ab035a0e1414b81ff11610de66fd818b209d0dbe1b78b5507160dbc5aa8379164625ec3218b530bbe145428b8b4306e62cea1bcc36f16aa0de41c5d38b16a10de61b78b550c862d4c2ef8b49164646dc5a1851106f22cea1b7c39707162c2c1b7897b02de23621b7c36f072f23641cb897b02de1554585439787521da446c839f072e02445a1817716150ea684a94d116450e2e46c8b49155200344bd83a916a602441a5801509ee2ea41c58b16875307042bc83430ed610c4591439f96a61e2c9ae92bf161648642d84397872e)) (q (ReplayFast.packedGroup 6 0xdc0f34089806e0222152c037068101ae01b806a819700dc0654023806e008a150c037131d058e01b8162851700dc1934289806e0b42142c0370d3d0a0e01b88b2808300dc02041cb806e072a13dc0371e6909c601b8a5a824700dc0914259806e287a12ac03708e9092e01b8c3a848f00dc44b4245806e214200bc037002d08fe01b8b38847b00dca8d423b806e2d5a11bc037153508d601b8b6e846700dc4d3422b806e2e12111c0371259087e01b88dc842f00dc4924215806e23ba107c0371231083601b893e840300dc48641ff806e142a0fdc037171907d601b894083e300dc59341e5806e275a0e9c03706ad074601b850e836300dc56041af806e28420d6c037145906a601b8a26834700dc50441a1806e30aa0c8c03713a5062e01b8bea82f700dc60e4175806e24ea0b9c0371819059601b8bcc81eb05940858a33032a05cc07a839d01d60264300806f08e219020b9c10b032a4b8c0b4882d018505a601b915502c60aa41e8416582ca414207ac10b032a4b8c519926b04f205a407091611e36009c081813b21fa01dc07a93cd00a105a6085819525c628cc93582790e3a0e1c8f1802701fe02fc194882d01c6040c1ce80fd00a203d20b2c19b1f09055e01b850c82a7095465a414b82f625f209fd10f0ee21cc438385790862442c3af85b50fdd04f601b8e97173104ce0a388f282633bac0c38e0a825b43044b141298862109c212948b04f5046610f9302822f13d4225405f83b608ec11b805e822b0ccc909410d847a0dac89e40f78a2a02fa064c147175d031e016802700bd02de24c8a6281670c8c3628320815305e45fe40a7850207fa052c59f2231028601b8644812710247d0408181f20202048c39d07d102161448f9b20de02440498893030649ac7038f4125c639e41bd8377203e410c40890b10109024e1448f9b0232417a048c2891f363b9c0c08892810b03dc4f4408187324ef2029c0370a1a0114285404980a63db201bc0370092003404040498102024c0428091009218c40508b150382029494c877f0ca2029c8b48bae814f024c04880490c6202140508b15038200dc00a8049014a3e341be8ba902e22d72052c36906c62c0a050c037002a024c05093850a0e0df41b640a18142024c02480911032163c32982ef17f9024e0428091006e012409e89c9010200540408049091e178c2f9809312da0c4415a80a5025a043416a872f039e4e7c0b940a5a70a141c1bb90488127020402482010126472406440938102028424940858516024401b80490126029c10089c9014a005404289e71315029e04989c9051600dc00a8049014a02144f3897681270a2c0b7828b0122029c58480a5006e0054054833106a627c404981711f0e2c1c31688aa815301245d48085160d029e04880490c6203d402486370efe19444cc828a814b012404888190c6202940968e53018d029621a80490be61d043bf865122ee0a2a048c0490be6024404083f3014a10d4053917721521d02053c049012200dc040800d07e60d2c00a8ba9014a26c472989a2814b012401b8091010200341f9834b002a13dc5d4858f175e194c4cb40378aaa01240538036810b27bc9b64037806e02145c88048806f0d444b58036810b01241a88037270a0204042936d13de2d82042c75b009100de0248e69010217cc0428bfb006e2de405286e31d5d02960538048806f39a45d78435006e08049b685450efe13543288b2b22ee25cc1c78b32806f39a421a936d0a8a1dfc01b865122ee125c4c34085809239a41a88081014a2ff49b689ef0efa2ebc38388791fca05d421883e1034206fc17780ab010a50f40d940a5809239a41a88b79014a17842f982d5089a1a44159910d061e0bdc387952a814b127488b4081809202cc04088c306a22fec9c280910be602a2040c0b301020d2c8558090810302dc0598049010222c42f988ed07620cc49c280490be6029415c911e816f02cc04088b111da01242f983b1066242aa040c08101670a2c47c4081810208e4183408181020122054c131223e0ae447640a784020dba052c13100910206476820111b101263218049048a0292024c643186a02cc12180a507e2024c21a8049010210f47028fcb0152029c0388eba810302941f8843d0c86079405b862d014a10d405980930486190c1f881e50a0604546f783391739012605284350166024c12183f1022e0124040862d0a0604540948dd5070a17a2094c2c301490206040843d1c09020699d94ff2039012608b80a5086a02cc049824307e20a94123808102520124958933b054241ea024c0491be504a600a82430c5a140c7c38115a5624cec62981148103029405980930c860fc40f28351169a4e0c1758243010102ce2d880b3232a045e32181e5016f30b40bb8b9c8167190c05b40a58c862f0c05286b3016502de0528c0b02120dba059c5850166141c5148087002a00348e4816f138d02ce0f28889181602845a340a583ca2e72050cbfb002a3d62042c27908160452040c0b70b25000e1be81bf000600341338081010a144c05080a5016623fc47e88f311ea249c89b833702d242ec47040b3801a24c408b8941121e02cc69d92bb05d1045e4fb890d120a223c4678ec90b4d02ce55b89411a76243a052c00d014902c60a388f4814302142898081000600341be80b30142) (q (ReplayFast.packedGroup 6 0x9f40ca805700b20134003906b01e6060411482c90d720c6c51d824303a5001e025803b051e01ec05d8295032a015c01c91f7013e015400382c901e5001e02b8195000e0164006809b0392044434a84670cea40e43e88fc680ab025410e815f2a1a00bc08083cb0a76007c18c40398096025401d807b017202ec0ca800700ae016424d84b9026e1304062809f007221641e783bd003e0034088805d023d00e602b8195012a01ec02581ab007602e409b80c5013e133c0498295007201540a7409f813e353a0a7c28f070d00e601c904880ab025409b80c509360654003805700b2053c02a83cf077e433c0dd800d08520174657414f84fa01e4105821923520a4447586b9022210a42338ca104923f1a062d10104163782049c04b012a06ac01d828f00f602e41498195000e015c02c804d2032343c1d590230126031425c84c1070e053c76190c9013e118c8129017079a52820a7c091278503161d59023277a47dc7619017013f119c8644093a04608740af88591bc20f3c80b8049039a1a5434b86750e3e07bc24d93bd069a3b0c2338d7280f702540d5804d1f2a012c01d828f017201ec0af8859079e35fa03dc095035601ec03a804d1f2a012c03b820321b600ec1498cd507860e4c875815b051e0a5413e8d7f03d207842c490e9011901ee04a81ab009a3e54025803b051e335405c8295052635fc1e78055041652dc0ed809303d100eea0e80950356012c224803b001a23ac2aa93bd071e20740bb88608077507401d804b08924e2c97f819500ae01640e4869523021a4c3458007000a05f418d82171bfa3f0c0a786a9013d00ee025807b01c200ec060407b812a012c0d5804d1f2a3e34a0e8db91eda310497f938b1eaa085c12490bb0b61012e04a821500f6012c7ae8215012a060c0628bb10185060e0258215283a37340268ff100ae01640ca8fed030608cc0e4831b0d2a46043ac83f1042e4e2c0f491011fea1eec7f7405d80ae017210ac04b012a015c11d819503563d7412b8215059209a210ac04b04ae025411d8fed03563d740068215045109a607993bd1d65095e11d824daaaa028211dc0950596012c7ae8fed25c637340c182bc8467060c114c05700b2066c1f590f480f701ec06f9229004e02f2111c8930f460da43c442178fba085c3fc83611015085e3ee836706b22092046c05700b236e47b68f79011a3d5210ac31b0165080e09b81b683ef196478141e58aea1b0a0e7c0b50c82155400a41c7838e07044d241c7838e08cc8878769212a26a48a28970838f177c11941c58b3e003a0e0c59b001d00060ae800082b305643e181171179066600680b2830b44c43279189219902ce0598920829f0614126866080733e8418780d71dda053c01a8039009a012c8408ff9020a072486480f30d2a082423180e9059208a48c08fd3294241949dd83f104d252fc7064105833641d201ccfa11dda00e483a408b8052022c12b81f681ef1624908848b006502ce050836f0332224c07b8931024e23b41ad849b0022177c05984d5020a071c461904d069e16c207bc1991126049c476835b0936004449884d51e6241cc0a192af0282009c47b806f01ee08f20ccc90912724e2c28a89290cba24c20cbc053209d041608281c1032e04b44618803126204140cc81c11242151c48a41c1829604140434199829624148ad82dc820b04b446189310bbe443c3b4914b033215e4484914b219a16d418f8104833313b41ce85a911c60aec2468921053a23920cbd11f17f9052e0a388f8825b04b419b88ec825b083416481630542085409682231262052c3f0823d1125052e10b865d040104b6498859b2716184c2888515054a080410b801111262a142c484d511620c14ac5409fa0260dec828405b873a03f2007c893032e272404f8601271a190400a805b001e073c86082ec813f065c44989c9025a00543db863d0a36027c0e283c7051104b60cb8641271602d40a5405b846625c40e2899b133e003c02d812c832f27442ff938b032e27444e481910bbe443c3b98651033207048f783b30e0627020e0c985133e05dc449419993924e344d182ff1375065e146827682c30a2c5fe41518332066c0d38e34816b18040a881970c7a05841be80b482c3065451981510c0217342de9255062e02640a182cf00de009c94d80bd040505461748151056a16c40b082cd05d608ec05a8347038222dc0f2821e847705442ff88db05d2054415a85b102c217fc11d8347001a25f211dc5ff05ca0d1411d42eb82a217fc607897d02a20ba40b085ff016a236c0e0c1c100320df47cf42e989aa0b32172c63d20c50ad62e6928c83cb23540a690a682c3180400841518c7a05442e6928d03ca02d4198834706fa3a84310876f0e26173489e82cd0bfe058408584d5155e25a20a8c5cd0be217fc16681e5251a303c31e815100a641d415a91d5065a22c41898ff9082e0c0473b42d589c6121c82242b586620d1c46182b50bce187c5de892a83cb18f42ff820d02a20b342ff86010b7a079409381c1002213547a283171f3d0b460b0913c859f006449842cd8bfe180460d42c3858224da15dc44f219a1cac38c85528573107c44942b3802202820b0c239243501ae0b0806a821f224c08788c708f6048a157c30d0b4615c2153c1ff2736055a01bc0371101055601b815483cf) (ReplayFast.packedGroup 6 0x55a013c00f0372001caaa80170c264e2cac88e890ab615a4a0e860100560e740fe82df04f2291c0298e13004d00ae006882d03ba014c2228027883a012200bc00f036e50f400780071d1215a42ad81b92aaa507413c80170f420122003c00f0372007c0138007283a34f42e680dd036e4e2c0cc82f705f6057c1c08db52122034490940278dd6003a00fc0b52459003e07a8191001e167c013801f061e03d40e3938b032227243b787130bbe14e44de89592b2204fc4e1400f81ea003a013c0f5032215e44e48387054600960e3843b0e8e193c00fc5df221e0642009c3850142011c6079343090656cc0158039004a055c0ff805300c6117c22a83a7251a09d400f85c50b364d1c1e48013277a0a9a012c0472b66120c9a1803b00c600940779313003e17641ff4025808e4d0cad9803b00c6120c01580a1016a00fc1c883a7044200dc4618027004a0cb408c8032804f01bca288381004d00fe5f28dd08077011cad984830142303c0589155026610f432c8d5f20da0a942bc88b10b3200ec064803f050e444201dc8b120da00ac05a9343051a230c01d811b00de086c0608066807741747728f2305a64f4c7e54039808e56cc24193430142303c03983850a2e3a24410845b139a0e042b488c30236007c01c8981233a019427594a9007607da01cc15703fe014c01c8064809319648f94047814202cc3f08938808b0e144c084c301de436201dc02b277201141d38039279a108201cc451077a06f201bd5b32b6a0474a6e92191975009e01388c32372054a019c38102a500be09e8172804f0e041798389023a01dc17a85d326c60814a1e8555070a009c0cf860f12624f344ad4027870a034c01381b3112627249e683851302389c4ad806b0552032c31f800e804f174c01a82110c1e256c498401783fe00dc00b825f0165007e75893cc8017000c0594005a29248f41be800b02ba50f40ea827f01be001483a81211cfe069c449400b86fa452400280a108e63a0c75a938b0c02557a002c03703fe0eb405980170b8617442e581eb03a20f9c0638031070a0014072800b118e048c1c18158800b00dc0ff83ad0166005c2e185d10b9607ac13182b303a20f9c06380310bb245241c2920505ee0014991800b02c606d409287b680170ccc3114005802e17642e185d10b9607ac90282f7006e098c0ff81d107ce00141d682b3018e00c491e9149070a009c0058589003d009e0598415022a076c1e1802f02c6434c2be8026805f1c2c13992ff004e072c141828122c5009e16b812504da25d200fc3e7006245241d7841a801748141d6801e800b0eb42e885cb0b86098c1f385d9070a037c9718005240a002c17b8753003f058c00f4005875a174497180df22921e642e585c304c648f4902840d0bb216242078d8d000a02f401481f905f2058c0e9801f824a043a002c5d904fa0eb405980df03aa051491e8385240a1034a578029000a376c6d981f901b60be48ec81d30775002e2e8805f03bd002600b819503fe118401b81431465001e13c80b2800b012c0038c0500960a5413e8033000e01fc9718095000a0134935817f001241ac6a19035202637f476f84b90982064c00590511f8609bc04d4009800e0254935804b052a01fc9718009245204ec03a806f017e23ac023938b04450026003809524d6012c149827d00660024267807f25c60014017802d004e03fc08080bf295e44f403880e311d6084c042938b0c061bd402485231a2236e4046937d003e0992019c009099e012c003807f25c6025402c815f23c64e249358c05005a009c07f8293277e02fca57913d2716180c071908d010a00cc21786f48067350c8098dfd1f1a0144118836507ae3f0a005c05700b2092423740098012012c003807f25c60254002804d24d6301413e800b0756408c70580331fa20924098937c8067025402680050096001c971807f0012301413e800b075649ac77590231c16064c8318d6f052a08649dd808b048652bc0c6937c801749ac80c8ee11c02061c9be824304924eec7e440098096001c03f92e3012a01341ce926b180a09f40048d5901fa41fa004c39d0592025400280570756408c7758e0b0326418c019800b05820b8416d9229011a3f44124800880674abc7cf8f0f01e5002e2588d6f040d001e025809500ae01340ca81ab007601ec003800b05920e7401993bd00aa0eac25c84c11ade075c048803880ab00ec04a804d00ae065403d804b0356001c00582c900660e746ac907f01020b8c01cc2df029d00ce01983ab01e63b82019c0f31dd5002e00380930096025401d807b04fa065402b8059001a072435c82432776002c01983ab1fa23bac07982d30412418c1bb90468067015c026906b1dc23f24114820914760ddc81e400b801a001c025809500f6013407c800b1ab241ac83f8229294e07b418d818e80170254865846302b6012c01d827d032a016403d8093001a1ae412193bb00ae072434a86e7000e02e400583ab018a3f4483c824907360ee47054007812a00ec003824d2779001e0258095035600ec05d804d000e32747708039073a017486781d90a7607cc1e0803300aa0e54137814e80bb0b24049803b04fa015c02c8ead01aa090ca308eaa8073001c76f8093007601ec13e819500b2003435c822904860c6c18e81d31db1001e049803b00f6)))) (q (q (ReplayFast.packedGroup 6 0x19040504047816624c4005839d02ae07fc228849503fa101430780508077172c2e6800f00160e740028009005603d401d80b304a2040c01f805320e900ee002802b021600c6971801324d623aa016c00f00160e740098d1101f9003e002802b021600b4009800f0e2100b6016803108a20014009926b001200ac11c913d021601342e284b1092a453c1c68157081e1162016c02d007e0014009926b001200ac01d811300a500ee002802b06da006c44c907480630014004802b03fe04147d0402d80920016009804700263444002815d059648f48a4800b006209fc1c2926b0056050409d802d01fe4e741098297014e22c40958e1a80630e7404c4013809e004c1c2923d0062012c005803b001200ac1c187d301be103467782f705e6453c0b58157074e03dc4f5404b809600c401580130fa6037c2068cef019a0f4c964810c8097006c0279155005603d43e9804b2691013e1be801280630024015800503fe09aa004c031117a0014015800909f500c60188013009e00c4015817f0215013e1d6805d001500c602c804f07da00c430a802b247a0e140029149295e0eb43e1800b022e0974156805b0746200c9ce84c124d60154016821303ca04ac8b18dfd1dbe061c447405b87da52bc95787d3005501661f6805b00b200ac14f8793025d01662ba805900bb200c050405b8c2a0eb402d800a809f46ac0274055a4d615d40a1813b21fa08fc03b805500b3002c1b8819d217609ea02ac3e7073a4d9c0aa404f87ce207c01591bd0215013640d82d08097037c015806f028214843e9403f869e0d240054013946606dc015400b801600ac0258013009e00fa009c04b0026002c015804f009a23aa025c04f00960df4009800b0056414409281a72786399c97188c6809f0054009404b8096004c0e5800b0056091c009805500b2456c027857b0662266439c87010e0e42fc923808f02d20a0a02cc00b002600540024057a716092a02ac013001600ac0b7817101120d0c558404b80260054025404f96c20cf419a81b08097002c015803f001600ac025804da78628ca025c8eb0025012607a802a807f4b8c085403382de00aa013c25d21b9004e47688c3001600ac00981bf004e00cc498806d21a21dcc01f865114ee243a019c027016600cc02581f480674594152402791da002c015823d0026230c476800b00560cdc498914900da05e4497803317ba009c482805308624172009c0b30026230c476800b0056012402581f50a22180493b88b1025a0d7c3a486d5041a0c2410f404b801600ac4768931040210c415284850efe19448ad91bf041d0126009893111da230c005802b0bce0cdc036857924ba18643b8876f0ed21cc436090c505b200fc3d18147121e23fc218843b22b6246c8cd876b09b2070c8ec819b26dd00fe46188ed001600ac30c88b12ad202ca009c00b118600cc096893111da00ac009803f004e065c029819b1f0500fe476823d005500ce49888ed1186002c015833103a6004c11e8027828e184c92e86190ee222c438386630b3e05e4055890511ea16440f183db007d004e01594ed00da08f2005c00d0166002c13381d311da028419880330fc208b4ac8820d0af249741d08771119e4d4c46a400b804e003449880130015009e006826711da0cdc05980170541002e0248027001a002c0034027801a0a84013800d111e012c0058387001a009c024888f03ba4a9c44491c911fe10fc216905e8097099c2f3800d11da252403e800d01664e044664027801a23b401382668093003447682670166145c2898027804e243c0b68200804f002c47682b7032a01240fa8387061e03ec10f835d0bf6009c18594f71ef640040a486b8809324f468f894911a900de2bc843b0e8e193c0c2846917f900ae05081c1003607144be81910af2256415c8b98804b02dc531822f16c1007e050801b804a006c00f88b1039e166c549823714ea177c88787730ca210c48bb8958804b45548a89261002a006c449829b06fa0094ac8800f1cd6121c8ad843d0cb20982012d15124c200541a480532536171405a837b0b3e1ab49dd88c30036224c1bb829b06fa185c28d80250532034a012c241196e066c797401b816a185c60780250b3e4984aaa800d04ce004401580a50d5a02ec8aa90bb25360cc41bb80532776171412a801b1f46090424380cf05a900ae1bd83810055009600f855507b1006e0068e8901620a940998285028e006c5d9401f804a0dec1c0802b0aaa0e1413e90bb06520cac00f8cbb058a15ac00a813b1126185c19585bb0ac60892015c013001a00ac01b8806804b42ec78a8024808b06148a34025804a0114078819504fa0df42b880df269101160128195008e09f40228150808f0df40b3404585a2030c2e2806f013100960228047139215e401240478aaa01cc6078579001a099c9ab87710e6210ec482814d12061f844854045832215540068174807f10c4213402786ba009a01dc457058500e61a780e68067555400b834f07b100ae05a828c804f1b1436386d30ef6444c2a893a0802f000c28b8006801f26e494d4007a716003c0db81b9000e55547448601026e5644a0e855b002e1144013875300ca137c211807305ce055c0224027802e003c0038e890ab606e4aaa941d2b22009c1c380e100260ac454c844504f200340cf8107009e) (q (ReplayFast.packedGroup 5 0x6c044401580660026050801b005a145c28a802f08620024006833902ee06b2006c22b0e4e07ea004c0a1003600b42188007037e15e419e8345008a280a003c0a1001a00ac0038015073a00640048613003618fc31e801d04f24b8c05685bb04a60e1a00ec61300560e749358041003a16ec0eb92e3057e0b7c1978387027204d4681826101da00a40f3858902ad00360508007003e003428b851500422db40bb8bda804300840d084310e4e05ea010c5df233613545c181771821001e00f8009001600b400280a1036e00849c58431000e06e41bb80310046212c4438cad262606ec01e830116a1008e9de82e3004500d6309859f03c500c630994612922034420180d8801b007c0164009801200ac0028019033e34a49718188801300240cf8019006a06e2004c037001a00c405080070012145c9de81b328c252442c48038806f34a40348031803206e401f9460805b028403980050032093c1a68073006239a4005851b01d610f41fd8453005a184c1ce863d061a09840eb80df017e4524206825b02d500c6734915b014201cc4df402f801e09141a28339046900a60169165006200a42298e68805300bc0148019001d00a6218803108c2114c01784f10a2a10ac01683e70056004404e80291cd6003c9358d28805300ac16383851c5e52bc95692e30f4200a40418d81083201e402140318036002c007802f0a2a00ac008802d003203ac8ad8e6908620274735923d22b6006c005839d0a2a00ac30a863d0706075c0f58e2f057e0bcc956822f03f100be01691c91cd210c4010402d805a10c400d86e3001e05bc0158515004100b600d86e300e600ac0b7800f8142006c05988ed005a1444007814b0a2e00ac0bc8086805b2d2c05040139e3a0694813400f801e00b47348013003609c432e8165021207c2007c02d001e00bc5fe8a7d0a8e39a2017c00f15d62ff2007c02d001e39a404e802f02122c74236874d0ee619443b787190bea44ec8b380970a4900be3a687730ca21dbc38987190bbe20bc5e28bcb0bea113c5de84a30a4a149c0518096801f177c2bc802d07c21644017827d1cd20dcc0bc800f086200dc8608185107a011426d870501ae04a2017ce690bbe0dcc09f90c114f500b60168179002500b6009802b0fc25554734802d005e177c860813f150500be5e58109164900b63f0801b005d004e00d816117fa042458f8bfd0bc22de48cd8e68801f15e40c284310e11002628b941d086d0016002802b0216002400280308013003c005839d1a22004c01d802d000a49ac004802b126223b40598047246a26043b1804903d2130c78880e901510126971879f044e) (ReplayFast.packedGroup 3 0xac01684310a2205bc012822b04fa02bc09392ad1c59002600280a10036001c19e8009070a2234050801b005a1d343b9865100160e7400381bf0a5245a4293842b0dc62d9426784d500c22d9c0138517006a00ac18b92ad055d0026050801b005a1d343b98651000e06fc53b40058142006c0f3802d000e0024002938b000600bc00880151732042419c817704b206a40d6915b09aa20cc0d740158142006c19e8b988013028400d802d001200ac00a833d068a1d343b98651159a45da00ac0a10036001c005839d00120c5c1c1914900560e140f3801503460064ac8802904562f741868e2b024e4b8c6de40198142))) (q (ReplayFast.packedGroup 2 0x2426a902b1e52312c8264009800e028400283830036002c00082c9005a0024006843100521ca45b3400d8556412a004c00117ba0f3c98991ef167a1b4413640058142002402b836f0142006c01680050012062c21880150a2a005c006817703410056050801b0112001c8a48bdd0142006c005839d062e) (q (ReplayFast.packedGroup 1 0xe740168007037e00141c18001000600ac8a4831717ba004c73d843103164a8c3b986510c0a149a000c007000a0e0c050801b00160b2401680110002) (ReplayFast.packedGroup 0 0xf000e0df4050801b0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34918 : (runProg 6 (evenMask 217) (s34918,get4 s34918 0) p34918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h13 h46 h47 h52 h56 h60 h64 h77 h78 h91 h95 h96 h103 h112 h114 h124 h128
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u60 (R u56 (R u52 Z2671 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2677 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2683 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2684 52) 56) 60)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34918 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4337 u91 91),(R Z7643 u95 95),(R u1 Z6 1)⟩,⟨Z917,Z5105,Z917,Z917⟩,⟨Z1957,(R (R (R Z5768 u50 50) u112 112) u114 114),Z1957,Z1957⟩,⟨(R u121 Z3037 121),(R Z6866 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u13 (R u1 Z186 1) 13),(R Z4735 u78 78),(R (R Z7827 u46 46) u47 47),(R u13 (R u1 Z186 1) 13)⟩,⟨Z1134,(R (R Z5271 u50 50) u114 114),Z1134,Z1134⟩,⟨Z2176,Z6110,Z2176,Z2176⟩,⟨Z3424,Z7038,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4849 u78 78) u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1346,Z5417,Z1346,Z1346⟩,⟨Z2379,(R Z6458 u95 95),Z2379,Z2379⟩,⟨Z3675,Z7204,Z3675,Z3675⟩⟩,⟨⟨(R u13 Z653 13),(R Z4965 u91 91),(R u13 Z653 13),(R u13 Z653 13)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5552 u112 112),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u53 Z2762 53),Z6734,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3886,Z7448,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4414,(R Z7678 u46 46),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),Z5156,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1976,(R (R (R Z5817 u50 50) u112 112) u114 114),Z1976,Z1976⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6898 u47 47),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z270,(R Z4756 u78 78),Z270,Z270⟩,⟨(R Z1181 u95 95),(R (R Z5316 u91 91) u103 103),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2210 u47 47),Z6178,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3493,Z7083,Z3493,Z3493⟩⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4870 u50 50) u78 78) u114 114),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u13 Z1461 13),(R (R (R Z5457 u91 91) u103 103) u112 112),(R u13 Z1461 13),(R u13 Z1461 13)⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z6518 u46 46),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3729,(R Z7244 u46 46),Z3729,Z3729⟩⟩,⟨⟨Z713,(R (R Z5005 u103 103) u112 112),Z713,Z713⟩,⟨(R (R Z1738 u36 36) u50 50),(R Z5653 u103 103),(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,⟨(R (R Z2857 u103 103) u120 120),Z6758,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,⟨(R Z4046 u78 78),(R (R Z7483 u46 46) u47 47),(R Z4046 u78 78),(R Z4046 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4561 u112 112),(R Z7719 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1070,Z5194,Z1070,Z1070⟩,⟨(R (R Z2079 u103 103) u120 120),Z5954,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R Z3263 u95 95),(R Z6942 u46 46),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4792 u78 78) u112 112),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u121 Z1271 121),Z5361,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,Z6310,Z2235,Z2235⟩,⟨Z3566,(R Z7114 u46 46),Z3566,Z3566⟩⟩,⟨⟨(R Z544 u91 91),(R Z4903 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1518,(R (R Z5481 u91 91) u112 112),Z1518,Z1518⟩,⟨(R Z2663 u116 116),(R (R Z6586 u46 46) u95 95),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3806,(R Z7280 u47 47),Z3806,Z3806⟩⟩,⟨⟨Z762,(R (R Z5030 u50 50) u114 114),Z762,Z762⟩,⟨Z1805,(R (R (R Z5693 u50 50) u51 51) u114 114),Z1805,Z1805⟩,⟨(R u121 Z2932 121),Z6801,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z4118,(R (R Z7535 u46 46) u95 95),Z4118,Z4118⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4627 u50 50) u114 114),(R Z7759 u46 46),(R u68 Z161 68)⟩,⟨Z1115,(R Z5228 u112 112),Z1115,Z1115⟩,⟨(R u121 Z2128 121),(R Z6018 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,Z6995,Z3373,Z3373⟩⟩,⟨⟨(R u68 Z366 68),(R Z4814 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1319,(R Z5383 u112 112),Z1319,Z1319⟩,⟨Z2272,Z6374,Z2272,Z2272⟩,⟨Z3613,(R Z7155 u47 47),Z3613,Z3613⟩⟩,⟨⟨(R u68 Z581 68),Z4938,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1568,(R (R Z5526 u50 50) u114 114),Z1568,Z1568⟩,⟨(R u117 Z2740 117),(R Z6658 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3861,Z7424,Z3861,Z3861⟩⟩,⟨⟨(R u65 Z851 65),Z5074,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1885 53),(R (R (R (R Z5732 u50 50) u103 103) u112 112) u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u60 (R u57 Z2949 57) 60),Z6831,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩,⟨Z4199,Z7591,Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4366 u91 91),Z7647,(R u1 Z10 1)⟩,⟨(R (R Z942 u20 20) u51 51),Z5113,(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨Z1964,(R (R Z5777 u50 50) u114 114),Z1964,Z1964⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6874 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4740 u78 78) u103 103),(R (R Z7843 u46 46) u47 47),(R u65 Z213 65)⟩,⟨Z1146,(R Z5278 u112 112),Z1146,Z1146⟩,⟨Z2180,Z6129,Z2180,Z2180⟩,⟨Z3430,Z7047,Z3430,Z3430⟩⟩,⟨⟨Z447,(R (R (R (R Z4853 u50 50) u78 78) u103 103) u114 114),Z447,Z447⟩,⟨Z1363,(R (R Z5424 u91 91) u112 112),Z1363,Z1363⟩,⟨(R (R Z2396 u78 78) u112 112),Z6474,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,⟨Z3686,Z7217,Z3686,Z3686⟩⟩,⟨⟨(R u13 Z658 13),Z4970,(R u13 Z658 13),(R u13 Z658 13)⟩,⟨Z1659,(R Z5559 u112 112),Z1659,Z1659⟩,⟨(R u117 Z2789 117),Z6738,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨(R (R Z3991 u78 78) u91 91),(R Z7456 u95 95),(R (R Z3991 u78 78) u91 91),(R (R Z3991 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4472 u103 103),Z7691,(R u65 Z29 65)⟩,⟨(R u53 Z1027 53),(R Z5165 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2002 u47 47),(R (R (R Z5823 u50 50) u51 51) u114 114),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u128 Z3198 128),(R Z6908 u95 95),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4762 u50 50) u78 78) u114 114),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1210 96),(R (R (R Z5321 u50 50) u91 91) u114 114),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2219,Z6194,Z2219,Z2219⟩,⟨Z3501,Z7089,Z3501,Z3501⟩⟩,⟨⟨Z514,(R (R (R Z4877 u50 50) u78 78) u114 114),Z514,Z514⟩,⟨(R (R Z1496 u77 77) u95 95),(R (R Z5463 u91 91) u103 103),(R (R Z1496 u77 77) u95 95),(R (R Z1496 u77 77) u95 95)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6538,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3735,Z7252,Z3735,Z3735⟩⟩,⟨⟨Z722,(R Z5011 u103 103),Z722,Z722⟩,⟨Z1749,(R (R (R Z5657 u50 50) u103 103) u114 114),Z1749,Z1749⟩,⟨(R u57 Z2916 57),Z6780,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z4060,Z7507,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4582,(R (R Z7727 u46 46) u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,Z5206,Z1088,Z1088⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨Z3319,Z6964,Z3319,Z3319⟩⟩,⟨⟨(R u4 Z335 4),(R Z4798 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,(R Z5365 u103 103),Z1288,Z1288⟩,⟨Z2239,Z6326,Z2239,Z2239⟩,⟨Z3581,Z7122,Z3581,Z3581⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4915 u50 50) u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1528 96),(R (R (R (R Z5488 u50 50) u91 91) u112 112) u114 114),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u53 Z2724 53),Z6610,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3829,Z7399,Z3829,Z3829⟩⟩,⟨⟨(R Z779 u32 32),(R (R (R Z5036 u50 50) u112 112) u114 114),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1816 u103 103),(R (R (R Z5711 u50 50) u103 103) u114 114),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u121 Z2936 121),Z6813,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z4130 u91 91),(R Z7549 u47 47),(R Z4130 u91 91),(R Z4130 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4650 u50 50) u112 112) u114 114),(R (R Z7778 u46 46) u95 95),(R u68 Z165 68)⟩,⟨Z1119,Z5234,Z1119,Z1119⟩,⟨(R Z2157 u46 46),Z6046,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3382,(R Z7003 u95 95),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z373 68),(R Z4818 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1326,Z5389,Z1326,Z1326⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6390 u47 47),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3635,(R Z7163 u46 46),Z3635,Z3635⟩⟩,⟨⟨(R u68 Z589 68),(R Z4947 u51 51),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1572,(R Z5534 u103 103),Z1572,Z1572⟩,⟨(R u117 Z2744 117),(R Z6677 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3873,Z7429,Z3873,Z3873⟩⟩,⟨⟨(R Z885 u20 20),(R Z5081 u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u117 Z1907 117),(R (R (R (R Z5738 u50 50) u51 51) u103 103) u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2956 57),(R Z6836 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩,⟨Z4251,(R Z7599 u95 95),Z4251,Z4251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4382,(R (R Z7656 u46 46) u95 95),(R u1 Z14 1)⟩,⟨Z966,Z5136,Z966,Z966⟩,⟨Z1968,(R (R Z5790 u50 50) u114 114),Z1968,Z1968⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6887,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z243,(R (R Z4744 u78 78) u112 112),Z243,Z243⟩,⟨Z1165,(R (R (R Z5292 u50 50) u112 112) u114 114),Z1165,Z1165⟩,⟨Z2184,Z6142,Z2184,Z2184⟩,⟨Z3446,Z7071,Z3446,Z3446⟩⟩,⟨⟨Z462,(R Z4859 u78 78),Z462,Z462⟩,⟨(R u60 Z1398 60),(R (R Z5443 u91 91) u103 103),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2439,Z6493,Z2439,Z2439⟩,⟨Z3708,Z7227,Z3708,Z3708⟩⟩,⟨⟨Z666,Z4977,Z666,Z666⟩,⟨(R u65 Z1694 65),(R (R (R Z5566 u50 50) u112 112) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6743,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,⟨(R Z4011 u78 78),(R Z7464 u46 46),(R Z4011 u78 78),(R Z4011 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4520 u103 103),(R Z7699 u95 95),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5172 u50 50) u112 112) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u56 Z2038 56),(R (R (R (R Z5838 u50 50) u51 51) u112 112) u114 114),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3211,(R Z6913 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z302,(R (R (R Z4778 u50 50) u78 78) u114 114),Z302,Z302⟩,⟨(R Z1231 u120 120),Z5332,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2224,Z6214,Z2224,Z2224⟩,⟨Z3540,(R Z7098 u95 95),Z3540,Z3540⟩⟩,⟨⟨Z519,(R (R (R (R Z4883 u50 50) u78 78) u112 112) u114 114),Z519,Z519⟩,⟨Z1500,(R (R (R Z5467 u50 50) u91 91) u114 114),Z1500,Z1500⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6550,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3756,(R Z7260 u95 95),Z3756,Z3756⟩⟩,⟨⟨Z749,(R (R Z5015 u50 50) u114 114),Z749,Z749⟩,⟨(R Z1763 u114 114),Z5671,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u57 Z2921 57),(R Z6784 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z4068,Z7516,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4598 u50 50) u114 114),(R (R Z7738 u47 47) u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,(R (R Z5211 u91 91) u103 103),Z1100,Z1100⟩,⟨(R u121 Z2112 121),Z5990,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3337,(R Z6973 u95 95),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4803 u78 78) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1302,(R Z5371 u103 103),Z1302,Z1302⟩,⟨Z2243,(R Z6336 u46 46),Z2243,Z2243⟩,⟨Z3589,Z7130,Z3589,Z3589⟩⟩,⟨⟨(R u4 Z560 4),(R Z4922 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1539 96),(R (R (R (R Z5494 u50 50) u51 51) u91 91) u114 114),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u53 Z2729 53),Z6630,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3835,Z7405,Z3835,Z3835⟩⟩,⟨⟨(R u96 Z790 96),(R (R (R Z5042 u50 50) u51 51) u114 114),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u68 Z1853 68),(R Z5717 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2940 121),Z6819,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R (R Z4166 u50 50) u114 114),(R Z7558 u47 47),(R (R Z4166 u50 50) u114 114),(R (R Z4166 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4674 u50 50) u51 51) u114 114),(R (R Z7787 u46 46) u95 95),(R u68 Z169 68)⟩,⟨Z1123,Z5257,Z1123,Z1123⟩,⟨Z2164,Z6062,Z2164,Z2164⟩,⟨Z3390,(R Z7012 u46 46),Z3390,Z3390⟩⟩,⟨⟨Z387,(R Z4825 u78 78),Z387,Z387⟩,⟨Z1331,Z5396,Z1331,Z1331⟩,⟨Z2322,Z6422,Z2322,Z2322⟩,⟨Z3642,Z7190,Z3642,Z3642⟩⟩,⟨⟨(R u13 Z603 13),(R (R Z4955 u91 91) u103 103),(R u13 Z603 13),(R u13 Z603 13)⟩,⟨(R Z1578 u32 32),(R Z5541 u103 103),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u117 Z2749 117),(R (R Z6690 u46 46) u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3877,(R Z7435 u95 95),Z3877,Z3877⟩⟩,⟨⟨Z892,(R Z5088 u91 91),Z892,Z892⟩,⟨Z1924,Z5753,Z1924,Z1924⟩,⟨Z2999,Z6843,Z2999,Z2999⟩,⟨(R (R Z4290 u50 50) u114 114),(R Z7615 u47 47),(R (R Z4290 u50 50) u114 114),(R (R Z4290 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4394 u112 112),(R Z7670 u47 47),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R Z5146 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1972,(R Z5801 u112 112),Z1972,Z1972⟩,⟨Z3158,Z6891,Z3158,Z3158⟩⟩,⟨⟨Z251,(R Z4750 u78 78),Z251,Z251⟩,⟨(R Z1177 u95 95),(R (R Z5302 u50 50) u114 114),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2188,(R Z6154 u46 46),Z2188,Z2188⟩,⟨Z3472,Z7076,Z3472,Z3472⟩⟩,⟨⟨Z482,(R Z4866 u78 78),Z482,Z482⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5453 u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6506,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3719,Z7232,Z3719,Z3719⟩⟩,⟨⟨(R u13 Z707 13),Z5000,(R u13 Z707 13),(R u13 Z707 13)⟩,⟨Z1712,(R (R (R Z5572 u50 50) u51 51) u114 114),Z1712,Z1712⟩,⟨(R u53 Z2822 53),Z6751,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨(R (R (R Z4026 u50 50) u78 78) u114 114),(R Z7475 u46 46),(R (R (R Z4026 u50 50) u78 78) u114 114),(R (R (R Z4026 u50 50) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4536 u51 51) u103 103),(R Z7709 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5181 u50 50) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u56 Z2050 56),(R Z5852 u112 112),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R Z3235 u47 47) u64 64),Z6936,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z315,(R Z4785 u78 78),Z315,Z315⟩,⟨(R u57 Z1248 57),(R Z5352 u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,Z6294,Z2230,Z2230⟩,⟨Z3548,(R Z7109 u95 95),Z3548,Z3548⟩⟩,⟨⟨Z532,(R (R (R (R Z4889 u50 50) u51 51) u78 78) u114 114),Z532,Z532⟩,⟨Z1508,(R (R Z5474 u91 91) u112 112),Z1508,Z1508⟩,⟨Z2658,(R Z6578 u95 95),Z2658,Z2658⟩,⟨Z3761,Z7272,Z3761,Z3761⟩⟩,⟨⟨(R (R Z755 u77 77) u95 95),(R Z5022 u112 112),(R (R Z755 u77 77) u95 95),(R (R Z755 u77 77) u95 95)⟩,⟨(R (R Z1790 u36 36) u51 51),(R (R Z5681 u50 50) u114 114),(R (R Z1790 u36 36) u51 51),(R (R Z1790 u36 36) u51 51)⟩,⟨(R u57 Z2928 57),(R Z6790 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R (R Z4099 u50 50) u114 114),Z7526,(R (R Z4099 u50 50) u114 114),(R (R Z4099 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4614,(R Z7751 u47 47),(R u4 Z145 4)⟩,⟨Z1108,(R (R (R Z5216 u50 50) u91 91) u114 114),Z1108,Z1108⟩,⟨(R u121 Z2121 121),Z6006,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3353,(R Z6979 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R (R Z4807 u50 50) u78 78) u91 91) u114 114),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1313,(R (R Z5376 u50 50) u114 114),Z1313,Z1313⟩,⟨Z2255,Z6358,Z2255,Z2255⟩,⟨Z3606,(R Z7134 u47 47),Z3606,Z3606⟩⟩,⟨⟨(R u4 Z566 4),(R Z4932 u51 51),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1564,(R Z5521 u103 103),Z1564,Z1564⟩,⟨(R u53 Z2736 53),(R Z6644 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3854,Z7418,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z840 65),(R Z5058 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1865 u116 116),(R Z5724 u103 103),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2944 121),(R Z6825 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z4186,(R Z7575 u47 47),Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4692 u50 50) u114 114),(R Z7809 u47 47),(R u68 Z173 68)⟩,⟨Z1127,(R Z5267 u103 103),Z1127,Z1127⟩,⟨Z2171,Z6082,Z2171,Z2171⟩,⟨Z3417,(R Z7024 u47 47),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4843 u50 50) u78 78) u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,(R Z5402 u112 112),Z1338,Z1338⟩,⟨(R Z2344 u77 77),(R Z6438 u47 47),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3649,Z7196,Z3649,Z3649⟩⟩,⟨⟨(R u13 Z615 13),(R (R Z4959 u91 91) u112 112),(R u13 Z615 13),(R u13 Z615 13)⟩,⟨(R u96 Z1646 96),(R (R Z5545 u50 50) u114 114),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6721,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,⟨Z3882,(R Z7441 u47 47),Z3882,Z3882⟩⟩,⟨⟨(R Z913 u114 114),(R Z5100 u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1949 u46 46),Z5760,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3011 57),(R Z6851 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩,⟨(R Z4315 u91 91),(R (R Z7627 u46 46) u47 47),(R Z4315 u91 91),(R Z4315 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4338 u91 91),Z7644,(R u1 Z7 1)⟩,⟨(R Z938 u20 20),Z5107,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1959,(R (R Z5769 u51 51) u112 112),Z1959,Z1959⟩,⟨(R u121 Z3039 121),Z6869,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4736 u78 78) u91 91),(R Z7833 u46 46),(R u65 Z202 65)⟩,⟨Z1135,(R Z5272 u51 51),Z1135,Z1135⟩,⟨Z2177,Z6114,Z2177,Z2177⟩,⟨Z3425,Z7042,Z3425,Z3425⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4850 u78 78) u103 103),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1347,(R Z5419 u91 91),Z1347,Z1347⟩,⟨Z2380,Z6462,Z2380,Z2380⟩,⟨Z3680,Z7205,Z3680,Z3680⟩⟩,⟨⟨(R u13 Z654 13),Z4967,(R u13 Z654 13),(R u13 Z654 13)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5553 u50 50) u114 114),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u53 Z2763 53),Z6735,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R Z3978 u78 78),(R Z7449 u46 46),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4416,(R Z7679 u47 47),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R Z5158 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1984,(R (R Z5818 u51 51) u112 112),Z1984,Z1984⟩,⟨(R Z3183 u46 46),Z6902,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4757 u78 78) u103 103),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1182,(R Z5317 u91 91),Z1182,Z1182⟩,⟨(R Z2212 u47 47),Z6182,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3495,Z7085,Z3495,Z3495⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4871 u51 51) u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1469,(R (R (R (R Z5458 u50 50) u91 91) u103 103) u114 114),Z1469,Z1469⟩,⟨Z2472,(R Z6519 u46 46),Z2472,Z2472⟩,⟨Z3730,(R Z7245 u47 47),Z3730,Z3730⟩⟩,⟨⟨(R u13 Z716 13),(R (R (R Z5006 u50 50) u103 103) u114 114),(R u13 Z716 13),(R u13 Z716 13)⟩,⟨Z1739,(R Z5654 u103 103),Z1739,Z1739⟩,⟨(R u56 (R u52 Z2878 52) 56),Z6759,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩,⟨(R Z4047 u78 78),Z7501,(R Z4047 u78 78),(R Z4047 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4563 u112 112),(R Z7720 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,Z5198,Z1076,Z1076⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z5958,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z6943 u47 47),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R Z332 u103 103),(R (R (R Z4793 u50 50) u78 78) u114 114),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u121 Z1279 121),Z5362,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2236,(R Z6314 u95 95),Z2236,Z2236⟩,⟨Z3570,(R Z7115 u47 47),Z3570,Z3570⟩⟩,⟨⟨(R Z545 u91 91),Z4905,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1519,(R (R (R Z5482 u50 50) u91 91) u114 114),Z1519,Z1519⟩,⟨Z2665,(R (R Z6592 u47 47) u95 95),Z2665,Z2665⟩,⟨Z3823,(R Z7283 u46 46),Z3823,Z3823⟩⟩,⟨⟨Z767,(R Z5031 u51 51),Z767,Z767⟩,⟨(R Z1813 u103 103),(R (R Z5697 u50 50) u114 114),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 Z2933 121),(R Z6802 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z4120,(R (R Z7536 u47 47) u95 95),Z4120,Z4120⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4628 u50 50) u114 114),(R Z7760 u47 47),(R u68 Z162 68)⟩,⟨Z1116,(R (R Z5229 u50 50) u114 114),Z1116,Z1116⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨Z3375,Z6996,Z3375,Z3375⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4815 u78 78) u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1320,(R (R Z5384 u50 50) u114 114),Z1320,Z1320⟩,⟨(R (R Z2289 u112 112) u124 124),Z6378,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3620,Z7158,Z3620,Z3620⟩⟩,⟨⟨(R u68 Z583 68),(R Z4941 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1569,Z5531,Z1569,Z1569⟩,⟨(R u117 Z2741 117),(R Z6662 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3864,(R Z7425 u95 95),Z3864,Z3864⟩⟩,⟨⟨(R u65 Z854 65),(R Z5077 u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1888 53),(R (R (R Z5733 u51 51) u103 103) u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u60 (R u57 Z2950 57) 60),Z6833,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R Z4212 u103 103),Z7592,(R Z4212 u103 103),(R Z4212 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4367 u91 91),(R Z7648 u46 46),(R u1 Z11 1)⟩,⟨Z950,Z5114,Z950,Z950⟩,⟨Z1965,(R (R Z5778 u50 50) u114 114),Z1965,Z1965⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6875 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4741 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1153,(R Z5285 u112 112),Z1153,Z1153⟩,⟨Z2181,Z6130,Z2181,Z2181⟩,⟨Z3441,Z7068,Z3441,Z3441⟩⟩,⟨⟨Z452,(R (R (R Z4854 u51 51) u78 78) u103 103),Z452,Z452⟩,⟨Z1364,(R (R (R Z5425 u50 50) u91 91) u114 114),Z1364,Z1364⟩,⟨(R (R Z2397 u78 78) u112 112),(R Z6478 u46 46),(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,⟨Z3691,Z7220,Z3691,Z3691⟩⟩,⟨⟨(R u13 Z660 13),Z4971,(R u13 Z660 13),(R u13 Z660 13)⟩,⟨(R u1 Z1663 1),(R (R Z5560 u50 50) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z6739 u95 95),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩,⟨(R (R Z4006 u78 78) u103 103),(R (R Z7457 u46 46) u95 95),(R (R Z4006 u78 78) u103 103),(R (R Z4006 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4480,Z7692,(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R (R Z5166 u50 50) u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2030,(R (R Z5826 u50 50) u114 114),Z2030,Z2030⟩,⟨(R u128 Z3199 128),Z6910,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z281,(R Z4766 u78 78),Z281,Z281⟩,⟨(R u96 Z1213 96),(R Z5326 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2220,Z6202,Z2220,Z2220⟩,⟨Z3503,(R Z7091 u46 46),Z3503,Z3503⟩⟩,⟨⟨Z515,(R (R Z4878 u51 51) u78 78),Z515,Z515⟩,⟨(R (R Z1497 u77 77) u95 95),(R Z5464 u91 91),(R (R Z1497 u77 77) u95 95),(R (R Z1497 u77 77) u95 95)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6542,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3737,(R Z7253 u46 46),Z3737,Z3737⟩⟩,⟨⟨Z736,Z5012,Z736,Z736⟩,⟨Z1760,(R (R Z5658 u51 51) u103 103),Z1760,Z1760⟩,⟨(R u57 Z2917 57),Z6781,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R Z4061 u91 91),(R Z7508 u46 46),(R Z4061 u91 91),(R Z4061 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4586,(R Z7735 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,Z5207,Z1090,Z1090⟩,⟨(R u57 Z2086 57),Z5978,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,(R Z6967 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4799 u78 78) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1291,(R (R Z5366 u103 103) u112 112),Z1291,Z1291⟩,⟨Z2240,Z6329,Z2240,Z2240⟩,⟨Z3582,Z7123,Z3582,Z3582⟩⟩,⟨⟨(R u4 Z554 4),Z4919,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1530 96),(R (R (R Z5489 u51 51) u91 91) u112 112),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u53 Z2725 53),(R Z6614 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3830,Z7400,Z3830,Z3830⟩⟩,⟨⟨Z780,(R (R Z5037 u51 51) u112 112),Z780,Z780⟩,⟨(R Z1817 u103 103),(R (R Z5712 u51 51) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2937 121),(R Z6814 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z4132 u91 91),(R Z7553 u46 46),(R Z4132 u91 91),(R Z4132 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4652 u50 50) u112 112) u114 114),(R (R Z7779 u47 47) u95 95),(R u68 Z166 68)⟩,⟨Z1120,(R Z5247 u103 103),Z1120,Z1120⟩,⟨(R Z2159 u46 46),Z6050,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3384,(R Z7004 u95 95),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4819 u78 78) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1328,(R Z5390 u112 112),Z1328,Z1328⟩,⟨(R (R Z2294 u112 112) u124 124),Z6402,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3637,(R Z7164 u47 47),Z3637,Z3637⟩⟩,⟨⟨(R u68 Z590 68),Z4950,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1573,(R (R Z5535 u103 103) u112 112),Z1573,Z1573⟩,⟨(R u117 Z2745 117),(R Z6678 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3874,(R Z7430 u46 46),Z3874,Z3874⟩⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R (R Z5082 u50 50) u114 114),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u117 Z1914 117),(R (R (R Z5741 u50 50) u103 103) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2978 121),(R Z6839 u95 95),(R u121 Z2978 121),(R u121 Z2978 121)⟩,⟨Z4252,(R (R Z7601 u46 46) u95 95),Z4252,Z4252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4388,(R (R Z7657 u47 47) u95 95),(R u1 Z15 1)⟩,⟨(R Z967 u91 91),Z5137,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1969,(R (R (R Z5796 u50 50) u112 112) u114 114),Z1969,Z1969⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6888,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z248,(R (R (R Z4745 u50 50) u78 78) u114 114),Z248,Z248⟩,⟨Z1167,(R (R Z5293 u51 51) u112 112),Z1167,Z1167⟩,⟨Z2185,Z6146,Z2185,Z2185⟩,⟨Z3469,Z7072,Z3469,Z3469⟩⟩,⟨⟨Z464,(R (R Z4861 u78 78) u112 112),Z464,Z464⟩,⟨(R u60 Z1404 60),(R Z5446 u91 91),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2440,Z6494,Z2440,Z2440⟩,⟨Z3710,Z7228,Z3710,Z3710⟩⟩,⟨⟨Z669,Z4978,Z669,Z669⟩,⟨(R u65 Z1698 65),(R (R Z5567 u51 51) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z6744 u46 46),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,⟨(R Z4018 u78 78),(R Z7470 u46 46),(R Z4018 u78 78),(R Z4018 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4529 u50 50) u103 103) u114 114),(R (R Z7701 u46 46) u95 95),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R Z5176 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u56 Z2040 56),(R (R (R Z5841 u50 50) u112 112) u114 114),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6914 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z303,(R Z4782 u78 78),Z303,Z303⟩,⟨Z1235,(R Z5333 u112 112),Z1235,Z1235⟩,⟨Z2225,(R Z6218 u46 46),Z2225,Z2225⟩,⟨Z3542,(R Z7104 u47 47),Z3542,Z3542⟩⟩,⟨⟨Z520,(R (R (R Z4884 u51 51) u78 78) u112 112),Z520,Z520⟩,⟨Z1505,(R (R Z5468 u51 51) u91 91),Z1505,Z1505⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6554 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3758,(R (R Z7261 u46 46) u95 95),Z3758,Z3758⟩⟩,⟨⟨(R (R Z752 u77 77) u95 95),(R Z5016 u51 51),(R (R Z752 u77 77) u95 95),(R (R Z752 u77 77) u95 95)⟩,⟨Z1765,(R (R Z5674 u50 50) u114 114),Z1765,Z1765⟩,⟨(R u57 Z2922 57),Z6787,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R Z4080 u103 103),(R Z7518 u46 46),(R Z4080 u103 103),(R Z4080 u103 103)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4599 u50 50) u114 114),(R Z7744 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1103,(R Z5212 u91 91),Z1103,Z1103⟩,⟨(R u121 Z2115 121),(R Z5994 u95 95),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3341,Z6976,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4804 u78 78) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1305,(R Z5372 u103 103),Z1305,Z1305⟩,⟨(R u60 Z2245 60),(R Z6338 u47 47),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3591,Z7131,Z3591,Z3591⟩⟩,⟨⟨(R u4 Z561 4),Z4923,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1541 96),(R (R (R Z5497 u50 50) u91 91) u114 114),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u53 Z2731 53),Z6634,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3837,(R Z7407 u46 46),Z3837,Z3837⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z5045 u50 50) u114 114),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u68 Z1857 68),(R (R Z5718 u103 103) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2941 121),(R Z6820 u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R (R Z4167 u50 50) u114 114),(R (R Z7561 u46 46) u47 47),(R (R Z4167 u50 50) u114 114),(R (R Z4167 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4676 u50 50) u51 51) u114 114),(R (R Z7788 u47 47) u95 95),(R u68 Z170 68)⟩,⟨Z1124,(R (R Z5261 u103 103) u112 112),Z1124,Z1124⟩,⟨Z2166,Z6070,Z2166,Z2166⟩,⟨Z3412,Z7017,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4838 u78 78) u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1335,(R (R (R Z5397 u50 50) u112 112) u114 114),Z1335,Z1335⟩,⟨Z2323,Z6426,Z2323,Z2323⟩,⟨Z3644,Z7191,Z3644,Z3644⟩⟩,⟨⟨(R u13 Z606 13),(R Z4956 u91 91),(R u13 Z606 13),(R u13 Z606 13)⟩,⟨(R u96 Z1643 96),Z5542,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u117 Z2750 117),Z6716,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3878,Z7438,Z3878,Z3878⟩⟩,⟨⟨Z895,(R Z5090 u91 91),Z895,Z895⟩,⟨Z1937,(R (R Z5755 u50 50) u114 114),Z1937,Z1937⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z6844 u46 46),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z4306,(R Z7619 u46 46),Z4306,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4398 u50 50) u114 114),Z7673,(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R Z5147 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1973,(R (R (R Z5802 u50 50) u51 51) u114 114),Z1973,Z1973⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6892 u95 95),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z254,(R Z4752 u78 78),Z254,Z254⟩,⟨Z1178,(R Z5305 u51 51),Z1178,Z1178⟩,⟨Z2189,(R Z6158 u47 47),Z2189,Z2189⟩,⟨Z3488,Z7077,Z3488,Z3488⟩⟩,⟨⟨(R Z487 u78 78),(R Z4867 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1447,(R (R Z5454 u91 91) u103 103),Z1447,Z1447⟩,⟨(R (R Z2449 u103 103) u112 112),Z6510,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3722,(R Z7235 u47 47),Z3722,Z3722⟩⟩,⟨⟨(R u13 Z708 13),(R Z5002 u103 103),(R u13 Z708 13),(R u13 Z708 13)⟩,⟨(R Z1734 u36 36),(R (R Z5575 u50 50) u114 114),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u117 Z2843 117),Z6752,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨(R (R (R Z4027 u50 50) u78 78) u114 114),(R Z7476 u47 47),(R (R (R Z4027 u50 50) u78 78) u114 114),(R (R (R Z4027 u50 50) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4548 u103 103),Z7712,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5182 u50 50) u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2052 u36 36),(R (R (R Z5855 u50 50) u51 51) u114 114),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u128 Z3242 128),(R Z6937 u95 95),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z321,(R Z4787 u78 78),Z321,Z321⟩,⟨(R u57 Z1254 57),(R Z5356 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2232,Z6298,Z2232,Z2232⟩,⟨Z3550,Z7110,Z3550,Z3550⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4892 u50 50) u78 78) u114 114),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1509,(R (R (R Z5475 u50 50) u91 91) u114 114),Z1509,Z1509⟩,⟨Z2659,(R Z6581 u95 95),Z2659,Z2659⟩,⟨Z3762,(R Z7274 u46 46),Z3762,Z3762⟩⟩,⟨⟨(R Z756 u95 95),(R (R Z5023 u50 50) u114 114),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R Z1791 u51 51),Z5686,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u57 Z2929 57),Z6796,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R (R Z4100 u50 50) u114 114),(R Z7527 u46 46),(R (R Z4100 u50 50) u114 114),(R (R Z4100 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4616,Z7754,(R u4 Z152 4)⟩,⟨Z1110,(R Z5221 u91 91),Z1110,Z1110⟩,⟨(R u121 Z2123 121),Z6010,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3355,Z6982,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4808 u51 51) u78 78) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1315,Z5380,Z1315,Z1315⟩,⟨(R u60 Z2261 60),Z6362,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3609,(R Z7139 u95 95),Z3609,Z3609⟩⟩,⟨⟨(R u68 Z574 68),Z4935,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1565,Z5523,Z1565,Z1565⟩,⟨(R u117 Z2737 117),Z6653,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3858,(R Z7419 u46 46),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z843 65),Z5059,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R (R (R Z5726 u50 50) u103 103) u114 114),Z1871,Z1871⟩,⟨(R u121 Z2945 121),(R Z6826 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z4188,Z7578,Z4188,Z4188⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4704 u51 51),(R (R Z7812 u46 46) u47 47),(R u68 Z174 68)⟩,⟨Z1128,Z5268,Z1128,Z1128⟩,⟨Z2173,(R Z6086 u46 46),Z2173,Z2173⟩,⟨Z3418,(R Z7027 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4844 u51 51) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1339,(R (R (R Z5403 u50 50) u51 51) u114 114),Z1339,Z1339⟩,⟨(R Z2345 u77 77),Z6450,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3651,Z7197,Z3651,Z3651⟩⟩,⟨⟨(R u13 Z619 13),(R (R (R Z4960 u50 50) u91 91) u114 114),(R u13 Z619 13),(R u13 Z619 13)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5549,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R Z6722 u95 95),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,⟨Z3883,(R Z7444 u95 95),Z3883,Z3883⟩⟩,⟨⟨(R Z914 u114 114),(R Z5101 u91 91),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1952,(R Z5761 u112 112),Z1952,Z1952⟩,⟨(R u57 Z3012 57),(R (R Z6852 u46 46) u95 95),(R u57 Z3012 57),(R u57 Z3012 57)⟩,⟨(R Z4322 u91 91),Z7633,(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4346 u50 50) u91 91) u114 114),Z7645,(R u1 Z8 1)⟩,⟨(R (R Z940 u20 20) u51 51),(R Z5108 u112 112),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨Z1961,(R Z5773 u112 112),Z1961,Z1961⟩,⟨(R u60 (R u52 Z3072 52) 60),(R Z6870 u46 46),(R u60 (R u52 Z3072 52) 60),(R u60 (R u52 Z3072 52) 60)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4737 u78 78),(R Z7834 u47 47),(R u65 Z207 65)⟩,⟨Z1137,Z5275,Z1137,Z1137⟩,⟨Z2178,Z6122,Z2178,Z2178⟩,⟨Z3427,Z7043,Z3427,Z3427⟩⟩,⟨⟨Z440,(R (R Z4851 u78 78) u103 103),Z440,Z440⟩,⟨Z1349,(R (R Z5420 u91 91) u103 103),Z1349,Z1349⟩,⟨Z2382,Z6466,Z2382,Z2382⟩,⟨Z3682,Z7209,Z3682,Z3682⟩⟩,⟨⟨(R u13 Z655 13),(R Z4968 u103 103),(R u13 Z655 13),(R u13 Z655 13)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5557,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u117 Z2787 117),Z6736,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨(R Z3987 u78 78),(R Z7450 u47 47),(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4419,(R (R Z7682 u46 46) u47 47),(R u65 Z27 65)⟩,⟨(R Z1018 u116 116),(R (R Z5159 u50 50) u114 114),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R Z1998 u47 47),(R Z5821 u112 112),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u128 Z3196 128),Z6904,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4759 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u56 Z1186 56),(R Z5318 u91 91),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2213,Z6186,Z2213,Z2213⟩,⟨Z3498,(R Z7086 u95 95),Z3498,Z3498⟩⟩,⟨⟨Z493,(R Z4874 u78 78),Z493,Z493⟩,⟨Z1478,(R (R (R Z5459 u51 51) u91 91) u103 103),Z1478,Z1478⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6522 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3732,(R Z7248 u95 95),Z3732,Z3732⟩⟩,⟨⟨(R u13 Z717 13),(R (R Z5007 u51 51) u103 103),(R u13 Z717 13),(R u13 Z717 13)⟩,⟨Z1740,(R Z5655 u103 103),Z1740,Z1740⟩,⟨(R (R u56 Z2883 56) u64 64),(R Z6760 u46 46),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩,⟨Z4052,Z7502,Z4052,Z4052⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4566 u50 50) u114 114),(R Z7723 u46 46),Z88⟩,⟨Z1079,(R (R Z5202 u50 50) u114 114),Z1079,Z1079⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z5962,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),(R Z6955 u46 46),(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128)⟩⟩,⟨⟨(R Z333 u103 103),(R (R Z4794 u51 51) u78 78),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u121 Z1280 121),(R Z5363 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2237,Z6318,Z2237,Z2237⟩,⟨Z3574,Z7118,Z3574,Z3574⟩⟩,⟨⟨Z546,(R Z4906 u91 91),Z546,Z546⟩,⟨Z1520,(R Z5486 u91 91),Z1520,Z1520⟩,⟨(R u53 Z2721 53),Z6602,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3826,(R Z7284 u47 47),Z3826,Z3826⟩⟩,⟨⟨Z771,Z5034,Z771,Z771⟩,⟨(R Z1814 u103 103),(R Z5708 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z2934 121),(R Z6803 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z4124,(R Z7542 u46 46),Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4642,(R (R Z7763 u46 46) u47 47),(R u68 Z163 68)⟩,⟨Z1117,(R Z5230 u51 51),Z1117,Z1117⟩,⟨Z2140,Z6034,Z2140,Z2140⟩,⟨Z3376,(R Z6997 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z371 68),(R Z4816 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1322,(R Z5385 u51 51),Z1322,Z1322⟩,⟨(R Z2290 u112 112),Z6382,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3632,(R Z7159 u46 46),Z3632,Z3632⟩⟩,⟨⟨(R u68 Z586 68),(R Z4945 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1570,(R Z5532 u103 103),Z1570,Z1570⟩,⟨(R u117 Z2742 117),(R Z6673 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3866,Z7426,Z3866,Z3866⟩⟩,⟨⟨Z864,Z5078,Z864,Z864⟩,⟨(R u117 Z1903 117),(R (R Z5736 u103 103) u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2952 57),Z6834,(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨Z4224,(R Z7593 u46 46),Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4368 u91 91),(R Z7649 u47 47),(R u1 Z12 1)⟩,⟨Z956,(R Z5127 u103 103),Z956,Z956⟩,⟨Z1966,(R Z5781 u51 51),Z1966,Z1966⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6878 u46 46) u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z225 u77 77),(R Z4742 u78 78),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1158,(R Z5287 u51 51),Z1158,Z1158⟩,⟨Z2182,(R Z6134 u95 95),Z2182,Z2182⟩,⟨Z3443,Z7069,Z3443,Z3443⟩⟩,⟨⟨Z459,(R (R Z4857 u78 78) u103 103),Z459,Z459⟩,⟨Z1367,(R Z5429 u91 91),Z1367,Z1367⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6482 u47 47),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3696,Z7221,Z3696,Z3696⟩⟩,⟨⟨Z663,(R Z4972 u112 112),Z663,Z663⟩,⟨(R u65 Z1689 65),Z5564,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2806,Z6740,Z2806,Z2806⟩,⟨(R (R Z4008 u78 78) u103 103),(R (R Z7458 u47 47) u95 95),(R (R Z4008 u78 78) u103 103),(R (R Z4008 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4490 u50 50) u114 114),(R Z7693 u46 46),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),Z5170,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2032,(R (R Z5827 u50 50) u114 114),Z2032,Z2032⟩,⟨(R u128 Z3200 128),Z6911,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z291,(R Z4767 u78 78),Z291,Z291⟩,⟨(R u96 Z1219 96),(R Z5329 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2221,Z6206,Z2221,Z2221⟩,⟨Z3505,(R Z7092 u47 47),Z3505,Z3505⟩⟩,⟨⟨Z517,(R Z4881 u78 78),Z517,Z517⟩,⟨(R Z1498 u77 77),(R Z5465 u91 91),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6546,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3738,(R Z7254 u47 47),Z3738,Z3738⟩⟩,⟨⟨Z738,Z5013,Z738,Z738⟩,⟨(R Z1761 u114 114),(R Z5662 u103 103),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u57 Z2918 57),Z6782,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R Z4063 u91 91),(R Z7509 u47 47),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4590,(R Z7736 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,(R Z5208 u91 91),Z1093,Z1093⟩,⟨(R u57 Z2089 57),Z5982,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3327,(R Z6968 u47 47),Z3327,Z3327⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4801 u78 78) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1299,(R (R (R Z5367 u50 50) u103 103) u114 114),Z1299,Z1299⟩,⟨Z2241,Z6330,Z2241,Z2241⟩,⟨Z3583,(R Z7124 u46 46),Z3583,Z3583⟩⟩,⟨⟨(R u4 Z555 4),Z4920,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1535,(R (R Z5492 u91 91) u112 112),Z1535,Z1535⟩,⟨(R u53 Z2726 53),(R Z6618 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3832,Z7401,Z3832,Z3832⟩⟩,⟨⟨(R Z783 u32 32),(R Z5040 u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u68 Z1848 68),(R Z5715 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2938 121),(R Z6815 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z4136,(R Z7554 u47 47),Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4666 u112 112),(R (R Z7783 u46 46) u95 95),(R u68 Z167 68)⟩,⟨Z1121,(R Z5251 u112 112),Z1121,Z1121⟩,⟨(R Z2161 u46 46),Z6054,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3385,(R (R Z7005 u46 46) u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4820 u50 50) u78 78) u114 114),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1329,(R (R Z5391 u50 50) u114 114),Z1329,Z1329⟩,⟨Z2295,Z6406,Z2295,Z2295⟩,⟨Z3639,(R (R Z7167 u46 46) u47 47),Z3639,Z3639⟩⟩,⟨⟨(R u68 Z592 68),(R Z4952 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1574 u32 32),(R (R (R Z5536 u50 50) u103 103) u114 114),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u117 Z2747 117),(R Z6679 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3875,(R Z7431 u47 47),Z3875,Z3875⟩⟩,⟨⟨(R (R Z888 u20 20) u50 50),Z5086,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u117 Z1917 117),(R (R Z5745 u51 51) u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2979 121),Z6841,(R u121 Z2979 121),(R u121 Z2979 121)⟩,⟨Z4274,(R (R Z7602 u47 47) u95 95),Z4274,Z4274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4390,(R Z7663 u46 46),(R u1 Z17 1)⟩,⟨(R Z968 u91 91),(R (R Z5141 u103 103) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1970,(R (R Z5797 u51 51) u112 112),Z1970,Z1970⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6889,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z249,(R (R Z4746 u51 51) u78 78),Z249,Z249⟩,⟨Z1174,(R Z5296 u112 112),Z1174,Z1174⟩,⟨Z2186,Z6150,Z2186,Z2186⟩,⟨Z3470,(R Z7073 u95 95),Z3470,Z3470⟩⟩,⟨⟨Z466,(R (R (R Z4862 u50 50) u78 78) u114 114),Z466,Z466⟩,⟨(R u60 Z1410 60),(R (R Z5447 u91 91) u112 112),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2443,(R Z6498 u95 95),Z2443,Z2443⟩,⟨Z3713,(R Z7229 u95 95),Z3713,Z3713⟩⟩,⟨⟨Z705,(R Z4991 u103 103),Z705,Z705⟩,⟨(R u65 Z1700 65),(R Z5570 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2820 53),(R Z6745 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨(R (R Z4022 u78 78) u112 112),(R Z7471 u47 47),(R (R Z4022 u78 78) u112 112),(R (R Z4022 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4530 u50 50) u103 103) u114 114),(R (R Z7702 u47 47) u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5177 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u56 Z2044 56),(R (R (R Z5842 u50 50) u112 112) u114 114),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3233 u64 64),Z6934,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z306,(R Z4783 u78 78),Z306,Z306⟩,⟨(R u57 Z1239 57),Z5338,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2226,(R Z6222 u47 47),Z2226,Z2226⟩,⟨Z3546,Z7107,Z3546,Z3546⟩⟩,⟨⟨Z523,(R (R Z4887 u78 78) u112 112),Z523,Z523⟩,⟨Z1506,(R Z5472 u91 91),Z1506,Z1506⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6558 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3759,(R (R Z7262 u47 47) u95 95),Z3759,Z3759⟩⟩,⟨⟨(R Z753 u77 77),Z5019,(R Z753 u77 77),(R Z753 u77 77)⟩,⟨(R (R Z1788 u36 36) u51 51),(R Z5675 u51 51),(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,⟨(R u57 Z2926 57),Z6788,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z4088,(R Z7522 u95 95),Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4603 u51 51),Z7748,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1105,(R Z5214 u91 91),Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z5998,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,Z6977,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4805 u78 78) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1310,Z5373,Z1310,Z1310⟩,⟨(R u60 Z2248 60),(R Z6340 u47 47),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3593,Z7132,Z3593,Z3593⟩⟩,⟨⟨(R u4 Z563 4),Z4927,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1544,(R (R (R Z5498 u50 50) u91 91) u114 114),Z1544,Z1544⟩,⟨(R u53 Z2732 53),(R Z6638 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3840,(R Z7408 u47 47),Z3840,Z3840⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z5046 u50 50) u114 114),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u68 Z1859 68),(R (R (R Z5719 u50 50) u103 103) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2942 121),Z6823,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R (R Z4168 u50 50) u114 114),Z7568,(R (R Z4168 u50 50) u114 114),(R (R Z4168 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4686 u50 50) u114 114),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u68 Z171 68)⟩,⟨Z1125,(R (R Z5263 u51 51) u103 103),Z1125,Z1125⟩,⟨Z2167,Z6074,Z2167,Z2167⟩,⟨Z3413,(R Z7018 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R u13 (R u1 Z392 1) 13),(R Z4841 u78 78),(R u13 (R u1 Z392 1) 13),(R u13 (R u1 Z392 1) 13)⟩,⟨Z1336,(R (R Z5398 u51 51) u112 112),Z1336,Z1336⟩,⟨Z2326,Z6430,Z2326,Z2326⟩,⟨Z3645,Z7192,Z3645,Z3645⟩⟩,⟨⟨(R u13 Z607 13),(R Z4957 u91 91),(R u13 Z607 13),(R u13 Z607 13)⟩,⟨(R u96 Z1644 96),Z5543,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u117 Z2751 117),Z6718,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3880,Z7439,Z3880,Z3880⟩⟩,⟨⟨Z901,(R (R Z5095 u91 91) u112 112),Z901,Z901⟩,⟨(R Z1945 u46 46),(R Z5756 u51 51),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z6845 u47 47),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z4310,(R Z7620 u47 47),Z4310,Z4310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4399 u50 50) u114 114),(R Z7674 u46 46),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R (R Z5151 u50 50) u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1974,(R (R Z5805 u50 50) u114 114),Z1974,Z1974⟩,⟨(R Z3180 u64 64),Z6893,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z258,(R (R Z4753 u78 78) u91 91),Z258,Z258⟩,⟨(R Z1179 u95 95),(R Z5313 u91 91),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2193,(R Z6160 u47 47),Z2193,Z2193⟩,⟨Z3489,(R Z7078 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R Z488 u78 78),(R Z4868 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u13 Z1450 13),(R (R Z5455 u91 91) u103 103),(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨(R Z2450 u112 112),Z6514,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3725,Z7238,Z3725,Z3725⟩⟩,⟨⟨Z710,(R Z5003 u103 103),Z710,Z710⟩,⟨(R (R Z1735 u36 36) u50 50),(R (R Z5576 u50 50) u114 114),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u117 Z2845 117),Z6754,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨(R (R (R Z4028 u50 50) u78 78) u114 114),(R Z7479 u46 46),(R (R (R Z4028 u50 50) u78 78) u114 114),(R (R (R Z4028 u50 50) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4553,(R Z7715 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),Z5192,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z5856 u50 50) u51 51) u114 114),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u128 Z3243 128),Z6940,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z328,(R (R Z4788 u78 78) u103 103),Z328,Z328⟩,⟨(R u121 Z1268 121),(R (R Z5357 u50 50) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2233,Z6302,Z2233,Z2233⟩,⟨Z3563,Z7112,Z3563,Z3563⟩⟩,⟨⟨Z541,(R (R (R Z4893 u50 50) u78 78) u114 114),Z541,Z541⟩,⟨Z1510,(R (R Z5476 u51 51) u91 91),Z1510,Z1510⟩,⟨(R Z2660 u116 116),(R Z6582 u95 95),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3763,(R Z7275 u47 47),Z3763,Z3763⟩⟩,⟨⟨(R (R Z757 u77 77) u95 95),(R Z5024 u51 51),(R (R Z757 u77 77) u95 95),(R (R Z757 u77 77) u95 95)⟩,⟨Z1793,(R (R (R Z5687 u50 50) u112 112) u114 114),Z1793,Z1793⟩,⟨(R u121 Z2930 121),Z6798,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z4104 u51 51),(R Z7528 u47 47),(R Z4104 u51 51),(R Z4104 u51 51)⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u20 20) u36 36),Z4620,(R Z7755 u46 46),(R (R (R u4 Z158 4) u20 20) u36 36)⟩,⟨Z1113,(R Z5224 u103 103),Z1113,Z1113⟩,⟨(R u121 Z2125 121),(R Z6014 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3357,Z6985,Z3357,Z3357⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4811 u78 78) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1316,Z5381,Z1316,Z1316⟩,⟨(R Z2264 u36 36),(R Z6366 u95 95),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3610,(R (R Z7141 u46 46) u95 95),Z3610,Z3610⟩⟩,⟨⟨(R u68 Z577 68),Z4936,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1566,Z5524,Z1566,Z1566⟩,⟨(R u117 Z2738 117),Z6654,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3859,(R Z7420 u47 47),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z845 65),Z5072,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1874 53),(R (R Z5727 u51 51) u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2946,Z6829,Z2946,Z2946⟩,⟨(R Z4195 u91 91),Z7582,(R Z4195 u91 91),(R Z4195 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4730,(R Z7820 u47 47),(R u1 Z176 1)⟩,⟨Z1129,Z5269,Z1129,Z1129⟩,⟨Z2174,(R Z6090 u47 47),Z2174,Z2174⟩,⟨Z3420,(R Z7028 u47 47),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z422 65),(R Z4847 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1340,(R (R Z5407 u50 50) u114 114),Z1340,Z1340⟩,⟨(R Z2346 u77 77),Z6454,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3671,(R Z7198 u46 46),Z3671,Z3671⟩⟩,⟨⟨(R u13 Z620 13),(R (R Z4961 u51 51) u91 91),(R u13 Z620 13),(R u13 Z620 13)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5550,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6725,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,⟨Z3884,Z7445,Z3884,Z3884⟩⟩,⟨⟨(R Z915 u114 114),Z5103,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1954,(R (R Z5762 u50 50) u114 114),Z1954,Z1954⟩,⟨(R u57 Z3015 57),(R (R Z6853 u47 47) u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩,⟨(R (R Z4328 u91 91) u103 103),(R Z7634 u95 95),(R (R Z4328 u91 91) u103 103),(R (R Z4328 u91 91) u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4362 u91 91),Z7646,(R u1 Z9 1)⟩,⟨(R (R Z941 u20 20) u51 51),(R (R Z5109 u50 50) u114 114),(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨Z1963,(R (R (R Z5774 u50 50) u51 51) u114 114),Z1963,Z1963⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6871 u47 47),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4739 u78 78),(R (R Z7837 u46 46) u47 47),(R u65 Z208 65)⟩,⟨Z1143,Z5276,Z1143,Z1143⟩,⟨Z2179,Z6126,Z2179,Z2179⟩,⟨Z3428,(R Z7044 u95 95),Z3428,Z3428⟩⟩,⟨⟨Z446,(R (R (R Z4852 u78 78) u103 103) u112 112),Z446,Z446⟩,⟨Z1358,(R Z5423 u91 91),Z1358,Z1358⟩,⟨Z2391,Z6470,Z2391,Z2391⟩,⟨Z3684,(R Z7212 u47 47),Z3684,Z3684⟩⟩,⟨⟨(R u13 Z657 13),Z4969,(R u13 Z657 13),(R u13 Z657 13)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5558,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u117 Z2788 117),Z6737,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨(R (R Z3989 u78 78) u91 91),(R Z7455 u95 95),(R (R Z3989 u78 78) u91 91),(R (R Z3989 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4420,(R Z7688 u95 95),(R u65 Z28 65)⟩,⟨Z1023,Z5163,Z1023,Z1023⟩,⟨(R Z2001 u47 47),(R Z5822 u112 112),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u128 Z3197 128),Z6905,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4761 u78 78) u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5320 u91 91) u112 112),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2216,Z6190,Z2216,Z2216⟩,⟨Z3500,Z7087,Z3500,Z3500⟩⟩,⟨⟨Z512,(R (R Z4876 u78 78) u112 112),Z512,Z512⟩,⟨(R Z1495 u95 95),(R (R Z5462 u91 91) u103 103),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6534 u95 95),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3733,Z7251,Z3733,Z3733⟩⟩,⟨⟨(R u13 Z719 13),(R Z5010 u103 103),(R u13 Z719 13),(R u13 Z719 13)⟩,⟨Z1743,(R (R Z5656 u103 103) u112 112),Z1743,Z1743⟩,⟨(R u57 Z2914 57),(R Z6761 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z4059,Z7506,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4568 u50 50) u114 114),(R Z7724 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,(R Z5203 u51 51),Z1087,Z1087⟩,⟨(R (R Z2082 u112 112) u120 120),Z5970,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3317,Z6961,Z3317,Z3317⟩⟩,⟨⟨Z334,(R Z4797 u78 78),Z334,Z334⟩,⟨(R Z1282 u91 91),(R Z5364 u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2238,Z6322,Z2238,Z2238⟩,⟨Z3575,(R Z7119 u95 95),Z3575,Z3575⟩⟩,⟨⟨(R u4 Z548 4),Z4907,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1527 96),(R Z5487 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u53 Z2722 53),Z6606,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3827,(R (R Z7287 u46 46) u47 47),Z3827,Z3827⟩⟩,⟨⟨Z773,Z5035,Z773,Z773⟩,⟨Z1815,(R Z5709 u103 103),Z1815,Z1815⟩,⟨(R u121 Z2935 121),(R Z6809 u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z4126,(R Z7543 u47 47),Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4648,(R (R Z7773 u47 47) u95 95),(R u68 Z164 68)⟩,⟨Z1118,Z5233,Z1118,Z1118⟩,⟨Z2151,Z6042,Z2151,Z2151⟩,⟨Z3380,(R Z6998 u47 47),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z372 68),(R Z4817 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1325,Z5388,Z1325,Z1325⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6386 u46 46),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3633,(R Z7160 u47 47),Z3633,Z3633⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4946 u50 50) u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1571,(R Z5533 u103 103),Z1571,Z1571⟩,⟨(R u117 Z2743 117),(R Z6674 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3868,Z7428,Z3868,Z3868⟩⟩,⟨⟨Z869,Z5080,Z869,Z869⟩,⟨(R u117 Z1905 117),(R (R Z5737 u103 103) u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2953 57),(R Z6835 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨(R (R Z4230 u50 50) u114 114),(R Z7594 u47 47),(R (R Z4230 u50 50) u114 114),(R (R Z4230 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4380 u103 103),(R Z7654 u95 95),(R u1 Z13 1)⟩,⟨(R Z964 u91 91),(R (R Z5132 u50 50) u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1967,(R Z5789 u112 112),Z1967,Z1967⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6886,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z228,(R Z4743 u78 78),Z228,Z228⟩,⟨Z1161,Z5291,Z1161,Z1161⟩,⟨Z2183,Z6138,Z2183,Z2183⟩,⟨Z3445,Z7070,Z3445,Z3445⟩⟩,⟨⟨Z461,(R (R Z4858 u78 78) u103 103),Z461,Z461⟩,⟨Z1394,(R Z5430 u91 91),Z1394,Z1394⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z6484 u47 47),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3707,(R Z7224 u47 47),Z3707,Z3707⟩⟩,⟨⟨Z664,(R (R Z4973 u50 50) u114 114),Z664,Z664⟩,⟨(R u65 Z1692 65),Z5565,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6742,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,⟨(R Z4010 u78 78),Z7462,(R Z4010 u78 78),(R Z4010 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4513 u103 103),(R Z7694 u47 47),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),Z5171,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u56 Z2033 56),(R Z5830 u51 51),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3209,Z6912,Z3209,Z3209⟩⟩,⟨⟨Z301,(R (R Z4769 u78 78) u91 91),Z301,Z301⟩,⟨(R u96 Z1222 96),Z5331,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2222,Z6210,Z2222,Z2222⟩,⟨Z3534,Z7095,Z3534,Z3534⟩⟩,⟨⟨Z518,(R Z4882 u78 78),Z518,Z518⟩,⟨(R (R Z1499 u77 77) u95 95),(R (R Z5466 u91 91) u112 112),(R (R Z1499 u77 77) u95 95),(R (R Z1499 u77 77) u95 95)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6549,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3739,(R Z7259 u95 95),Z3739,Z3739⟩⟩,⟨⟨Z740,(R Z5014 u112 112),Z740,Z740⟩,⟨(R Z1762 u114 114),(R (R Z5666 u50 50) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u57 Z2920 57),Z6783,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z4066,(R Z7513 u95 95),Z4066,Z4066⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4592,(R (R Z7737 u46 46) u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1099,(R Z5210 u91 91),Z1099,Z1099⟩,⟨(R u57 Z2095 57),Z5986,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3331,Z6972,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1300,(R (R Z5368 u51 51) u103 103),Z1300,Z1300⟩,⟨Z2242,(R Z6334 u46 46),Z2242,Z2242⟩,⟨Z3586,(R Z7128 u95 95),Z3586,Z3586⟩⟩,⟨⟨(R u4 Z557 4),Z4921,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1537 96),(R (R Z5493 u91 91) u112 112),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u53 Z2728 53),(R Z6620 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3833,(R Z7402 u95 95),Z3833,Z3833⟩⟩,⟨⟨(R Z784 u32 32),(R Z5041 u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u68 Z1851 68),(R Z5716 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2939 121),Z6818,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z4150,(R Z7557 u46 46),Z4150,Z4150⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4673 u50 50) u51 51) u114 114),(R (R Z7784 u47 47) u95 95),(R u68 Z168 68)⟩,⟨Z1122,Z5256,Z1122,Z1122⟩,⟨Z2163,Z6058,Z2163,Z2163⟩,⟨Z3386,(R (R Z7006 u47 47) u95 95),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z379 68),(R Z4824 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1330,Z5395,Z1330,Z1330⟩,⟨(R (R Z2316 u46 46) u47 47),Z6418,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3641,Z7189,Z3641,Z3641⟩⟩,⟨⟨(R u13 Z602 13),(R Z4954 u91 91),(R u13 Z602 13),(R u13 Z602 13)⟩,⟨(R Z1577 u32 32),(R Z5540 u103 103),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u117 Z2748 117),(R Z6680 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3876,Z7434,Z3876,Z3876⟩⟩,⟨⟨(R (R Z890 u20 20) u50 50),Z5087,(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R Z1919 u103 103),(R (R Z5746 u51 51) u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2982 121),Z6842,(R u121 Z2982 121),(R u121 Z2982 121)⟩,⟨Z4282,(R Z7609 u47 47),Z4282,Z4282⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4392,(R Z7664 u47 47),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R (R (R Z5142 u50 50) u103 103) u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1971,(R Z5800 u112 112),Z1971,Z1971⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6890,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z250,(R Z4749 u78 78),Z250,Z250⟩,⟨(R Z1176 u95 95),(R Z5297 u112 112),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2187,(R Z6153 u46 46),Z2187,Z2187⟩,⟨Z3471,Z7074,Z3471,Z3471⟩⟩,⟨⟨Z476,(R (R Z4863 u51 51) u78 78),Z476,Z476⟩,⟨(R (R Z1415 u20 20) u32 32),(R (R (R Z5448 u50 50) u91 91) u114 114),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2446,Z6502,Z2446,Z2446⟩,⟨Z3718,Z7230,Z3718,Z3718⟩⟩,⟨⟨(R u13 Z706 13),(R (R Z4996 u50 50) u114 114),(R u13 Z706 13),(R u13 Z706 13)⟩,⟨Z1706,(R Z5571 u112 112),Z1706,Z1706⟩,⟨(R u53 Z2821 53),Z6749,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R (R (R Z4025 u50 50) u78 78) u114 114),Z7474,(R (R (R Z4025 u50 50) u78 78) u114 114),(R (R (R Z4025 u50 50) u78 78) u114 114)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4532 u50 50) u103 103) u114 114),(R Z7708 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z5178 u50 50) u51 51) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u56 Z2046 56),(R (R Z5845 u51 51) u112 112),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6935,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z310,(R (R Z4784 u78 78) u91 91),Z310,Z310⟩,⟨(R u57 Z1242 57),Z5339,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2228,(R Z6224 u47 47),Z2228,Z2228⟩,⟨Z3547,Z7108,Z3547,Z3547⟩⟩,⟨⟨Z526,(R (R Z4888 u78 78) u112 112),Z526,Z526⟩,⟨Z1507,(R Z5473 u91 91),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6570 u95 95),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3760,Z7267,Z3760,Z3760⟩⟩,⟨⟨(R (R Z754 u77 77) u95 95),Z5020,(R (R Z754 u77 77) u95 95),(R (R Z754 u77 77) u95 95)⟩,⟨(R (R Z1789 u36 36) u51 51),Z5678,(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,⟨(R u57 Z2927 57),(R Z6789 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R (R Z4098 u50 50) u114 114),Z7525,(R (R Z4098 u50 50) u114 114),(R (R Z4098 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4604 u51 51),(R Z7750 u46 46),(R u4 Z144 4)⟩,⟨Z1107,(R (R Z5215 u91 91) u112 112),Z1107,Z1107⟩,⟨(R u121 Z2119 121),Z6002,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,(R Z6978 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1311,(R Z5375 u112 112),Z1311,Z1311⟩,⟨(R u60 Z2254 60),Z6354,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3596,(R Z7133 u46 46),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z564 4),(R Z4930 u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1551 u78 78),(R (R Z5501 u51 51) u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u53 Z2735 53),(R Z6642 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3841,(R Z7414 u95 95),Z3841,Z3841⟩⟩,⟨⟨(R u1 Z814 1),(R Z5049 u51 51),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1862 68),(R Z5723 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2943 121),Z6824,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z4184,(R Z7574 u46 46),Z4184,Z4184⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4690 u50 50) u114 114),(R Z7805 u47 47),(R u68 Z172 68)⟩,⟨Z1126,(R Z5266 u103 103),Z1126,Z1126⟩,⟨Z2169,Z6078,Z2169,Z2169⟩,⟨Z3415,(R Z7023 u46 46),Z3415,Z3415⟩⟩,⟨⟨(R u13 (R u1 Z398 1) 13),(R (R Z4842 u78 78) u112 112),(R u13 (R u1 Z398 1) 13),(R u13 (R u1 Z398 1) 13)⟩,⟨Z1337,(R Z5401 u112 112),Z1337,Z1337⟩,⟨Z2342,(R Z6434 u46 46),Z2342,Z2342⟩,⟨Z3647,(R Z7193 u95 95),Z3647,Z3647⟩⟩,⟨⟨(R u13 Z609 13),(R Z4958 u91 91),(R u13 Z609 13),(R u13 Z609 13)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5544 u112 112),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u117 Z2752 117),Z6719,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3881,(R Z7440 u46 46),Z3881,Z3881⟩⟩,⟨⟨Z911,(R (R (R Z5096 u50 50) u91 91) u114 114),Z911,Z911⟩,⟨(R Z1948 u46 46),Z5759,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z6850 u95 95),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z4313 u91 91),(R Z7623 u46 46),(R Z4313 u91 91),(R Z4313 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4402 u51 51),(R Z7675 u47 47),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),Z5155,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1975,(R (R Z5806 u50 50) u114 114),Z1975,Z1975⟩,⟨(R (R Z3181 u46 46) u64 64),Z6895,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z264,(R Z4754 u78 78),Z264,Z264⟩,⟨(R Z1180 u95 95),(R Z5315 u91 91),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2198,Z6174,Z2198,Z2198⟩,⟨Z3491,(R Z7079 u47 47),Z3491,Z3491⟩⟩,⟨⟨Z490,(R (R Z4869 u78 78) u112 112),Z490,Z490⟩,⟨(R u13 Z1455 13),(R (R Z5456 u91 91) u103 103),(R u13 Z1455 13),(R u13 Z1455 13)⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z6517 u46 46),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3727,Z7242,Z3727,Z3727⟩⟩,⟨⟨Z711,(R Z5004 u103 103),Z711,Z711⟩,⟨(R (R Z1736 u36 36) u50 50),Z5586,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R u117 Z2847 117),(R Z6755 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨(R Z4042 u78 78),(R Z7480 u47 47),(R Z4042 u78 78),(R Z4042 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4556,Z7718,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5193 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z5862 u50 50) u114 114),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u128 Z3245 128),Z6941,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4791 u78 78),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u121 Z1270 121),(R Z5358 u51 51),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2234,Z6306,Z2234,Z2234⟩,⟨Z3564,Z7113,Z3564,Z3564⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4896 u51 51) u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1517,(R Z5479 u91 91),Z1517,Z1517⟩,⟨(R Z2661 u116 116),(R (R Z6585 u46 46) u95 95),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3801,(R Z7279 u46 46),Z3801,Z3801⟩⟩,⟨⟨Z758,(R Z5029 u112 112),Z758,Z758⟩,⟨Z1799,(R Z5692 u112 112),Z1799,Z1799⟩,⟨(R u121 Z2931 121),Z6800,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z4116,(R Z7533 u95 95),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4626 u50 50) u114 114),(R Z7756 u47 47),(R u68 Z160 68)⟩,⟨Z1114,Z5227,Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z6016 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3359,(R Z6992 u95 95),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4812 u78 78) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1317,Z5382,Z1317,Z1317⟩,⟨Z2270,Z6370,Z2270,Z2270⟩,⟨Z3611,(R (R Z7142 u47 47) u95 95),Z3611,Z3611⟩⟩,⟨⟨(R u68 Z580 68),(R Z4937 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1567,(R Z5525 u112 112),Z1567,Z1567⟩,⟨(R u117 Z2739 117),(R Z6657 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3860,Z7423,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z849 65),(R Z5073 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1879 53),(R Z5731 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z6830 u95 95),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R Z4196 u91 91),(R Z7588 u95 95),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z180 1) 13),(R Z4734 u78 78),(R Z7824 u47 47),(R u13 (R u1 Z180 1) 13)⟩,⟨Z1132,(R Z5270 u112 112),Z1132,Z1132⟩,⟨Z2175,Z6102,Z2175,Z2175⟩,⟨Z3422,(R (R Z7031 u46 46) u47 47),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z427 65),(R Z4848 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1344,(R Z5410 u51 51),Z1344,Z1344⟩,⟨(R Z2347 u77 77),Z6456,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3672,(R Z7199 u47 47),Z3672,Z3672⟩⟩,⟨⟨(R u13 Z625 13),(R Z4964 u91 91),(R u13 Z625 13),(R u13 Z625 13)⟩,⟨(R u96 Z1649 96),Z5551,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 Z2761 53),Z6733,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3885,Z7447,Z3885,Z3885⟩⟩,⟨⟨(R Z916 u114 114),(R Z5104 u103 103),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1955,Z5767,Z1955,Z1955⟩,⟨(R u121 Z3036 121),Z6858,(R u121 Z3036 121),(R u121 Z3036 121)⟩,⟨(R Z4330 u91 91),Z7637,(R Z4330 u91 91),(R Z4330 u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34918 ok34918)
