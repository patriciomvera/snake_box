import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s35231 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 107763145932836) (lf 90117)) (node (lf 11879653543) (lf 1080987063388209180) (lf 11879653543) (lf 11879653543)) (node (lf 113813078204559) (lf 1135043453861691492) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718383) (lf 1044912086343729164) (lf 17114718383) (lf 17114718383))) (node (node (lf 13624254603) (lf 102263507337260) (lf 990895284463042616) (lf 13624254603)) (node (lf 11216124826914795094032) (lf 1144037459110920236) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804250415255) (lf 1022401787874983958) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 14765113358) (lf 2039929) (lf 2039929))) (node (node (lf 204821) (lf 1144026464464650316) (lf 990910678565584966) (lf 204821)) (node (lf 16980091067) (lf 9298077849736501100602) (lf 16980091067) (lf 16980091067)) (node (lf 1585320401054597152) (lf 1130506872374657072) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195149) (lf 999913476418306068) (lf 3195149) (lf 3195149))) (node (node (lf 14966513807) (lf 1144050653720461432) (lf 14966513807) (lf 14966513807)) (node (lf 14564270279) (lf 8265105228598277226574) (lf 14564270279) (lf 14564270279)) (node (lf 1117024664621465768) (lf 1859804) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3440973) (lf 747685503234785312) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597587) (lf 3391869) (lf 828753595062485030) (lf 1597587)) (node (lf 12550791339) (lf 1135043453861691420) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192781) (lf 1022399588180606988) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 8559955861018387841038) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 112159850864772) (lf 139646432804871) (lf 882808885621538876) (lf 112159850864772)) (node (lf 169328817668132) (lf 8264979110216524578862) (lf 169328817668132) (lf 169328817668132)) (node (lf 5973401673) (lf 1022420479841370138) (lf 5973401673) (lf 5973401673)) (node (lf 1121531563521802424) (lf 7231844334202947633172) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5972893719) (lf 117654455762951) (lf 127558248792168) (lf 5972893719)) (node (lf 4765294659) (lf 9371909862027747311674) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 1022435875017654328) (lf 827491) (lf 827491)) (node (lf 3440925) (lf 90170020102166) (lf 3440925) (lf 3440925))) (node (node (lf 1319065) (lf 139646432804892) (lf 1319065) (lf 1319065)) (node (lf 13758980235) (lf 9150621001731984375886) (lf 13758980235) (lf 13758980235)) (node (lf 1958125) (lf 6493920523659648335884) (lf 1958125) (lf 1958125)) (node (lf 3490133) (lf 1044923081460006944) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1171591) (lf 8925839388) (lf 108862791794726) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 1035930175722176556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132505178579145) (lf 1022399588314824718) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007251) (lf 90169483231246) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 918836587491065914) (lf 1044957171957956668) (lf 2214731789)) (node (lf 991289) (lf 9371873826633658515502) (lf 991289) (lf 991289)) (node (lf 1117015867454570648) (lf 1022435873407041568) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 139104127525053) (lf 990883187419037716) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14564139161) (lf 1135030260460388448) (lf 14564139161) (lf 14564139161)) (node (lf 112163609419908) (lf 9298239979323086733370) (lf 112163609419908) (lf 112163609419908)) (node (lf 108203214782563297027211302) (lf 118753900298302) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457327) (lf 14765178902) (lf 3457327) (lf 3457327))) (node (node (lf 1351717) (lf 102261292744732) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 1117010363385938006) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 6493974566855176880140) (lf 7584194661) (lf 7584194661)) (node (lf 3408225) (lf 7305658340891777351716) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1253521) (lf 9060515868) (lf 120958090723376) (lf 1253521)) (node (lf 97318524510375) (lf 1080977167783411756) (lf 97318524510375) (lf 97318524510375)) (node (lf 22817734676) (lf 1022408384810631188) (lf 22817734676) (lf 22817734676)) (node (lf 8523817079) (lf 8560136005003482988558) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 1144016568860000314) (lf 7674737355146901635140) (lf 1204243)) (node (lf 1126003273486450858) (lf 8855473078959908634670) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123710025162959) (lf 124809335046180) (lf 123710025162959) (lf 123710025162959)) (node (lf 1148555360443678942) (lf 999902481301864468) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 33537051025429) (lf 1080990363466727526) (lf 33537051025429) (lf 33537051025429)) (node (lf 8486466154191170060422) (lf 9150548943038434689100) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 124809335406672) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440955) (lf 990895282449776666) (lf 3440955) (lf 3440955))) (node (node (lf 8486285992611741450374) (lf 1008919572671741980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898083468) (lf 1144037459110953056) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211023) (lf 990883186882166796) (lf 7584211023) (lf 7584211023)) (node (lf 3539303) (lf 8560118002699601379364) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 118758262374436) (lf 1138821)) (node (lf 12416524453) (lf 126450683117596) (lf 12416524453) (lf 12416524453)) (node (lf 8781650092566125297862) (lf 9298240003512342544486) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856913457) (lf 108861046964236) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11476885643) (lf 123154228576300) (lf 120958627594296) (lf 11476885643)) (node (lf 11879702673) (lf 138546787418156) (lf 11879702673) (lf 11879702673)) (node (lf 135804653068487) (lf 1022418280549646358) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693419988264484920) (lf 6789077440436839301140) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10000416900) (lf 1008919572671741957) (lf 14899789894) (lf 10000416900)) (node (lf 69823216705583) (lf 927843784531230778) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025179345) (lf 124809335144496) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244303) (lf 122060555845652) (lf 3244303) (lf 3244303))) (node (node (lf 122056529363086) (lf 1144052852877934716) (lf 122056529363086) (lf 122056529363086)) (node (lf 15638012101) (lf 9150548944137946316878) (lf 15638012101) (lf 15638012101)) (node (lf 1117024664621220008) (lf 2056414) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3440975) (lf 990888685782564896) (lf 3440975) (lf 3440975)))) (node (node (node (lf 106501) (lf 3506557) (lf 846767993571999782) (lf 106501)) (node (lf 837765199679471754) (lf 918829986595848236) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 101553901350691461298454544) (lf 1022408384273760268) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132506789224625) (lf 82472901722126) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9961593105863934074886) (lf 963865986829303854) (lf 12616974396) (lf 9961593105863934074886)) (node (lf 1387141674337337364) (lf 9150422825756193669166) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 8120967257) (lf 124809469181978) (lf 8120967257) (lf 8120967257)) (node (lf 2072827) (lf 999887088138846228) (lf 2072827) (lf 2072827))) (node (node (lf 3825475609) (lf 1117010363385823237) (lf 3825475609) (lf 3825475609)) (node (lf 13624729795) (lf 9150593969139103825978) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 1044959920468590648) (lf 1892579) (lf 1892579)) (node (lf 3277089) (lf 96767089967126) (lf 3277089) (lf 3277089))) (node (node (lf 1843361) (lf 963865983540641820) (lf 1843361) (lf 1843361)) (node (lf 1679437) (lf 9372026966613175435342) (lf 1679437) (lf 1679437)) (node (lf 1941675) (lf 7231790286609372577804) (lf 1941675) (lf 1941675)) (node (lf 3490135) (lf 108862389141536) (lf 3490135) (lf 3490135)))) (node (node (node (lf 204817) (lf 95666571690012) (lf 14765309990) (lf 204817)) (node (lf 26941189349415) (lf 1144016568389681196) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353737) (lf 1022418280012775438) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023635) (lf 999890386271125518) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 1008908580038639674) (lf 972886377069330494) (lf 5436088337)) (node (lf 16711622809) (lf 9150548926545760272430) (lf 16711622809) (lf 16711622809)) (node (lf 2834506) (lf 15235022880) (lf 2834506) (lf 2834506)) (node (lf 1139548160517701820) (lf 999895884231999508) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1946378251) (lf 126452897726564) (lf 1946378251) (lf 1946378251)) (node (lf 98531217785703672605851654) (lf 9372080998813587701818) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 124809335308356) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309873) (lf 990879889286758426) (lf 3309873) (lf 3309873))) (node (node (lf 92370051022980) (lf 1135009369000722460) (lf 92370051022980) (lf 92370051022980)) (node (lf 114912724033677) (lf 9150621006130030886998) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 990879888347234316) (lf 8389501029) (lf 8389501029)) (node (lf 3514795) (lf 792723698531827748) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646745) (lf 131950321729564) (lf 990899681972748336) (lf 1646745)) (node (lf 131403384938639) (lf 1008923970718318636) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426780905495) (lf 81370504740884) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800679) (lf 9529966606) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 963882479369502796) (lf 7969930296323065118788) (lf 10134659219)) (node (lf 1126002723126591642) (lf 9298239972726016966702) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321423) (lf 16845668388) (lf 15101321423) (lf 15101321423)) (node (lf 3293443) (lf 122055723302932) (lf 3293443) (lf 3293443))) (node (node (lf 33537319477261) (lf 1135033558995271782) (lf 33537319477261) (lf 33537319477261)) (node (lf 4899528773) (lf 9298167931624653324364) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738601) (lf 15235416144) (lf 66527500738601) (lf 66527500738601)) (node (lf 3350935) (lf 10335272986) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 1117005965339246620) (lf 1384489) (lf 1384489)) (node (lf 12322920481182758551622) (lf 9371981940512506298464) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449927727) (lf 990888684440387596) (lf 7449927727) (lf 7449927727)) (node (lf 3391851) (lf 7969840206738331500580) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 14899511332) (lf 1138823)) (node (lf 15637881001) (lf 139646433263644) (lf 15637881001) (lf 15637881001)) (node (lf 8781650092566125265038) (lf 9372081023002843512934) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510992464) (lf 118756651761676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 24740957921293) (lf 126452763508780) (lf 999906881764360248) (lf 24740957921293)) (node (lf 1080961229026295952) (lf 1144040757645852716) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798002144061571270) (lf 124809334931478) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456441) (lf 5903651739295679725588) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 118207768879251) (lf 1035941172919189582) (lf 118761215164496) (lf 118207768879251)) (node (lf 12685025441) (lf 9298086856935755857978) (lf 12685025441) (lf 12685025441)) (node (lf 123709890961569) (lf 16845766704) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162391) (lf 14899380244) (lf 3162391) (lf 3162391))) (node (node (lf 53328528777241) (lf 113254932512796) (lf 53328528777241) (lf 53328528777241)) (node (lf 8560262142083443769540) (lf 8855446074954330406990) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 892971) (lf 5903597691702104670220) (lf 892971) (lf 892971)) (node (lf 3244369) (lf 999900283083882528) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1155205) (lf 3408255) (lf 882796790993633318) (lf 1155205)) (node (lf 33538393350181) (lf 1035923578652311596) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178595533) (lf 1022435872064864268) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085498367919390896) (lf 990879888481452046) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 13892706443) (lf 1080959577006932014) (lf 108864268189756) (lf 13892706443)) (node (lf 3825524759) (lf 7896125293534955274286) (lf 3825524759) (lf 3825524759)) (node (lf 136904298930391) (lf 1022408385615937568) (lf 136904298930391) (lf 136904298930391)) (node (lf 25502392428) (lf 738671706910261268) (lf 25502392428) (lf 25502392428))) (node (node (lf 10805780631) (lf 1144031962022789206) (lf 10805780631) (lf 10805780631)) (node (lf 6778560579) (lf 1080966172667314234) (lf 6778560579) (lf 6778560579)) (node (lf 13134568226422340206660) (lf 1022435875286089788) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3227943) (lf 120956345892886) (lf 3227943) (lf 3227943))) (node (node (lf 2617548835) (lf 1080959575597105180) (lf 2617548835) (lf 2617548835)) (node (lf 59928820162573) (lf 1008923970986836054) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958059) (lf 81373255860236) (lf 1958059) (lf 1958059)) (node (lf 3359067) (lf 118757993938976) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1187975) (lf 112155286536197) (lf 7231952435987167510576) (lf 1187975)) (node (lf 34637904994319) (lf 112156897542188) (lf 34637904994319) (lf 34637904994319)) (node (lf 8855378520966094717072) (lf 1022435872199081998) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056371) (lf 990888684574605326) (lf 2056371) (lf 2056371))) (node (node (lf 11879456911) (lf 1035930177802911802) (lf 13959299134) (lf 11879456911)) (node (lf 34638710399003) (lf 8486511175887282241582) (lf 34638710399003) (lf 34638710399003)) (node (lf 23220273178) (lf 1022418281489170468) (lf 23220273178) (lf 23220273178)) (node (lf 1720444884563640382) (lf 7969822183543728963604) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10404224881745549475850) (lf 136348368306276) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 127007486189767) (lf 8486430127586663841868) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 1022431477910601798) (lf 1908841) (lf 1908841)) (node (lf 3506485) (lf 90170288537626) (lf 3506485) (lf 3506485))) (node (node (lf 11275640964) (lf 1008918473160097820) (lf 11275640964) (lf 11275640964)) (node (lf 121509793800333) (lf 9298239994716249522262) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389500973) (lf 6936714439023520940044) (lf 8389500973) (lf 8389500973)) (node (lf 3457381) (lf 999895885305741348) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1006739467) (lf 136348502523932) (lf 114361021104176) (lf 1006739467)) (node (lf 1071953480082866318) (lf 1117010363385823276) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 122610110882003) (lf 1022431474555158548) (lf 122610110882003) (lf 122610110882003)) (node (lf 974951) (lf 107761669537806) (lf 974951) (lf 974951))) (node (node (lf 10403111059) (lf 1080976068271767557) (lf 8560262135479863541828) (lf 10403111059)) (node (lf 8389107771) (lf 9372080992216517935150) (lf 8389107771) (lf 8389107771)) (node (lf 17114587351) (lf 936839988602601510) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 7969876226739257507860) (lf 3547567) (lf 3547567))) (node (node (lf 10805797007) (lf 1117024658043895920) (lf 10805797007) (lf 10805797007)) (node (lf 5436416069) (lf 1135019264605716556) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803303) (lf 124809469689944) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293509) (lf 122060555894810) (lf 3293509) (lf 3293509))) (node (node (lf 7046766631) (lf 117654455762972) (lf 7046766631) (lf 7046766631)) (node (lf 12322920480632667160590) (lf 9298276029010826690656) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194343) (lf 990893082486964236) (lf 16175194343) (lf 16175194343)) (node (lf 3539307) (lf 103365099356196) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 990888686185218086) (lf 1204363)) (node (lf 3959791659) (lf 1144040757645852700) (lf 3959791659) (lf 3959791659)) (node (lf 62127843434573) (lf 9372081032898448162936) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488242360368) (lf 127552744914956) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 81000834017453136398098436) (lf 136348368306220) (lf 1044956072177893432) (lf 81000834017453136398098436)) (node (lf 4094107685) (lf 1144052852273938476) (lf 4094107685) (lf 4094107685)) (node (lf 9076798002144061472918) (lf 15234940950) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641107641) (lf 84672327663636) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1253401) (lf 1135020364721520718) (lf 127557308317776) (lf 1253401)) (node (lf 12617908384) (lf 8486466146488078221370) (lf 12617908384) (lf 12617908384)) (node (lf 1013431976714764448) (lf 124806918291512) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326231) (lf 990879889018322966) (lf 3326231) (lf 3326231))) (node (node (lf 1297089471455658008) (lf 126450682658844) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 647243) (lf 1117005965339426894) (lf 647243) (lf 647243)) (node (lf 811083) (lf 78074720927756) (lf 811083) (lf 811083)) (node (lf 3375445) (lf 999902482107170848) (lf 3375445) (lf 3375445)))) (node (node (node (lf 122887) (lf 3539327) (lf 1044926379994890278) (lf 122887)) (node (lf 33538124849165) (lf 927843783054671916) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353743) (lf 9396051980) (lf 132506252353743) (lf 132506252353743)) (node (lf 24831246434) (lf 7674584203072756809742) (lf 24831246434) (lf 24831246434))) (node (node (lf 1140973581) (lf 1135002772669693998) (lf 990910677894496316) (lf 1140973581)) (node (lf 1396180759831953430) (lf 8486430111093989425198) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 136904298930377) (lf 124805307678752) (lf 136904298930377) (lf 136904298930377)) (node (lf 208915598770236) (lf 90169885884436) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 12416393365) (lf 1080987064797626464) (lf 12416393365) (lf 12416393365)) (node (lf 112713432342723) (lf 9150620990736868098106) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 15235252284) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 114359276273686) (lf 3457325) (lf 3457325))) (node (node (lf 12013838499) (lf 918836583665713180) (lf 12013838499) (lf 12013838499)) (node (lf 12249124496039062568972) (lf 9298167937122211463254) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056363) (lf 5903651734897633214476) (lf 2056363) (lf 2056363)) (node (lf 3490139) (lf 127554087092256) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1187973) (lf 117656804573212) (lf 846773491130138672) (lf 1187973)) (node (lf 34637770711055) (lf 1144026463994478636) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134467) (lf 16845488142) (lf 14430134467) (lf 14430134467)) (node (lf 9224480056518695862450) (lf 999900281875922958) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14026940557) (lf 1116994971095728186) (lf 14496235582) (lf 14026940557)) (node (lf 1414163272302936090) (lf 9371954891426951331886) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 16913268957) (lf 1130511269615927332) (lf 16913268957) (lf 16913268957)) (node (lf 1148555360443678942) (lf 846758097967349780) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 18143888236565) (lf 139646433263621) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023044291) (lf 9371873843126332932172) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498665) (lf 15235334214) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473719) (lf 96767358402586) (lf 3473719) (lf 3473719))) (node (node (lf 127004935774371) (lf 1117004865827602460) (lf 127004935774371) (lf 127004935774371)) (node (lf 8117504253868195217548) (lf 9372081014206750490710) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484301) (lf 999889286625263628) (lf 16980484301) (lf 16980484301)) (node (lf 3408231) (lf 7231952429390097743908) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2885804043) (lf 139646903238684) (lf 14765391920) (lf 2885804043)) (node (lf 62125695688749) (lf 1035951066443415596) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804653084887) (lf 1044959918052671508) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712130775) (lf 114358739402766) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 1135019264605519877) (lf 14899773508) (lf 14161240211)) (node (lf 4094009373) (lf 918836585276473402) (lf 4094009373) (lf 4094009373)) (node (lf 53332287299617) (lf 1044959919260631078) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227913) (lf 107762072190996) (lf 3227913) (lf 3227913))) (node (node (lf 14966595727) (lf 1144046255673950320) (lf 14966595727) (lf 14966595727)) (node (lf 7047094345) (lf 9298239989218691383372) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915945) (lf 16846094424) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227975) (lf 6125057710773940551712) (lf 3227975) (lf 3227975))) (node (node (lf 3825606697) (lf 1135024762163740700) (lf 3825606697) (lf 3825606697)) (node (lf 131405666967751) (lf 1135033558256894052) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718439) (lf 999902480764993548) (lf 17114718439) (lf 17114718439)) (node (lf 3441009) (lf 122056797044772) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 90119) (lf 3424627) (lf 108862657576996) (lf 90119)) (node (lf 12416524455) (lf 1117015860944044060) (lf 12416524455) (lf 12416524455)) (node (lf 131406606491847) (lf 1144050653250650212) (lf 131406606491847) (lf 131406606491847)) (node (lf 16040714415) (lf 9395748876) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403045515) (lf 112155286667269) (lf 103366441533496) (lf 10403045515)) (node (lf 11216124826914660876304) (lf 126450683117612) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609976631495) (lf 1022405086409916438) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440164409) (lf 14899331086) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 237589) (lf 1144026463994478599) (lf 999917877820325958) (lf 237589)) (node (lf 16912982202) (lf 9371864826031473524794) (lf 16912982202) (lf 16912982202)) (node (lf 123710025212121) (lf 96763667529776) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244301) (lf 114359142055956) (lf 3244301) (lf 3244301))) (node (node (lf 87971266216078) (lf 1144050653250650119) (lf 87971266216078) (lf 87971266216078)) (node (lf 15638012103) (lf 963883576666538062) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110232232) (lf 2056412) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3457357) (lf 990883188224344096) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597603) (lf 3416479) (lf 7969822193439333613606) (lf 1597603)) (node (lf 11745452171) (lf 1144050653250650140) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192777) (lf 1022401787203895308) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856721) (lf 81373390077966) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1171471) (lf 139647037456428) (lf 120958896029756) (lf 1171471)) (node (lf 169328817668116) (lf 837765194913890350) (lf 169328817668116) (lf 169328817668116)) (node (lf 8120901719) (lf 1022425977399590938) (lf 8120901719) (lf 8120901719)) (node (lf 9187586568371679461560) (lf 7674566191972782178324) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2214797333) (lf 1035945571099918422) (lf 1818844) (lf 2214797333)) (node (lf 13356277955) (lf 1008908577824047162) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 120958627897400) (lf 843875) (lf 843875)) (node (lf 3178785) (lf 7305658333195195957270) (lf 3178785) (lf 3178785))) (node (node (lf 15100813465) (lf 837765192095219740) (lf 15100813465) (lf 15100813465)) (node (lf 13893198019) (lf 9298194954321929224270) (lf 13893198019) (lf 13893198019)) (node (lf 1941731) (lf 6789068428839538032652) (lf 1941731) (lf 1941731)) (node (lf 3408215) (lf 10737926176) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1237127) (lf 2953019399) (lf 114360350015526) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 1080966172666970156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132506252353741) (lf 1022405085873045518) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007219) (lf 747675607630135310) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 918836583665713159) (lf 14899707964) (lf 3288473613)) (node (lf 8120639529) (lf 8265105211006091182126) (lf 8120639529) (lf 8120639529)) (node (lf 1117012018962432152) (lf 124809335013408) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1139548161054703836) (lf 91269397528596) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7969822190145161576596) (lf 1144037459715145824) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1630279) (lf 9372026955618059157562) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 14898978878) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522863) (lf 14899396630) (lf 3522863) (lf 3522863))) (node (node (lf 6778331173) (lf 1035930175722176540) (lf 6778331173) (lf 6778331173)) (node (lf 121509793849485) (lf 1135024762163855446) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389533805) (lf 6936696424625011425292) (lf 8389533805) (lf 8389533805)) (node (lf 3440993) (lf 999890387747520548) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1384593) (lf 126450682527749) (lf 1044931877553029168) (lf 1384593)) (node (lf 97318524510351) (lf 1117005965339246636) (lf 97318524510351) (lf 97318524510351)) (node (lf 22817570836) (lf 1022418280415428628) (lf 22817570836) (lf 22817570836)) (node (lf 8121147495) (lf 103363622961166) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 1144016568389681159) (lf 990900782826569796) (lf 1543675923)) (node (lf 1126003273486450842) (lf 9298194936729743179822) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862871) (lf 1044959919126413348) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195139) (lf 103364025614356) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025421) (lf 1117019160351539302) (lf 33537051025421) (lf 33537051025421)) (node (lf 8486466157489772093574) (lf 9298122895628379537484) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227529) (lf 124809469624400) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473723) (lf 999902481704517658) (lf 3473723) (lf 3473723))) (node (node (lf 1035920284480454790) (lf 113256409186332) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1695823) (lf 8855473106447699329120) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 6789194529629104635916) (lf 7584210991) (lf 7584210991)) (node (lf 3228009) (lf 101166076067876) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 122060555976740) (lf 1204357)) (node (lf 15637749925) (lf 131948912345116) (lf 15637749925) (lf 15637749925)) (node (lf 8191291231262545068174) (lf 9372026979807314968678) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695761) (lf 990906276626694156) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624369291) (lf 123154362794028) (lf 122058139222072) (lf 13624369291)) (node (lf 16174686383) (lf 139646433263660) (lf 16174686383) (lf 16174686383)) (node (lf 122609976533143) (lf 1022425977131155478) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988264353848) (lf 7969669061156398088212) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 10201768068) (lf 1008919575154917454) (lf 127556637229126) (lf 10201768068)) (node (lf 8523341871) (lf 8486430117691059191866) (lf 8523341871) (lf 8523341871)) (node (lf 123710025179297) (lf 124809469362224) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260687) (lf 1044956069761974292) (lf 3260687) (lf 3260687))) (node (node (lf 122056529330318) (lf 95660598984732) (lf 122056529330318) (lf 122056529330318)) (node (lf 14564335817) (lf 9298122896727891165262) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 15571116136) (lf 909421) (lf 909421)) (node (lf 3457359) (lf 96767761055776) (lf 3457359) (lf 3457359)))) (node (node (node (lf 172037) (lf 3539325) (lf 990895283255083046) (lf 172037)) (node (lf 26941055131661) (lf 963865983540641836) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461164236816) (lf 1022418279878557708) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085498367919587536) (lf 990876589946519566) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 96216999387275) (lf 1008901983103090734) (lf 8560172059089269456956) (lf 96216999387275)) (node (lf 4228325415) (lf 9297996778346138517550) (lf 4228325415) (lf 4228325415)) (node (lf 66526963769369) (lf 1044959918455324698) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089211) (lf 87970862596116) (lf 2089211) (lf 2089211))) (node (node (lf 5972959257) (lf 1117010364258517078) (lf 5972959257) (lf 5972959257)) (node (lf 14161600707) (lf 9298167921729048674362) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 15235219512) (lf 1859779) (lf 1859779)) (node (lf 3326241) (lf 101165136543766) (lf 3326241) (lf 3326241))) (node (node (lf 15100813465) (lf 1008901980485435420) (lf 15100813465) (lf 15100813465)) (node (lf 44535388921869) (lf 9298276019115222040654) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958115) (lf 7674512144379207122956) (lf 1958115) (lf 1958115)) (node (lf 3178841) (lf 990906277968871456) (lf 3178841) (lf 3178841)))) (node (node (node (lf 598033) (lf 102258473926661) (lf 14899527718) (lf 598033)) (node (lf 26941189349391) (lf 927853678659469356) (lf 26941189349391) (lf 26941189349391)) (node (lf 132506252353681) (lf 1022425976594284558) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023603) (lf 8560036925811680657422) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 102263507681338) (lf 120959567183934) (lf 5436219409)) (node (lf 136351858360472) (lf 9298122879135705120814) (lf 136351858360472) (lf 136351858360472)) (node (lf 2834458) (lf 16845635616) (lf 2834458) (lf 2834458)) (node (lf 2089087) (lf 96766955749396) (lf 2089087) (lf 2089087))) (node (node (lf 3959660571) (lf 131950321729636) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821732469624815622) (lf 7896134317226884448332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 1044959921273897028) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375413) (lf 999887088541499418) (lf 3375413) (lf 3375413))) (node (node (lf 92370051022980) (lf 1144016568389681180) (lf 92370051022980) (lf 92370051022980)) (node (lf 130306960662733) (lf 9298194958719975735382) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315693645) (lf 87970325725196) (lf 7315693645) (lf 7315693645)) (node (lf 3375461) (lf 7231916400593078714404) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646761) (lf 131950455947292) (lf 107763951239216) (lf 1646761)) (node (lf 792729753094504590) (lf 117654455762988) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1540295949653041222) (lf 124804502372372) (lf 1540295949653041222) (lf 1540295949653041222)) (node (lf 8523800663) (lf 7674728318260832927758) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 112156897542149) (lf 999913479639531588) (lf 10403094675)) (node (lf 1548349) (lf 9372026949020989390894) (lf 1548349) (lf 1548349)) (node (lf 17114603743) (lf 1022418281623388198) (lf 17114603743) (lf 17114603743)) (node (lf 3416479) (lf 1044916484390240276) (lf 3416479) (lf 3416479))) (node (node (lf 33537050976269) (lf 1144040758115811430) (lf 33537050976269) (lf 33537050976269)) (node (lf 5436416071) (lf 9371954907919625748556) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642313) (lf 16846028880) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 990906277566218266) (lf 3547567) (lf 3547567))) (node (node (lf 2751782949) (lf 1135020364117164060) (lf 2751782949) (lf 2751782949)) (node (lf 100949364581849158054887438) (lf 9150666047623862812768) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735119) (lf 96766418878476) (lf 8523735119) (lf 8523735119)) (node (lf 3441003) (lf 990895283120865316) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 127554355527716) (lf 1204359)) (node (lf 8560118009301034123428) (lf 1080990361923141660) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8781650092016033906830) (lf 9298276037806919712880) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510992432) (lf 122060555780108) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 42334217805837) (lf 126452897726508) (lf 114361557975096) (lf 42334217805837)) (node (lf 12550824099) (lf 1117024657037197356) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 124809469149206) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775325369) (lf 6936669407425293664276) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14429659287) (lf 1080977169192976462) (lf 122060556337232) (lf 14429659287)) (node (lf 12416589985) (lf 9371873833230728282170) (lf 12416589985) (lf 12416589985)) (node (lf 123709890896033) (lf 846777891659677752) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211543) (lf 127553281785876) (lf 3211543) (lf 3211543))) (node (node (lf 53328528777233) (lf 117653515894812) (lf 53328528777233) (lf 53328528777233)) (node (lf 1663051) (lf 9150593980134220103758) (lf 1663051) (lf 1663051)) (node (lf 909411) (lf 6493893502061884063756) (lf 909411) (lf 909411)) (node (lf 3260753) (lf 101165807632416) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1220741) (lf 3441023) (lf 891803990382592038) (lf 1220741)) (node (lf 26941055082509) (lf 1135002771930857516) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858316945) (lf 122055186735116) (lf 114912858316945) (lf 114912858316945)) (node (lf 1085498367650955440) (lf 87970459942926) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 13892968591) (lf 1116988374025961518) (lf 990906279847919676) (lf 13892968591)) (node (lf 4228177943) (lf 8265060175009817395246) (lf 4228177943) (lf 4228177943)) (node (lf 123709622509721) (lf 1022413883174158368) (lf 123709622509721) (lf 123709622509721)) (node (lf 208915598770236) (lf 7231862348601457147924) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 12416393367) (lf 1144031962157006934) (lf 12416393367) (lf 12416393367)) (node (lf 5167980613) (lf 1135009369001066554) (lf 5167980613) (lf 5167980613)) (node (lf 13134568226422340206628) (lf 120958896332860) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3309863) (lf 10066837526) (lf 3309863) (lf 3309863))) (node (node (lf 10699552938607316860963) (lf 1116988373152940060) (lf 10699552938607316860963) (lf 10699552938607316860963)) (node (lf 59928551661581) (lf 8486511197877514797142) (lf 59928551661581) (lf 59928551661581)) (node (lf 1859787) (lf 5682272791614206427148) (lf 1859787) (lf 1859787)) (node (lf 3391835) (lf 122060555943968) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1253511) (lf 112159112134684) (lf 999900284157624368) (lf 1253511)) (node (lf 34637770743847) (lf 1035940071326973996) (lf 34637770743847) (lf 34637770743847)) (node (lf 8855446076609906966672) (lf 124809334865934) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1859795) (lf 999895883829346318) (lf 1859795) (lf 1859795))) (node (node (lf 14026940559) (lf 1035930177937129530) (lf 120960775290942) (lf 14026940559)) (node (lf 1414164371881812010) (lf 8855446057362144362542) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 139103322218701) (lf 1022420480512458788) (lf 139103322218701) (lf 139103322218701)) (node (lf 210015244697662) (lf 990893083023835156) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 12550627475) (lf 136347495727111) (lf 12550627475) (lf 12550627475)) (node (lf 127008023060679) (lf 8855365009061525962828) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243941) (lf 1022435875957178438) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522869) (lf 990883187821690906) (lf 3522869) (lf 3522869))) (node (node (lf 1368103) (lf 112156897542172) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 9372026971011221946454) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315497005) (lf 7231862344203410636812) (lf 7315497005) (lf 7315497005)) (node (lf 3506533) (lf 8560081973902582349860) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1812045835) (lf 138547391594524) (lf 118759067680816) (lf 1812045835)) (node (lf 1071953480082833550) (lf 1135024762163740716) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 119311441748167) (lf 1022435872601735188) (lf 119311441748167) (lf 119311441748167)) (node (lf 974935) (lf 990900779202691086) (lf 974935) (lf 974935))) (node (node (lf 12013723795) (lf 1080976069681348684) (lf 118760409858116) (lf 12013723795)) (node (lf 33539064438813) (lf 7600977394952135344186) (lf 33539064438813) (lf 33539064438813)) (node (lf 17114587343) (lf 1022431475763118118) (lf 17114587343) (lf 17114587343)) (node (lf 3383707) (lf 990899680093700116) (lf 3383707) (lf 3383707))) (node (node (lf 14966595739) (lf 1135039055815114757) (lf 14966595739) (lf 14966595739)) (node (lf 5973286981) (lf 1144026463994675276) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404873) (lf 1044959922616074328) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342661) (lf 14765211674) (lf 3342661) (lf 3342661))) (node (node (lf 3288670245) (lf 1035945568885194780) (lf 3288670245) (lf 3288670245)) (node (lf 114912858300615) (lf 9372063005305799114848) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114734831) (lf 101164465455116) (lf 17114734831) (lf 17114734831)) (node (lf 3285391) (lf 882795691482005540) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 999895885439959078) (lf 1335435)) (node (lf 3959808043) (lf 1117024657037197340) (lf 3959808043) (lf 3959808043)) (node (lf 62127843434569) (lf 1022395190134030348) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312604388730732592) (lf 7674512145478718750734) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 79174300680324) (lf 138547391594540) (lf 14765457464) (lf 79174300680324)) (node (lf 4094107669) (lf 7527109347266800336942) (lf 4094107669) (lf 4094107669)) (node (lf 9076798001593970114710) (lf 16845553686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136904835801273) (lf 6789122476433113088020) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1677910037) (lf 1144027563976278094) (lf 14765719640) (lf 1677910037)) (node (lf 12349472928) (lf 8855401027962940342330) (lf 12349472928) (lf 12349472928)) (node (lf 1013431976714698912) (lf 1022424879901212728) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162395) (lf 87970996813846) (lf 3162395) (lf 3162395))) (node (node (lf 1297089471455658000) (lf 131948911886364) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 614411) (lf 1135020364117344334) (lf 614411) (lf 614411)) (node (lf 811051) (lf 5682263784414951669772) (lf 811051) (lf 811051)) (node (lf 3391829) (lf 103364830920736) (lf 3391829) (lf 3391829)))) (node (node (node (lf 188423) (lf 138547525812229) (lf 11140579366) (lf 188423)) (node (lf 90671650296583557193433100) (lf 963872580610506796) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 123709085573265) (lf 15234859020) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023669) (lf 990882087504740366) (lf 2023669) (lf 2023669))) (node (node (lf 2214731791) (lf 1144009971790233646) (lf 118759872987196) (lf 2214731791)) (node (lf 1515577) (lf 8855364992568851546158) (lf 1515577) (lf 1515577)) (node (lf 136904298930329) (lf 1022424878290599968) (lf 136904298930329) (lf 136904298930329)) (node (lf 139104664527069) (lf 6494001592850987663380) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14563877013) (lf 1117015861816655968) (lf 14563877013) (lf 14563877013)) (node (lf 918844288368394372) (lf 9298194943326812946490) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273252903) (lf 16845865020) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506477) (lf 990910675344359446) (lf 3506477) (lf 3506477))) (node (node (lf 11476983971) (lf 927843783054671900) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301387) (lf 9371954913417183887446) (lf 121510062301387) (lf 121510062301387)) (node (lf 1663147) (lf 6936669403027247153164) (lf 1663147) (lf 1663147)) (node (lf 3539291) (lf 6789149506826970382372) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1253509) (lf 123154228576284) (lf 999902483180912688) (lf 1253509)) (node (lf 91277957943850287122169894) (lf 963883575726948396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 1022401787740766228) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 8560117990604973473806) (lf 16980582645) (lf 16980582645))) (node (node (lf 11879587985) (lf 1135009369605242938) (lf 1802302) (lf 11879587985)) (node (lf 1414164371814563866) (lf 1116988373153382446) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 138553499295948) (lf 936838889090973732) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204511772910) (lf 7231970434992514236436) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 18143888236557) (lf 139646903238756) (lf 18143888236557) (lf 18143888236557)) (node (lf 127008023109831) (lf 8265105227498765598796) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 16845946950) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522871) (lf 990893083426488346) (lf 3522871) (lf 3522871))) (node (node (lf 127005338443943) (lf 1135019264605519900) (lf 127005338443943) (lf 127005338443943)) (node (lf 8707800064226900869260) (lf 1035951066443448416) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 90169349013516) (lf 1957999) (lf 1957999)) (node (lf 3424615) (lf 7969822192339821985828) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9597722763) (lf 139647037456412) (lf 14899609648) (lf 9597722763)) (node (lf 62125695672361) (lf 1080987063388209196) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881943) (lf 9932922900) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783975) (lf 999917874062229518) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 1135019265209892940) (lf 127556503011396) (lf 7748434236364146507923)) (node (lf 8389107757) (lf 8486421110491804434490) (lf 8389107757) (lf 8389107757)) (node (lf 193520556769360) (lf 15235072038) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260681) (lf 999907978860085268) (lf 3260681) (lf 3260681))) (node (node (lf 10403111055) (lf 1135043453861691397) (lf 10403111055) (lf 10403111055)) (node (lf 7047159881) (lf 9372026965513663807564) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803273) (lf 14899970147) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260743) (lf 738678303980027936) (lf 3260743) (lf 3260743))) (node (node (lf 7046832169) (lf 1144031961552699420) (lf 7046832169) (lf 7046832169)) (node (lf 114912858267791) (lf 1144040757645852772) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 103363488743436) (lf 16040911055) (lf 16040911055)) (node (lf 3457393) (lf 1044925280483262500) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 548875) (lf 3473779) (lf 114360215797796) (lf 548875)) (node (lf 15637749927) (lf 1135030259721961500) (lf 15637749927) (lf 15637749927)) (node (lf 122609439662223) (lf 1144052852273938532) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372026984762097385646) (lf 8560172032700990390284) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11476787339) (lf 112159112134700) (lf 882806686598283320) (lf 11476787339)) (node (lf 11879702697) (lf 131948912345132) (lf 11879702697) (lf 11879702697)) (node (lf 122609976631447) (lf 1022407285433204758) (lf 122609976631447) (lf 122609976631447)) (node (lf 66527500640313) (lf 127552879132686) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83572884127876) (lf 1144026464598868044) (lf 118760544075846) (lf 83572884127876)) (node (lf 4228341807) (lf 7896134307331279798330) (lf 4228341807) (lf 4228341807)) (node (lf 123710025212113) (lf 936845486160740400) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162383) (lf 8560262109091584475156) (lf 3162383) (lf 3162383))) (node (node (lf 999887088542466190) (lf 1144052852273938437) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14027399365) (lf 8486466157483194499150) (lf 14027399365) (lf 14027399365)) (node (lf 1117020816129196200) (lf 1818723) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3490125) (lf 91270202834976) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 8560118003799113007142) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 1144052852273938460) (lf 12550758563) (lf 12550758563)) (node (lf 101553310987325458780586000) (lf 1022405085738827788) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057856689) (lf 6051207674188580175886) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9961448974183116652550) (lf 918829990421299246) (lf 122058407657532) (lf 9961448974183116652550)) (node (lf 169328549068820) (lf 8486340039101441851438) (lf 169328549068820) (lf 169328549068820)) (node (lf 66526963769431) (lf 1022431474957811738) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531562716496056) (lf 7969714097152671875092) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3825410069) (lf 1080981567239487574) (lf 15571058792) (lf 3825410069)) (node (lf 13624713411) (lf 8486511182484352008250) (lf 13624713411) (lf 13624713411)) (node (lf 811075) (lf 124809335210040) (lf 811075) (lf 811075)) (node (lf 3211553) (lf 990883187553255446) (lf 3211553) (lf 3211553))) (node (node (lf 1319057) (lf 918829986595848220) (lf 1319057) (lf 1319057)) (node (lf 13893197963) (lf 9150666037728258162766) (lf 13893197963) (lf 13893197963)) (node (lf 2056429) (lf 6936642381429482881036) (lf 2056429) (lf 2056429)) (node (lf 3424599) (lf 107762877497376) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1368199) (lf 9060057116) (lf 118758396592166) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 1116994970222805036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123709085556881) (lf 1022408384407977998) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056439) (lf 7674593210272011567118) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 927843786745823290) (lf 127555966140476) (lf 5435957261)) (node (lf 8120639513) (lf 8486466139891008454702) (lf 8120639513) (lf 8120639513)) (node (lf 9150593986187843141784) (lf 1044959918857977888) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1139548161054703804) (lf 7674638249566820237332) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1269787) (lf 126450683117573) (lf 1269787) (lf 1269787)) (node (lf 56630687948871) (lf 9298276008120105762874) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 1859646) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178801) (lf 127553416003606) (lf 3178801) (lf 3178801))) (node (node (lf 6778363941) (lf 1080966172666970140) (lf 6778363941) (lf 6778363941)) (node (lf 121510062301381) (lf 1144031961552814166) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194637) (lf 720652910354235404) (lf 7584194637) (lf 7584194637)) (node (lf 3473761) (lf 91270471270436) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1646737) (lf 126452763508764) (lf 11811668016) (lf 1646737)) (node (lf 97318524477583) (lf 1135020364117164076) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 846758100450377748) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 120955809021966) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 1144016568994218042) (lf 999907982081310788) (lf 1812111379)) (node (lf 1126003273486385306) (lf 9371981913024715604014) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15101321431) (lf 11006664740) (lf 15101321431) (lf 15101321431)) (node (lf 3227907) (lf 882786895388983316) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 1135033558256893957) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466157489704943750) (lf 9371909871923351961676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454227497) (lf 1044959922079203408) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506491) (lf 103364428267546) (lf 3506491) (lf 3506491))) (node (node (lf 1035923583082487942) (lf 1035941170838618140) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535523106831) (lf 9150621011627589025888) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 7231916387398939181068) (lf 8523735143) (lf 8523735143)) (node (lf 3309929) (lf 846766894060372004) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1044956070835716132) (lf 1335429)) (node (lf 12416589993) (lf 136347495727132) (lf 12416589993) (lf 12416589993)) (node (lf 8781587041621250719886) (lf 9298276032309361573990) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129722499121) (lf 999913475881435148) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7453250302387237781643) (lf 8926298156) (lf 1044936275599540280) (lf 7453250302387237781643)) (node (lf 16174686377) (lf 1080990361923141676) (lf 16174686377) (lf 16174686377)) (node (lf 135804653068439) (lf 1022431474689376278) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543862660726840) (lf 990874391325884436) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1237015) (lf 1008919572671741959) (lf 999917878491414608) (lf 1237015)) (node (lf 12685090993) (lf 8855364999165921312826) (lf 12685090993) (lf 12685090993)) (node (lf 123710025113761) (lf 11811971120) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293455) (lf 14765162516) (lf 3293455) (lf 3293455))) (node (node (lf 122056126677134) (lf 102258474057756) (lf 122056126677134) (lf 122056126677134)) (node (lf 15638077641) (lf 9371909873022863589454) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 16846225512) (lf 893027) (lf 893027)) (node (lf 3490127) (lf 7969822190140798730272) (lf 3490127) (lf 3490127)))) (node (node (node (lf 303109) (lf 3359103) (lf 999902482509824038) (lf 303109)) (node (lf 24741897609229) (lf 1008901980485435436) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858317001) (lf 1022425976460066828) (lf 114912858317001) (lf 114912858317001)) (node (lf 1085498367919587504) (lf 6493974567954688507918) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11745239183) (lf 95666437914670) (lf 107764756545596) (lf 11745239183)) (node (lf 4228325399) (lf 9371783754641110941742) (lf 4228325399) (lf 4228325399)) (node (lf 103972048137830297584074776) (lf 15234973722) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056379) (lf 6125057704176870785044) (lf 2056379) (lf 2056379))) (node (node (lf 5973155865) (lf 1117010363385823239) (lf 5973155865) (lf 5973155865)) (node (lf 8338874188302428700867) (lf 9371954898024021098554) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859747) (lf 16845832248) (lf 1859747) (lf 1859747)) (node (lf 3359011) (lf 990895282181341206) (lf 3359011) (lf 3359011))) (node (node (lf 15100813457) (lf 95664222879772) (lf 15100813457) (lf 15100813457)) (node (lf 42336231399437) (lf 9372062995410194464846) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056431) (lf 990873291277369356) (lf 2056431) (lf 2056431)) (node (lf 3227993) (lf 999913477223612448) (lf 3227993) (lf 3227993)))) (node (node (node (lf 79791760605869320014184452) (lf 102263507337244) (lf 127554489745446) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 963882476215304236) (lf 34637904994343) (lf 34637904994343)) (node (lf 8855446076609906966728) (lf 936826794463068174) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056419) (lf 91268994875406) (lf 2056419) (lf 2056419))) (node (node (lf 9731956877) (lf 102261292744711) (lf 13288128574) (lf 9731956877)) (node (lf 1531963) (lf 9371909855430677545006) (lf 1531963) (lf 1531963)) (node (lf 23220273178) (lf 1022408385884373028) (lf 23220273178) (lf 23220273178)) (node (lf 69826975227967) (lf 6936804515414115024916) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3959644179) (lf 131950455947364) (lf 3959644179) (lf 3959644179)) (node (lf 127007083520195) (lf 8265069198701746569292) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076843046387410583718) (lf 15235317828) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424565) (lf 87971265249306) (lf 3424565) (lf 3424565))) (node (node (lf 92370051022980) (lf 927853678659469340) (lf 92370051022980) (lf 92370051022980)) (node (lf 121510062301325) (lf 9371981935014948159574) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 6125057699778824273932) (lf 7315693613) (lf 7315693613)) (node (lf 3391845) (lf 7674638258362913259556) (lf 3391845) (lf 3391845)))) (node (node (node (lf 7379454317793767374980) (lf 136348368306204) (lf 108863462883376) (lf 7379454317793767374980)) (node (lf 1071953480082866342) (lf 1035945568885194796) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1540295949653041174) (lf 1130511268542185492) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 1040503) (lf 999906878945787918) (lf 1040503) (lf 1040503))) (node (node (lf 12013707411) (lf 112159112331340) (lf 8560226106682844512324) (lf 12013707411)) (node (lf 4094124077) (lf 9298276001523035996206) (lf 4094124077) (lf 4094124077)) (node (lf 140202699579599) (lf 1022424878693253158) (lf 140202699579599) (lf 140202699579599)) (node (lf 3449251) (lf 9932619796) (lf 3449251) (lf 3449251))) (node (node (lf 10478020865789331144716) (lf 1144040758250029158) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5973286983) (lf 1080976068271964236) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642281) (lf 120960775381080) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 114359544709146) (lf 3178821) (lf 3178821))) (node (node (lf 3288670247) (lf 1144027563506122780) (lf 3288670247) (lf 3288670247)) (node (lf 12322920481182758551566) (lf 9298240000213807661152) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735087) (lf 7231952416195958210572) (lf 8523735087) (lf 8523735087)) (node (lf 3457387) (lf 999902482375606308) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 6789194543922755797030) (lf 1335431)) (node (lf 1400875) (lf 1117019159478976540) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 9372063014101892137072) (lf 1712209) (lf 1712209)) (node (lf 111225344864161882050265136) (lf 14765096972) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 80999653353768227677749252) (lf 131950321729580) (lf 118759604551736) (lf 80999653353768227677749252)) (node (lf 12550824083) (lf 1144046255204073516) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 138003608682518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238745) (lf 990876590349172756) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429642899) (lf 1117005966212005966) (lf 14765654096) (lf 14429642899)) (node (lf 12617973936) (lf 8265105217603160948794) (lf 12617973936) (lf 12617973936)) (node (lf 123709622460577) (lf 1022420481854636088) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227927) (lf 6789122477532624715798) (lf 3227927) (lf 3227927))) (node (node (lf 1297054836503805968) (lf 123151745122332) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 5302231115) (lf 9298167932724164952142) (lf 5302231115) (lf 5302231115)) (node (lf 909387) (lf 7674485122781442850828) (lf 909387) (lf 909387)) (node (lf 3293521) (lf 846764695037116448) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1351813) (lf 3473791) (lf 972868784883220518) (lf 1351813)) (node (lf 33538393350157) (lf 1144009971319816236) (lf 33538393350157) (lf 33538393350157)) (node (lf 123709085573321) (lf 124809469067276) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085497268139327664) (lf 6125057700878335901710) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7600842263877932630150) (lf 1135002771930857477) (lf 999913479102660668) (lf 7600842263877932630150)) (node (lf 7986470951) (lf 9298077843139431333934) (lf 7986470951) (lf 7986470951)) (node (lf 136903762043081) (lf 1022418281220735008) (lf 136903762043081) (lf 136903762043081)) (node (lf 25502392380) (lf 7969732111551181389844) (lf 25502392380) (lf 25502392380))) (node (node (lf 14563877015) (lf 123154362826848) (lf 14563877015) (lf 14563877015)) (node (lf 6778626117) (lf 1144016568390025274) (lf 6778626117) (lf 6778626117)) (node (lf 107598382910851810972958756) (lf 124809335242812) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3375405) (lf 7969885235038023893014) (lf 3375405) (lf 3375405))) (node (node (lf 11208532131) (lf 1135002771930857500) (lf 11208532131) (lf 11208532131)) (node (lf 12249124497688531386436) (lf 8855446079352376918102) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859755) (lf 990874390789013516) (lf 1859755) (lf 1859755)) (node (lf 3440987) (lf 14765260832) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384583) (lf 113258757996572) (lf 8560118009296671146032) (lf 1384583)) (node (lf 25841409253391) (lf 1080976068271767596) (lf 25841409253391) (lf 25841409253391)) (node (lf 8855446076609906933904) (lf 1044959917650018318) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1859763) (lf 8560081961807954444302) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 1080966174076698682) (lf 122060286918718) (lf 10805715085)) (node (lf 1414164371881811994) (lf 9150593962542034059310) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 138553499295948) (lf 1130506871569350692) (lf 138553499295948) (lf 138553499295948)) (node (lf 210015244632126) (lf 999900282278576148) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 12550627467) (lf 138547391594596) (lf 12550627467) (lf 12550627467)) (node (lf 118211393151171) (lf 9150512914241415659596) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755045) (lf 124809469542470) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408183) (lf 91269800181786) (lf 3408183) (lf 3408183))) (node (node (lf 6912598055) (lf 1035940071326973980) (lf 6912598055) (lf 6912598055)) (node (lf 130306960629901) (lf 9298276023513268551766) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980517101) (lf 7674584201973245181964) (lf 16980517101) (lf 16980517101)) (node (lf 3539301) (lf 96768029491236) (lf 3539301) (lf 3539301)))) (node (node (node (lf 5033271307) (lf 138547525812252) (lf 122060556075056) (lf 5033271307)) (node (lf 1071952929991475342) (lf 1144031961552699436) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441748119) (lf 120956211978260) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114800375) (lf 108861181181966) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161207443) (lf 1117004865827602437) (lf 122060556238916) (lf 14161207443)) (node (lf 68723570860077) (lf 7896125300132025040954) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144037465621446862) (lf 1022435873809694758) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3178761) (lf 999906879348441108) (lf 3178761) (lf 3178761))) (node (node (lf 10805764239) (lf 1135039056419192944) (lf 10805764239) (lf 10805764239)) (node (lf 7047028805) (lf 9371981929517390020684) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404841) (lf 14496325720) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162439) (lf 14899429402) (lf 3162439) (lf 3162439))) (node (node (lf 3825541157) (lf 1080981565829988380) (lf 3825541157) (lf 3825541157)) (node (lf 122609573945547) (lf 9372081019704308629600) (lf 122609573945547) (lf 122609573945547)) (node (lf 16175194319) (lf 846753699920838668) (lf 16175194319) (lf 16175194319)) (node (lf 3375473) (lf 936838887815757860) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 8560081975002093977638) (lf 1597579)) (node (lf 3959775243) (lf 1135039055815114780) (lf 3959775243) (lf 3959775243)) (node (lf 62128917192783) (lf 666609717308719116) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074449) (lf 990873291411587086) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 918813498284261508) (lf 139646432804869) (lf 1044957171689521208) (lf 918813498284261508)) (node (lf 3825508373) (lf 7600896323561772761134) (lf 3825508373) (lf 3825508373)) (node (lf 1777753) (lf 1022405086678351898) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933528) (lf 6936696429023057936404) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214797335) (lf 1144027564110495822) (lf 14899937368) (lf 2214797335)) (node (lf 103366442483872) (lf 9150548933142830039098) (lf 103366442483872) (lf 103366442483872)) (node (lf 1013431976446263456) (lf 1022425979412856888) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277083) (lf 6125057705276382412822) (lf 3277083) (lf 3277083))) (node (node (lf 1297089471455625232) (lf 136347495268380) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13893214411) (lf 1144027563506303054) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 5903624713299868942348) (lf 614443) (lf 614443)) (node (lf 3424597) (lf 882793492458749984) (lf 3424597) (lf 3424597)))) (node (node (node (lf 319495) (lf 138547391594503) (lf 8560172046994641551398) (lf 319495)) (node (lf 90673421238059478307651620) (lf 1008908577555300396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132505178595473) (lf 16845471756) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056437) (lf 999889286759481358) (lf 2056437) (lf 2056437))) (node (node (lf 3288473615) (lf 1144009971924451374) (lf 122060556173372) (lf 3288473615)) (node (lf 466985) (lf 9150512897748741242926) (lf 466985) (lf 466985)) (node (lf 1117015867454570696) (lf 1022425977802244128) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104664527037) (lf 747678906165018644) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12416458905) (lf 1117015860944044039) (lf 12416458905) (lf 12416458905)) (node (lf 109964384813188) (lf 9371981919621785370682) (lf 109964384813188) (lf 109964384813188)) (node (lf 108203214782563847118798918) (lf 107758783856702) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522861) (lf 118757322850326) (lf 3522861) (lf 3522861))) (node (node (lf 12013854883) (lf 963872580610506780) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 1035945568885309526) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023323630321834) (lf 990876589812301836) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3318163) (lf 6936723459416915230756) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1384581) (lf 123154362794012) (lf 103365904662576) (lf 1384581)) (node (lf 91277957880799342247591950) (lf 1008919572671741996) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5973254165) (lf 1022405086275698708) (lf 5973254165) (lf 5973254165)) (node (lf 16913465589) (lf 101164599672846) (lf 16913465589) (lf 16913465589))) (node (node (lf 14027071633) (lf 1135009369739460666) (lf 1818686) (lf 14027071633)) (node (lf 103916399648923) (lf 1135002771931299886) (lf 103916399648923) (lf 103916399648923)) (node (lf 16913244364) (lf 1022431475628900388) (lf 16913244364) (lf 16913244364)) (node (lf 140204511772894) (lf 7969840197942238478356) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 33537319477275) (lf 139647037456484) (lf 33537319477275) (lf 33537319477275)) (node (lf 7896134315035445444742) (lf 8486466156383682871372) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243913) (lf 1022435876628267088) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359035) (lf 101165404979226) (lf 3359035) (lf 3359035))) (node (node (lf 127005338427555) (lf 1144026463994478620) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854109071898132620) (lf 1080987063388242016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211047) (lf 747674508118507532) (lf 7584211047) (lf 7584211047)) (node (lf 3457383) (lf 990893084097576996) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10403029131) (lf 95666437472300) (lf 127555160834096) (lf 10403029131)) (node (lf 62125695672337) (lf 1117015860944044076) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804250415303) (lf 15234924564) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783959) (lf 118756785979406) (lf 17114783959) (lf 17114783959))) (node (node (lf 1946329107) (lf 1135019264605519879) (lf 8560226107782356140102) (lf 1946329107)) (node (lf 8389107741) (lf 8855355991966666555450) (lf 8389107741) (lf 8389107741)) (node (lf 193520556769312) (lf 16845684774) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293449) (lf 108861583835156) (lf 3293449) (lf 3293449))) (node (node (lf 14966546583) (lf 1135043454465704056) (lf 14966546583) (lf 14966546583)) (node (lf 13490512069) (lf 9372062994310682837068) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803241) (lf 127558584336488) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342663) (lf 999889287967440928) (lf 3342663) (lf 3342663))) (node (node (lf 7046897705) (lf 123152013983772) (lf 7046897705) (lf 7046897705)) (node (lf 131406606508239) (lf 1117024657037197412) (lf 131406606508239) (lf 131406606508239)) (node (lf 16040911023) (lf 882782497342472204) (lf 16040911023) (lf 16040911023)) (node (lf 3482023) (lf 11006361636) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 999917875538624548) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 1144037459110920220) (lf 11879653541) (lf 11879653541)) (node (lf 131405532684431) (lf 9150666050922397696102) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 107761535320076) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 113258623778860) (lf 972878680487870520) (lf 13624270987)) (node (lf 132503030849705) (lf 136347495727148) (lf 132503030849705) (lf 132503030849705)) (node (lf 118211661586583) (lf 1022408384944848918) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693419988264484952) (lf 5903633724897170210836) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 83572884127876) (lf 963883579015348302) (lf 14765572166) (lf 83572884127876)) (node (lf 8523341883) (lf 8265069188806141919290) (lf 8523341883) (lf 8523341883)) (node (lf 123710025212065) (lf 1022431476434206768) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211535) (lf 118757188632596) (lf 3211535) (lf 3211535))) (node (node (lf 122056529363094) (lf 1144052852743716988) (lf 122056529363094) (lf 122056529363094)) (node (lf 14564270277) (lf 8855401038958056620110) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579047833768) (lf 1859806) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408207) (lf 7674638256163890004000) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1089541) (lf 3473789) (lf 101166210285606) (lf 1089541)) (node (lf 12550758539) (lf 837765192095219756) (lf 12550758539) (lf 12550758539)) (node (lf 101553901283135817486237712) (lf 1022407284762116108) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057660081) (lf 7305586271203111387150) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9961593089371192508422) (lf 927837189676056622) (lf 1044938474622795836) (lf 9961593089371192508422)) (node (lf 169328817504276) (lf 8855274920576303972398) (lf 169328817504276) (lf 169328817504276)) (node (lf 53332287348761) (lf 1022435873004388378) (lf 53332287348761) (lf 53332287348761)) (node (lf 1121530463204868280) (lf 990879888884105236) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 5972893717) (lf 1080981567373705302) (lf 15571075176) (lf 5972893717)) (node (lf 14161584323) (lf 8855446063959214129210) (lf 14161584323) (lf 14161584323)) (node (lf 811043) (lf 138003608961080) (lf 811043) (lf 811043)) (node (lf 3244321) (lf 91269531746326) (lf 3244321) (lf 3244321))) (node (node (lf 15100813457) (lf 927837185984806940) (lf 15100813457) (lf 15100813457)) (node (lf 927853687049044106) (lf 9298239990318203011150) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941707) (lf 666609714825691148) (lf 1941707) (lf 1941707)) (node (lf 3473751) (lf 7674737335355692335136) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1630343) (lf 95666437472284) (lf 122060555993126) (lf 1630343)) (node (lf 1433647) (lf 1135009369000722476) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 1022413881966198798) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 990883187016384526) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 963872583764852794) (lf 972885277557686334) (lf 3288604689)) (node (lf 16711622825) (lf 8855401021365870575662) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454455960) (lf 10738229280) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1139548161054572732) (lf 990888684977258516) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1946378259) (lf 126452763508836) (lf 1946378259) (lf 1946378259)) (node (lf 98530627489893313900199942) (lf 9372062984415078187066) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 1022431477776384068) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260721) (lf 6936696432321592819738) (lf 3260721) (lf 3260721))) (node (node (lf 88255274378863047984037892) (lf 1116994970222805020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323589) (lf 8855473100950141190230) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194605) (lf 7674566187574735667212) (lf 7584194605) (lf 7584194605)) (node (lf 3490145) (lf 6789194542823244169252) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1384601) (lf 126452897726492) (lf 7674728336952530599984) (lf 1384601)) (node (lf 131403519221903) (lf 1144027563506122796) (lf 131403519221903) (lf 131403519221903)) (node (lf 48934106488855) (lf 1022420479438716948) (lf 48934106488855) (lf 48934106488855)) (node (lf 991351) (lf 1044913185855356942) (lf 991351) (lf 991351))) (node (node (lf 1812127763) (lf 927853682350473292) (lf 8560181070686570725444) (lf 1812127763)) (node (lf 9224218816401005428890) (lf 9150666020136072118318) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202833862863) (lf 15235055652) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260675) (lf 120956211675156) (lf 3260675) (lf 3260675))) (node (node (lf 33537319477269) (lf 1135033558861054054) (lf 33537319477269) (lf 33537319477269)) (node (lf 1646665) (lf 1008918473428697164) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 13959454800) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522875) (lf 120956614328346) (lf 3522875) (lf 3522875))) (node (node (lf 1035923583015338118) (lf 1080977167783411740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 43435743043599) (lf 9298194964217533874272) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927759) (lf 7674638245168773726220) (lf 7449927759) (lf 7449927759)) (node (lf 3359083) (lf 7231970443788607258660) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 14765293604) (lf 1597573)) (node (lf 15637815465) (lf 138546787418140) (lf 15637815465) (lf 15637815465)) (node (lf 8781650092566125297806) (lf 9372063008604333998182) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129454063665) (lf 114358605185036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 24740957888523) (lf 126450682658821) (lf 12348538936) (lf 24740957888523)) (node (lf 16174686353) (lf 1135033558256893996) (lf 16174686353) (lf 16174686353)) (node (lf 135804116066455) (lf 1022435872735952918) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775456473) (lf 82473304375316) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10256777027746147745798) (lf 1008919575289135182) (lf 8560262142076933308496) (lf 10256777027746147745798)) (node (lf 12685090977) (lf 9150512904345811009594) (lf 12685090977) (lf 12685090977)) (node (lf 123709890961617) (lf 15235153968) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326223) (lf 1044957169273602068) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 112155286667292) (lf 1318945) (lf 1318945)) (node (lf 15638143177) (lf 1008919572940324942) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 5534662810227242549260) (lf 893003) (lf 893003)) (node (lf 3178833) (lf 990893083829141536) (lf 3178833) (lf 3178833)))) (node (node (node (lf 565253) (lf 3383707) (lf 103365233573926) (lf 565253)) (node (lf 33538124898317) (lf 95664222879788) (lf 33538124898317) (lf 33538124898317)) (node (lf 123709085573325) (lf 1022431474018287628) (lf 123709085573325) (lf 123709085573325)) (node (lf 8892402629997261095088) (lf 7674566188674247294990) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 13892722831) (lf 1035923580733145134) (lf 990900782289698876) (lf 13892722831)) (node (lf 7986470969) (lf 7600977388355065577518) (lf 7986470969) (lf 7986470969)) (node (lf 123709622509769) (lf 1022407286104293408) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072701) (lf 6936714443421567451156) (lf 2072701) (lf 2072701))) (node (node (lf 10268893333) (lf 1135024762163740677) (lf 10268893333) (lf 10268893333)) (node (lf 1613893) (lf 1035930175722520634) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 103360737296444) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 103364159832086) (lf 3309861) (lf 3309861))) (node (node (lf 1335331) (lf 1035923578652311580) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 9372081009808703979598) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 999880490532110348) (lf 1958091) (lf 1958091)) (node (lf 3277145) (lf 114359947362336) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1106053) (lf 102263641554972) (lf 6936804530807277813808) (lf 1106053)) (node (lf 26941189316623) (lf 1008918473160097836) (lf 26941189316623) (lf 26941189316623)) (node (lf 8265082710607389065360) (lf 1022431474152505358) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056403) (lf 7674638246268285353998) (lf 2056403) (lf 2056403))) (node (node (lf 10805715087) (lf 102263641899066) (lf 120960238354494) (lf 10805715087)) (node (lf 34638710399019) (lf 1008901980754280494) (lf 34638710399019) (lf 34638710399019)) (node (lf 23220273178) (lf 1022413883442593828) (lf 23220273178) (lf 23220273178)) (node (lf 210015244697710) (lf 7231952420594004721684) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 3959644171) (lf 136347495727109) (lf 3959644171) (lf 3959644171)) (node (lf 118211393167559) (lf 927853680135880780) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 16845930564) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473717) (lf 6125057707475405668378) (lf 3473717) (lf 3473717))) (node (node (lf 11074289796) (lf 963882476215304220) (lf 11074289796) (lf 11074289796)) (node (lf 130306155323533) (lf 9150666042126304673878) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 6789140486433576091660) (lf 8389501005) (lf 8389501005)) (node (lf 3424613) (lf 990888686051000356) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1138699) (lf 136347495137287) (lf 990906279042613296) (lf 1138699)) (node (lf 8781442908838841073806) (lf 1080981565829988396) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1540295949585793046) (lf 1022425976996937748) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 7986798679) (lf 8560172033800502018062) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 1035940073407561804) (lf 114362363281476) (lf 14161191059)) (node (lf 4094124061) (lf 9372062977818008420398) (lf 4094124061) (lf 4094124061)) (node (lf 14967038159) (lf 1022425978204897318) (lf 14967038159) (lf 14967038159)) (node (lf 3514795) (lf 7305793440084505690132) (lf 3514795) (lf 3514795))) (node (node (lf 10805797015) (lf 1117024657909678192) (lf 10805797015) (lf 10805797015)) (node (lf 7047028807) (lf 1117004865827799116) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205353373736) (lf 124809335472216) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3195205) (lf 118757591285786) (lf 3195205) (lf 3195205))) (node (node (lf 3825541159) (lf 1008923970718318620) (lf 3825541159) (lf 3825541159)) (node (lf 12322920481182758518798) (lf 9372026976508780085344) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7449731119) (lf 7674674273965792755724) (lf 7449731119) (lf 7449731119)) (node (lf 3506539) (lf 8560136017098110894116) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 792724798043455526) (lf 1597575)) (node (lf 3154485291) (lf 1135033558256893980) (lf 3154485291) (lf 3154485291)) (node (lf 53331750412365) (lf 9372081028500401651824) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510795824) (lf 14899314700) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81000833945388945089052676) (lf 136347495268357) (lf 122060556140600) (lf 81000833945388945089052676)) (node (lf 102266595197074) (lf 1144050653250650156) (lf 102266595197074) (lf 102266595197074)) (node (lf 9076770979996205891734) (lf 1044959918186889238) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641238713) (lf 999883789603913748) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 963853893275631750) (lf 1135020364117164037) (lf 14899871824) (lf 963853893275631750)) (node (lf 12617973920) (lf 963872581550260282) (lf 12617973920) (lf 12617973920)) (node (lf 8302034753247350751392) (lf 101161714040888) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3277079) (lf 7969714098252183502870) (lf 3277079) (lf 3277079))) (node (node (lf 10625756950164750401552) (lf 6711246876) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 630859) (lf 9371954909019137376334) (lf 630859) (lf 630859)) (node (lf 909355) (lf 990869992742436876) (lf 909355) (lf 909355)) (node (lf 3342673) (lf 990895282852429856) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1613957) (lf 3506559) (lf 120957419634726) (lf 1613957)) (node (lf 59926672416781) (lf 918836583665713196) (lf 59926672416781) (lf 59926672416781)) (node (lf 132505178595529) (lf 1044959917515800588) (lf 132505178595529) (lf 132505178595529)) (node (lf 974947) (lf 738668408375377934) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 1135002772535476270) (lf 114361826410556) (lf 1187857)) (node (lf 1396180759832100902) (lf 7896134300734210031662) (lf 1396180759832100902) (lf 1396180759832100902)) (node (lf 136903762043033) (lf 1022420480244023328) (lf 136903762043033) (lf 136903762043033)) (node (lf 208915598770236) (lf 990882087907393556) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 10805780629) (lf 1035951068658057312) (lf 10805780629) (lf 10805780629)) (node (lf 97926681079912863791333380) (lf 8855473085556978401338) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134568224772871192612) (lf 12617277500) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3440941) (lf 990900779739562006) (lf 3440941) (lf 3440941))) (node (node (lf 11476967587) (lf 1144009971319816220) (lf 11476967587) (lf 11476967587)) (node (lf 12249124497688531386380) (lf 9150593984532266614870) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2056395) (lf 82472767504396) (lf 2056395) (lf 2056395)) (node (lf 3473755) (lf 14899478560) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646727) (lf 117656670355484) (lf 101166881374256) (lf 1646727)) (node (lf 34637770743823) (lf 1117004865827602476) (lf 34637770743823) (lf 34637770743823)) (node (lf 8855446076609772716176) (lf 15234875406) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1728691) (lf 96766553096206) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 1116994970222804997) (lf 1044953867785797694) (lf 11879456909)) (node (lf 11584834534455803985946) (lf 9298167915131978907694) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15034196172) (lf 124805576114212) (lf 15034196172) (lf 15034196172)) (node (lf 1720444884563640382) (lf 101165002326036) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 102264984453258) (lf 138547525812324) (lf 102264984453258) (lf 102264984453258)) (node (lf 127007486173379) (lf 9298086866831360507980) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273498697) (lf 1044959921408114758) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424567) (lf 990888685379911706) (lf 3424567) (lf 3424567))) (node (node (lf 88859811084653856798556166) (lf 1080976068271767580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898132676) (lf 9372062999808240975958) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 990882087370522636) (lf 16175177933) (lf 16175177933)) (node (lf 3359079) (lf 6936804524210208047140) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1812062219) (lf 139646432673797) (lf 1044956071641022512) (lf 1812062219)) (node (lf 1450033) (lf 123152013983788) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 124809469132820) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130791) (lf 990906276760911886) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 1117004866700378188) (lf 14765555780) (lf 12013756563)) (node (lf 68723570860061) (lf 8265060181606887161914) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 138003608813606) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 8560172037099036901396) (lf 3211529) (lf 3211529))) (node (node (lf 14966595735) (lf 1135039056553410672) (lf 14966595735) (lf 14966595735)) (node (lf 5973352521) (lf 9150666036628746534988) (lf 5973352521) (lf 5973352521)) (node (lf 136904835915977) (lf 15235481688) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211591) (lf 127553684439066) (lf 3211591) (lf 3211591))) (node (node (lf 7046766629) (lf 1117010363385823260) (lf 7046766629) (lf 7046766629)) (node (lf 122609573945543) (lf 1117019159478976612) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175194287) (lf 990895281510252556) (lf 16175194287) (lf 16175194287)) (node (lf 3408241) (lf 120957285416996) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 96768163708966) (lf 1335443)) (node (lf 11745452195) (lf 1144046255204073500) (lf 11745452195) (lf 11745452195)) (node (lf 62127843434513) (lf 1022398488668962828) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192074417) (lf 999880490666328078) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 112159649513604) (lf 139646903238700) (lf 14899675192) (lf 112159649513604)) (node (lf 4093943829) (lf 7896044228741662457902) (lf 4093943829) (lf 4093943829)) (node (lf 6510288983) (lf 1022418280818081818) (lf 6510288983) (lf 6510288983)) (node (lf 1121531563521933496) (lf 720657308400746516) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3825410071) (lf 1008923973335646294) (lf 127557845188696) (lf 3825410071)) (node (lf 1597507) (lf 9298122885732774887482) (lf 1597507) (lf 1597507)) (node (lf 1013430876934635680) (lf 1022431476971077688) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3375389) (lf 6936714444521079078934) (lf 3375389) (lf 3375389))) (node (node (lf 10625756950164750401552) (lf 138546786959388) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13758980291) (lf 8855473096552094679118) (lf 13758980291) (lf 13758980291)) (node (lf 13355938164704931299370) (lf 6051198665889813790732) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3473749) (lf 120957016981536) (lf 3473749) (lf 3473749)))) (node (node (node (lf 581639) (lf 2953019397) (lf 7969885243834116915238) (lf 581639)) (node (lf 90673421184014633310388236) (lf 102261292744748) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 123709085556937) (lf 1022398488803180558) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007267) (lf 8560027918612425900046) (lf 2007267) (lf 2007267))) (node (node (lf 5435957263) (lf 918836583665713157) (lf 14765490236) (lf 5435957263)) (node (lf 466969) (lf 9298086850338686091310) (lf 466969) (lf 466969)) (node (lf 1008925627905540248) (lf 1022431475360464928) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 139104664395965) (lf 7231871355800711905300) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14563942553) (lf 1135030259721961477) (lf 14563942553) (lf 14563942553)) (node (lf 112163408068740) (lf 9150666026733141884986) (lf 112163408068740) (lf 112163408068740)) (node (lf 108203214782563847118798886) (lf 124808529051710) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440943) (lf 122060555862038) (lf 3440943) (lf 3440943))) (node (node (lf 8338730055520019054755) (lf 1008908577555300380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121509793849541) (lf 1080981565830103126) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941613) (lf 84671790792716) (lf 1941613) (lf 1941613)) (node (lf 3375457) (lf 747687702258040868) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1646725) (lf 8926298140) (lf 882802288551772208) (lf 1646725)) (node (lf 91277957943850287122169870) (lf 113256409186348) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 22817734724) (lf 1022407285298987028) (lf 22817734724) (lf 22817734724)) (node (lf 2023543) (lf 990895281644470286) (lf 2023543) (lf 2023543))) (node (node (lf 14027202705) (lf 1144016568389681157) (lf 15570108478) (lf 14027202705)) (node (lf 103916399583387) (lf 1144009971320258606) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553499295948) (lf 1022435873675477028) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204511707358) (lf 990895282047123476) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 15944730714125) (lf 1080990363332509798) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486430125394151096454) (lf 8855401037858544992332) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243881) (lf 120960238510160) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391803) (lf 846761396502233114) (lf 3391803) (lf 3391803))) (node (node (lf 783718705347707014) (lf 963883575726948380) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8707854107422429315212) (lf 1117015860944076896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523751535) (lf 7674593209172499939340) (lf 8523751535) (lf 8523751535)) (node (lf 3506535) (lf 999900283352317988) (lf 3506535) (lf 3506535)))) (node (node (node (lf 11476770955) (lf 102258474057733) (lf 7231970454783723536440) (lf 11476770955)) (node (lf 11215841098488869093392) (lf 1135030259721961516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441649815) (lf 16845537300) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 122060555796494) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946361877) (lf 1144026463994478597) (lf 114362497499206) (lf 1946361877)) (node (lf 68723570745373) (lf 9150503897146556252218) (lf 68723570745373) (lf 68723570745373)) (node (lf 193520556703776) (lf 1022418282294476848) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326217) (lf 990906277163565076) (lf 3326217) (lf 3326217))) (node (node (lf 14966546575) (lf 1144050653250650117) (lf 14966546575) (lf 14966546575)) (node (lf 14027399367) (lf 9372081008709192351820) (lf 14027399367) (lf 14027399367)) (node (lf 1117024664621465800) (lf 1802339) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3375437) (lf 90170691190816) (lf 3375437) (lf 3375437))) (node (node (lf 11342766245) (lf 1035951066443415580) (lf 11342766245) (lf 11342766245)) (node (lf 122609573945487) (lf 1144046255204073572) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718415) (lf 120955674804236) (lf 17114718415) (lf 17114718415)) (node (lf 3359091) (lf 990899681167441956) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p35231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a7e3568302a53b1be44058790a5370c343165299808209d24aec95b12ba01b294bc0d300d94a560a0806c8f7319ac26587b90f921d9441b82d70b2e1b5a949c28f051a01b2948c5f704e14a3e264858f0d614a3616b84d1a5121342945c295052648128c6c6ab23194a263b3876b0f754a1e355867b0bf21b6a942c3070da5456627f87b1a2b21ec292ad2550db51e9640987a48f1b1f243c652838a5e4042940c0df00d949fe0a582d8a4fb1dac3b3527b8ffa1f7293cc4eb226549de18382d2a4eb1d741695273a2f6207a938c301228b1ab48a2526f86021b1a936c8230f8149ae1a28d58a39f148c8e752698cd217943675267868a14f28a2d14505c11b162ea86c4a4cb024c19a83b8a4c710c42065261873a0f5a8b6c38900d91ece3d984c88d8f1ab436386c90c8645b238dc81b0e35497e39486fb8df601323f4c7e910461e1a36fc6ad0dbd49762a285848de71bcc39a525b8bae18aa92cc5df0cda495e41686cea4ab192c17052538bbe1b3a928c5f70c61493e3f6859ea49b024c70b46d98cfa1b62375c6eb1041492e20c8616905b20b441886f30dd6207c3d984c90b1e1ada924c6ad04420b92923c2210b790ba635682210c021b8432582e8a48b463c41452438166103a920d1e9099548ae91587a4a3d347a43d8523f905e1ec236ac5eb0da948f62f986dea47720c43e3c6eb0f66132a377c6ef0f8d47ce2ef91f2a473412c1588f42a46f136c89144c18ba2478a25ec4bd00d2130291ac6ad0dc148ce18084d8a4631ab417444998d5a19f436e449389321924249522f8bda19b4916c30b0da148ae4098832a4530e941d18024a44f1ac4912d1c3244719a42f286d0a443148c2a0521f8a5217ec1ad867f0a9d4876294852d03c144de89b86ce8fcf1bcc3f3859ea437139428e52198d72167c40f882f0fcd485e1458318a42b1bbc3dc5201a4021eca909c6b12423207c907c6f30f62459a906c4530991482e41187b2a413170c2ef9207a3d61b3a902c3a1073e0092901c6cf08a7114c3d9520188a647ca8ffc5530a7d47f68ea8832a3f714ac2968024a3f319ac36747838ffa1e0a8fbc4d30bb21b228fac6b7103e1bcc41691f38cda1b3a8f8c61323df208441187f6a3db44b43fa51eb905a47a6379881f0d61479e2ef86d0a3cb20cc36851e38d6e207c379882d0d9d47867d18eed23bf059470151dd8166476e1108270a3b309e430b51c3a38620b23a1c52322711bc63788742a3af1cfc8eac8130fb5474e10d825aa3a3085c13c825aa26b44d42cf51cf868a15023d3c7dd0ffa1e9a8e0c6d72382096a8e6c59f0f6e1ff43f65143a2861b5a8e5c21b05b5472626483b70eff1ec4417877ea38f20c436751c58f62470e417881e8e831ff43a051c18e821ff441a51bf83be17f40f146fb8fe61bea8dec32306bd072e01a81ff039546ee40e8724a37303040ca40ef81de03b432c410b8066042a8dbc47108f219627d3c36d06ee3e9a8dac033027201b28d4c545070646a20e5c1b5039546ce0238329073a0d728d8c5fb073a16f28d4c045235146be022820300d904160758104a35b03ac8d5c139020946a60f1802306c1469e24484830cb146961bf83f708a9468e023838300d946867dc860f1f5d467e29486ab0cf6196204dc031013546761899064a33301148cc519b83fe466a82cc313061e41628cdc045036a078a8ccc1e3001a01b2001c04504020792000c0050006000402683470dea1dd640d8774a32f1aac33a918ca32b10fc03651938de6207c35c51918eca463e37787b90995463630086da8ddb071417c86eca3170b1c164806ca3130e340365187a30a1ae440f86f30eba1ffc169859b0c7146162c685910c720b4c8c1c80310261d828c0c0e902111bb619a80930a4214dc3e786ed0e6e1e048a7859d077145fe03084be8fdf1e142cf86ef0fdd45f63018412a2f720bc3ae51798cda0b6c8bad1550da1456641787be88a71bac418444d889a019422951458c861b12895c355004944a65098c0b228a1bcc3cc881f225205140a58b370d5a2a348958c0922ea0c0436285a905c944a6605912922b22cda3afc75f0eca1bac37788310f721b3c8bbc5950999453e2e9914ea287455416b51299816284c8a286f3103e450c6058a13228a1bcc3cc91752251452e29085cd229545d632d8c07095245ce0818460a253132c3d986eb106244a48b8c6ad06021b148b6c5a905c14566509814b09961ee4377876522b245b28b7c5d909ad45b618382d4a28b20b43d8866d0d9e16548a284cd02962cda8b5c49f09f545a638a880b0e11459e1cc84c8a2cb0bcc10c82d6a2c70be40e281031d5d45861c3869ca2bf44b43df515d8cb6456e35486c6a2b30bcc54651578ba20bec35946d38cda1b4a8a8d1510de6207c35a51559062454e411875ea2a31d7416a514f8126090a8a6c6a90d89452e0e28536a293105c27d51478f621ecc37986eb103e20c4358858b0d9d451635686cf225216542f684cd15c2051411082e8a28730248958a8ca2831b4c89fc831227b1bac3d9913b872e132289cc6d1226f167c418913590461fa2899c6ab0dbd44c614981e2a25f0c8c1be833ca25b20bc416512b8ba21adc17f8a12a25319b414989610da61b3c18585db0bd62b845cf8221016609d4138820103c516061ca834507d115fe2bf806b0b01) (ReplayFast.packedGroup 6 0x3efc7de8ead1b9a21e40af81651e9e3de40b7830f1e3a0ab47dd4541806a21f444f888d112217b4185866d0b9207542a08fbe8fbb00d47fe47578a421f2c3a585330542154415d869e8a831acc2908827104a1ff440987dd0eae150429f82b706861544297829d18794b2e2e486b2a57b14a495e4f1f9fae3c7c1588fbca5931d3c39cc7fd0e714b1e7f88ee3053a420a962c031006e110c1f052c382be3272960c21b05a54afe755815f1b954af62b88677119d4aee85381d304ee096a953ceab253b372c0af8f4ca35707147f851938bea10e431850a78ae242862f8862c9e8f07147ea4dc39b86429a3c5c7fd0f15370e29790a09b7735ac6e1815f1e8d35ae0ac81651b75236e16987d1a3261d721f3c3e70ae2259c2a889551ad617dc44d828b232e261c0e285e50cd2173429085330f961f3c3e8882f10261ff43ae87d70e6e1d3c29f81d304da085411088db05da46aa8bad277060e45d293ac2970cb146ae16c8243054e057c439518384360c1416951399072488a842c21905da49da7e0c2a11ddf1f443fe874e9ad735ac02e804f07ce15c400681e1116e259c01a81d51f8938d611e8d798f9e204c39b4d6b92aa071444d4d5b8e821d8a6a7cee5053a4212696d1830c710f9e1f3803519ce0f9c01b89551a9a14bc6c54cf783d633e2674c03721f5332e2fa84390c5531b60818872987b00cc01b8ebf1dde14ec77b4957905e49d2467c5f10a950f9e0e483e7130e1fb633a87db8be61b6a1f3c95507ce24642fa862b082a10c447d85cb066a0e5c264877f07691ece33c84b10d390f9e1f387438bee0a2c31643e792aa013c006805d11360f9c4b386770be2077c2a543e780ba013c006853903c2017c00783e306be173445b82170012016405a8035038a19a42f5830b03aa38d47e083e70e8519463ed88130f11072632881c90ae2154446786ab0b7216b44ab84150c521fb421887b30b9230f490988868f6714844c38967123219a42f283990f66208c3c387d910620fb429f86d7014609640e9826f116d1fb62b885210d561ab466585cb18da261c46d896711360e5c10c85e50b3e1fb43fe87b7227531b62a88c6c987b00c401a8c3c99b31ff43e84c3d9a2233a41198c3c9997240447788c111f6221433485e505ea13024abc651006200dc0e485710aa2233c35585b70b5a1ab431883db12ae0a2c35586ad18da240447788c1110a229433482f50612461a636c5c9006600d401b8521066a14c46368cd90f9e204c412829f0d71255e290898711b6259c47d86690bca0a2c2e58397113622dc10c83092271241e274851c9153179429e47ad833a1e4c3f987288df3202c37c804c8e571e5c0cb87690e5510a62148705a53a0132328d2a712ae07242be85ad115218c448385710ca219342dc86070e0a1a6c147806d026a0a2c0e887ad000606fa64dc53318ff1acc40dc7cf102620923d6cc9b1a5a078495d47059ad618f43228cf71996032434086a11af20ddc09584f908521e443c7880b10361eb438284ad08ca356c1b080210646353c22e91ab18fd356e6ad803f08ce326c099806d01ae034461e8c5900e2029a95bc13300d94a9e1f181c91152241c2d6863112ae1aac322863d051e4a4c8c586a1096e12ec9534d0188ee11fc0c54cfd833a34042564cf792d2224c35047ab8f561c4640d871099ab12ec0364c95a4f61eda449c13d1125241e2d685b70082011c20692bd0d36325466a89069003208c400863899ab35ac6ad83e518b1241e3278043008e191424b89071af2119c6ad4c958086326a454c1c912ae33dc322863d192a1a8431488a923151c5666a8714915335e4688864f0c8a16e42d68043008201140238c9b18b233f41378d5b092e093c23388a8a56b0bc451e52ab85e22922954c04d012a2ccc37b4d278e4e067a64acc9519ef112c955470d850202943a487bd0e19325634d857d2552142495a8043192a33dc1588d2699ef011467b52a9a55210c495b92bd808a010c6968c9b25770ac467e52b981c6043a95bc6ab00da12dc95351bb832a1c068dd8700a56b12ec959c44b00d94ac640987569007204c4018638a55f202c3d652a38e464a7e40d87049b1b065c680c7ad19ab202c3934b71a4f61d8a3d3c66f08d61e9c29e4b33903a1c024b4c13f1127036c03641c9919e255c32686450b5a18f4316862b0d3e4ac410680df0392224c03691af008e152c599896883930724449c035006e3634674852f1a9d072606f863d0c8a1a7c10692b10d5619342d686ad00da46bc00a80470a960c340e48b3311a625b444981c505e20c1c7f24b339b1a33f429d8d5a839308340e448cf92ae16b495188cf041a15f431649578c8a16b431e857b0c560e2c34e48cfa5464acc94f8957256a1ab469d828f119d255e959929f0b5a1ab431889571a760bc495748cf919e462c17888ca919f0bc44674957882a1ab4599895512ae01b421e844717362dc454481d10732174c1768cd5239208cc68052a3a5664a7c322863d0d3e15f42bd92a2a56b25544ab9292a54734ec95182ed05e22a22951c5ad0d5a233c46592a300da18c406e831ca5674a7c322863d1a760b243508d2d02760a6c63f52b18c8a18f434e81410d3d4abe17d8a3ea55b143c26c52ab888e4aa626a8d82a54f13d46c452a58f321182951c8cf11964a4a950d1530ea9)) (q (ReplayFast.packedGroup 6 0x9cc10f81e2a66f128c264933588d64cce3d287b4a66304e4083532f84420b82996d31f09994cae0e28756a6533ee47d886851f254c9e37b8749050147462e591d0a5c74b8c89d5325885e4c8e269851a903b207489353219e66119c86c531fa38a1aca98ec5d10d654a3e90586eb251d1b8e3718706a6371c4437353198bb21b0a98bc5110d494c56217839d08114c4e33a86e0a6230a24142806ca61f154424e86a4a61b180436c530b8c0244ca984c7b109f94c1e298930588be4c0e3d087d2a603135c36152ff8b9e1ac297ec67d2319160620b8580a3d3173c8f4913aa5f749cc16b52ed87324bb426452f98f161eda97bc5d922994bd62ff86d8a5e712a427d52f18952040c0e28eb4a5df17fc27386e0a5db1edc3c583eca5d7063c18d52e9840e0742973c65b0d3d4b961078582a5c7117c95cc79d0f69499e2548686a4ab1bdc3a48282a49f154429851d1866a14c28bcc4a50d0d35ae10381cc915319d4449c5ff0dc120be3c487a508d5208e10b87f0881716bc205481da13e1a1488e481386460d82408c3970fe1202e25186868e1b02f4386432b80a60caa3d3c5230f4d20263379266900f1aac92a4805860e45e22c0c5e70b010fd61dd83f48fff059c6b547fd80764ae23fdc52311511fce10688928fc7178c8e847d7860a472a298c5210a6114f6291853c838f00b40e34337805e0cda04ac0290129025e0148096813300a404c410f8076043a052c0390149029e01c80a6815300e405441d7807a075a1a4c03f06910d2e01f834a868f00fc1a3453f8a4614fa3cdc8230f351f3641187cc8dff20bc37f41b3905e06ca3e4c82f0fad001e3f980068e8f1fcc3a3470b8fe61c2a3c9c7f30f251dee3f9877a8dcb202c372477990161f8a398c80b0e611dae40587788eb71dac3ad47538ed61d4a39ec76b0e791ea63e487a88f431f243d047858f921e123f8c7fd249d1f963fe87fa8f9f204c408474d90261d323cec8130f391dce40987ce8ed31da43b947978ed21e5a3bec7690ef91ef63de87e48e931ef43a447338f7a1cca397c7bd0e5d1b8e40e86e28edf20743b74639901218e23f5c8070c711cb640286388dff1ffc31c459f8fe2167a37ec7eb0b3d06ce39681b2809b1bfc02646f78dfa013237ac6f700991b9e37a804c800f1b9c00346e98dd2001a372c6e5000d1b8e3718006a2870c242f6814b0436450a8ffc5dd0a4647fa299c5210a6514d629085348a6f148429b46ed8ba61bb2194c04706510fce02383f2a04314ac81047ed8d561fb23edc6ab0fb5233e29488ce9efb10c47be4c9b8bae326a962c5d72589072635481c8a47b1aac91e46c58d521b1236fc6010dbd1b6635586d8a37f01148df52e181ae026a8dec0472379477630191dca3ef1aa48fb52df8bd647e28d6c033235946a610291a8820b00cc08252dd80fa026a0efc04503bd078602281e083c701140f141e7808a079a1b0c04706c10d96023836486bf011c1af435d808e0d721b1c04706c51b7635586dc8db71aac36d46e18d561b820f2c04503c944c60229130813f00c404f41bf8a5a06fa196c52b065904260198108816b010405a454f8a52153a8c0c0332301045e0218116813b00c404e40a180620282083c033020d1536294854c8a9714a42a545498a5215220e8c03503a1073601a81cc839f00d40e7433b806e0cea19fc037067d0cf601b833c868300dc1a042e18d5a0b82171c6ad05c50b9635682e485cf1ab417346c98d521b22361c6a90d854876022921ca25f00dc89747e98fd2167a96dc2350462376a043c0870b79208641188210d654b66343880f1046208435852d78cb203ec96752d58b6a089c112865925a7116422d8024a5a33e6c85b84f921754b3e2da85b3011a47ea1fac3f50a0a113a1f9c3f306530ca41af52cd8c7e191c34e526d8b9a071411e5225808e124a36bc5e90cd21b5a890c395082e0fb2734ce69049e40ea87ad121201614bc87a51d79eb2056c6f546a78cf2125432086a08657044c25b8679092612541bf832b06bd1a96352863b0d4d44e666a851e9f3f37fc77381651f3d40861c083870659335625c8cd49f7b05640b28dbc9f7704d409986a09f2312ec28e4f7d8bea0e742074f79896e124a7a7cf0902ca384a78ecf7d1d520a747c84efb9e02387c1f28efa993717d421886308d7317d421e863087cf17d42bd84370c55013e02f805d00b2016c1f3804f0e8615c478e86b919351d9e10c830724ee1d9c3b591388ebb20bc3ae927e9937017c02e805900b6013c3a185711e3a465c1f38f4f0ba2326c465895b04320c1c46d4c9b8e86154429085d1038a326a7a7c05f00ba016402d804f0e8615c478e919707ce2244440889f060e4894965888c9e3b0a2c2fb8221233209b2756c87d060a2202379c5230bd219c4379404f87ce07240274ddda4da20826e6c1a9063530f610c88da8de7075429f46b985e20bec44045418de61d72027c04f00ba00340ef92bd0fda150417d8033006a21f444f8891061607547df829f1d791506027805d001a077c2a086b918791f768eb825a8d73013c02e800d03be00cc01880350d7222b44a3830b03aa3efc8148ddd1d7a08cc14e9017061a408235cc5d1038a013c02e800d03be00d43ee86b905420aac7e246b98ea61dac41586b8987b00cc01880351176256c4b581c503aa) (q (ReplayFast.packedGroup 6 0xd6c33f84909a4f1be46935207a94626ac35e89b50b86177c35e89b50cda481aa5fc5610d0d528e33685df0d9e20d441888370fca1bac3779479136a528c4d9865b060245342df85d9135a269421084fb0c2212742a885530d3a19dc4d754a38bbe1b3c41886eb28f226d49cf89b70cc2177c36788330f9e528c33086bd24ce26aaa5ec07d05c952ee9cf89b6a36314a48d85363a1f24d8c88e54b78bfe1b6aa4fc6bd1369525ea4086868d7b525c4d686bd23ee269419a85cb0cb626cca4f8521296e14dca5cc6ff0f9552de0e2898a8d7b525c4d685210cb626cc17586bd293e0c044c589a30b9a08640e286ff0f961cd4299823d0aa215842aa8277136242844d754b58da2165c16954b18f9e1fe2a54c67f0a91525ea4b89b326322694a4f94a9136217541cb94b1135a154429085cb066a155439689af0f0617c4a59c3b5082a18aaa58d319134a4e044d654af8be218aaa56c1a3096614729c0c3970b960cd49c054ab8be61b62a54d49713664c644d285c5135a158419a83972701529e15d8dcca94b07143968cd90a65527e331949f135d528e2b089aca9431f9c39a549f8cca19844d489b7293b138c9c4549b8fe21cb2a4cc7b70991525e98c89a5292e0cd44d65497a6322694a4b85d31315525e98c89a5072e132497187b70f6a127466c94970cee4ed44d754978d3a493c4d65343834e4d0a9c0d38109911f4e66c87b68f0b1e143e9516186820e248b0549584160742a49c38906814c7e98f9166a9230aec24e86a0a91f0e5c1da548d84320b4aa45c4e90a3552262e186b6a8ff51fc41a54878c960b9aa42c7cd0fed520e2b08530a9031f34407547f8fca184aa3ec2f10d6551ee8af86cea8f3170c35854778a764492a3ad1ed0c2144a68948be2a8e715f4027806ca8e3113422b80d3082503d607980f528df1a5434786588223007c00c8111282d51b608b946b81ea03cc32c470f80f6033404d43e18efa1c3a1ecc5a10b5e0f6a1eac3e10b4e0f621e1c3d5078616f2395c0c90e561092a34c293044a0b9aa33c137020d519629d81d6a8c704cc10182caa8c30f1c19d545f8b5216ec1ee545d803e006c0ab4719871a115c311861d0b7910463be87188817102c208545b89f24472a2cc0670989515e06f8456a8ab0f3422b545381b21152a28c38306c5513e2d085af07b95136254849f14e1512e09f84c4a893183c893544780d6018c22a54458aa60cda8f8c5c323e1510e1b786f8a8830ef41e785bca87f0fec05a543d81ee01f416e8156a87749ec396543981ee1962a1bc1ff03bd50d623f8116a867119425f54318d360b2aa17c4b1022d50b603e809ca85701c405380970e0f2ccc38354298c6e509e368915505a544ae08a912aa3e347c43585405a45250128b6c03722d9509633284a508d5508e34594218dfe2032a0fc0bd01763e1aa0ec077014d506e06480bf1c5950661bb8d648f7b354c67a853b1ae51bde37b87bd0add505e9698494a82b086c12f481386fa204aa09c7cf106550462a886a4a81f0d0c237540d8276042aa05c29505cd502624f9172a80f035405054058bf616f2a01c0cd014150062f686d0a7ff1d3415153fd82060a8a9fdc41716bd4fe60fb86faa7ef08848c6864b24614fd617f931ca7e70b8c172864b0b621b6a9e9c5cb27a54fc61cb83b8a7df040c231471fa47e1c7a9f6cbdd038a29ea9f5c49f09522f3a9f4c65b0d394f9e2d89230a6ff12749bf51c18bda47029f2c5fb0cfe0d6c2a453e38206287a9f0c1c50a654f7e17892c0a73f0c049ce939f22994f7632d86a0a7b7198c40153d9a7660b629ebc1c505414f562e485d115094f4e19a8536a7a30b7432c53cf88a613329e6d2290b794f2e3cd88308daf0c2c36b52d5a5aa0b9a91cd239213d4e6e36e91330c964e6a9e4c42f278f0e749c6c5fb27194f162cc84c8a78719d436e53c18c021b829dfc5ed15c11ee60a587b8a77b19b43338c14a777173c98f53b98ce219cc5e35147a28e132a9dbc66d251d4ed6291867110054ece2ce84cc904717bc41153b1844e0b929d7c2fd0d694eb637f881ea75748fc266525fa4be06529d4c06b00ce131a99ec66726794e9e291867126954e962cd934aa7471d4c31c53a1840607929cfc5a10b52201a9cec63b0c861b6c9cdc5b105c14e668e2913aa72f180c2de470584320b62213c705084d4e56330928ea7271724358539180fe026a9c7c4d322454e361ad8408a71717ec320863b06b6152434a8490a71319ec9c3c5f90dc14e0e335928fa51e451c264883127054e1689684c92707165436753818f6e3364298537f8aa21a729bec01b052d4dee2a883430a914de68e186b2a6ef17f42a45375837207329b9c10305fa118c35987a110514dc6191835ca6df0cd422f83b50f061e7a9aac7a90fd54cde3329337094613241a187b526aa15229b6c4a326914c662699318a6d70e041c78548a6d3200c3da84c88157088c0558270a6cf3ebc7d483e51c654d9610281dea6c71174788536182063b829afc2fd0d654d76251846aa6b720249acc68726af1f2440653558f9e154434353539f623ea42338f1aa6a31b449a7c80110614d361108274a69748543f55349866a4b8a9a3c65b25ce0e3c35053458dd6203a9a1c43b0a394d06010835ea67f08442c1533d89524a3c407868aa677482c8b3533984e2) (ReplayFast.packedGroup 6 0x44caaccc38b0a2a1312a21c03f2885565e005801300d95656004801100d9564e0308065098d564601d925ea44320043ec9220ab1f0f4419d558d84221612ac5c43b19a956262fd854aab0f01fc04085bcab0b0e2c09a847b097d560e12c80a4a5eb0f9405344ed864214ec1a4440780620354036440189da4bd2133c401080e16f2131c26304ce16f2122c467021d08ee11d859104895606016812100760dec9fc557f86c60d94032801d016955f609d8106a2ff01948bf557b88aa113cabcc5d707bd02160428263016955de1be840526e1462606f91889b3701dc05247ff8ffe366c0ae8da4aaeb119c64b47cd8a661f343ec5573810647eaab8cca709f23292ab7c4f91a41345662f8cd11a2a0a7c631555d8176313a6a5cc5d024e33026a3c3af018a026267bcd471a960dc46b24ce3aaba33dc671556d8256048c639556b818201cc04a55698a5a35aaab3c13b098d559606580bd189d558e1c3833c98bf558c633829918bd558e14d829d19a55586069807b2abf0f3404e555d83ee07c46664d4786f20dd46a34ca19942059c0ae8c5a9943319c0ac8ca0aab703040648c2eaab30f4419f555382ce554aaabcd6509f235caaaac07b0169554e0b48c1e8f231e4421255238702548aaa8cd6309f235c2aa7cc7309f231c2aa6c629267d552e6c595138a52544aaa4c5130d8504de09b810aaa6703ac0845513aa2654ccaa3c55b0ac22822aa2d29f0149550e3808196aa8314b4a81553f8aaa156c5ee553da2f61d2a68dcd1f1a360ebc615470d807a093c3864cbb8a5e32eaa9dc11d021d54e601f803b191549560639254aa6f191c32985290a56125c24a83f706bd54d66c58d770d0a34aaa99c529142615545055531815e103aa97c5290a5a078aa96c52d2a57082c0e65529a5721182983c5cb066a4c1aa93cd4d08ba35daa92c52b0679548e294852b08ee0d82a90cb330129547e423884900d954766bb8d6909f23322a8dc3c52a330e1419d55178562320aa8acce318f20a7469455138a5254465068a1b0aa62852a87c139021554361c280d90792115aa85c52900ae01542c1550999a214bc68d545581b25152a83c0d9089d54162bd862aaa0708240e654359066488a92ec52f0541355665a8caf053a3172649cd551ae2119c64940fd81fa0a8a742c52900d2019c2c14e7d8f7649f416a4e758732133262cc38d0c52254e06f8454927b177c33086d082630e0c098412f807604bc714492d8b4216a41384921837a0a5a2a3c135286904c6102925c825f00fc73a8953007e39d42a38e7d025e01a41be81171ce203a422e8e22825f151c73e803f1cea00f472691a91d0a248408b8131025e04cc7118e5d0d4a1a14496845d093e39c4740893d06464dc419d84e9078a1472490c02101d2388c22e833d1ce1151e01f8e75007a39342a381350702045c26180e90d32388c72e81cb053a39022a3c03d1c9a00fc73a8c5918ae248409a847f0702045c010946b0a8e0d82247c487091e1962490c921007e39d44a9c48b1d05248673e803d1c9a00fc73a89210a8e315c62c946b007e39d408b8069025e388c22e8e7106460cf2490ce7d007a393401f8e75102639c4a81919b23523904742852f1242128c4a95503a352540c09986a4aa07045c8d4801f0d4a540610181e2a9ff03a40978116a9fb06d40e654fb8402083c2a654f9839a072c105854aa9ef0a4c11282e0a9eb153c9b28548a9e704ec08254f18cea1b6a7f6cdf91fda08cc82d54db8bae110419c83daa8f712a4330947b09f9536631386210b79481e0218041031926b690389b129b648f44db89ad135219aca6c928f136953664d689a90d7a5362a77c51d035606b4a74857b29db18cc18986a4a9d3462c036857d0d49537e33686d0a71b0e74218938c935b537c4db89ad276e26d24d6d4db240e26c44d694ab136d26b690389b10baa26b4a7789b2a9c7071480854a3841207424d6c3010cc21a0435e92071362536c4d692690d9e26bc2f589a727ca15cc362835b0cfe1904a51849b026a131a4d6d4e51359536ea7189b729b626a490389b129d226cc4d6898b29da26d42ea94ef8cb60c048a654ed8b9a071433c915705f6209c412881f19b21d34896853324d215444d785f10a9211dc35282bb054153ae2f885710c5553a6a7489b529d620c43759157131553aea7189b70cc2536c4d486cf0bd613bc4d354e9a9c626dc330920713620c043628643135a1484a7286cf0b2a0b8c0a294e7a6961332a72c5210cc24d3aa71d4db1352537e33e92070fb626c2a6dd2071362536c4db84eb09e626aca6f89a6a9c3203434554dfa2ce1ed43d287ed250e26cc4d79425868a5092a6dd4db0cd61b3c419866b135a53762908802a7774eec89d54dba9b626dc2799287134e179c4d754db8bd6269c2748673251e26d4a6cc9ab08ca481c4d885d506021b148a2865b044a26b44d984bd039e262c0e284a5201118d694986338c6a168431954d78bae110c31548098a462022a6ac65b0d891ec63d892f2a9a7139c89954d18cca129496c54c98ce61bfaa5dc7b522cd481e90389b7297626d4a6489a9250e262c4d7866f299f455ca66c81f247e209426494cb8b32200aa64d207136e13c490389b7298f19f436e54bba40e52eaa62d4b10c214d6e2f085230ab64d6aa61c7c9103d53062269116a947)))) (q (q (ReplayFast.packedGroup 6 0x1182b73c045008e153ab72c8250d695b8e1cb83b6adc307543f156df8bba156c331853eabaf01cc060815b2bad5b76015802f08c55b6e2ad86630d115b662f08612ad53148cb5456d78cde526ab6ac0ef02115b4e010802324e95b463d08750ad9f4c0c29b56cda4f620223c2c78527e15b2e3ce8462ad93117cb63c7a10fd55b1629185e70fe15b0e0a5964105af4a2416b56c18bce1f9ab5fc4cf0b3a0b5ab5ec59d05b15aee19a9482ad730cf41ea53d9a47e45ec9ec56b78cca202ab5ac0f902ad5ace03496b180ce162238fd6910e3e05b2b57c4190c215216a428610ad5b4204a878edeac4f589cb4856ab8ec2532ea6584cead5319bc40146fd8ee61bf2397c5230cc62002374c72f0dd15a9e2fc867b0a955a962518460ad471ed43dd880324fa166c16d56a1824e1ebab4bc3972d2d5a7e1d58616ad3b0e741ee568d866a5a3268bcd170ea95a6e3338802ad33024c2e98240ad2f4734b4856959dbe37dc0b28f96ad27174c3f854e782d63e5a9abc39729cd492e2f0924a9eaf07549ab43d39d8e3d5c0af8de887830f041e985bcad130cd4b449691872e133ab47d58701395a362e0856129065a2ea428612ad131f4c29b5687873a490ab42c0d701415a0e2d085af07ad0c96192833e8a6317042b08335072e14c43e984cead03178c309567f8cee152ab3ec021021159eeac392e0acf301343cb8424acef288c4fd96758cca128c3454f5b9da63d6c0af8df086b3011c1ac8024ace7080c0f05671a39a133ab37c0d925b959b62a98c108feb1f243fa4d239a461bfab35c55b17f559a651186ed16f9599e021804103154d5e33185dd0ab614fc9ab8688accb171c120566389d202cc0c456618bae17d41ce8f7d08121c3c89783daa487180c921565f844248c2b2ec39d0bae3df438783dc8b3f0e5c2cf927d24fd483690691f8acb737ec7b2965980fa027a3acc21b03aa0adc12d87410eb1595e7fe82391c055956057840aa61b138c98656538aa209dc31956518b9214cab27c10d0309465622291948fbb07543ee9636ac9b17543ed863b229951fe2ef85c1127a1584a3f564b842e49b2b24c5cb0a42071410b82f90fce1cd48a752bba5764af2b23c5612c6159161cb932cac8718ec36d5641872e58a2b1fc5ed04360c243f8876305b552f613c821729420902a40c5cd0ac258c4a4093e09ba3024c17c8dd080ff027c03f94bcac7b1584b1d47cd8b82154c3e69636ac770c2cb189413127958e617d821704f2455c936947d8e7a20aa9efd3790da14ace22492b2a4e751f493993deac6f154c379563583520c62a46c2ed291958ce15d8314ac630b043338688a443148c91054738af651caa02c52928094b5635692d4a3d7170c8f551c9872e47228bac66d22e9581e1bd9606ac3b19848f1411180b60442a14c593285156fe2ef94dea5eb02fc97a44ed86ea13b2122c121048950ae05c942aa8cb07c4a3254ad89ca52b29a1c4e9268506ce29381b2a70f19ec9c35599826a58721e3c38d078d51861c6946087f30e0c1fc558f827e5662ac2c5092b0950c61089430aad70814adf5545870e563aa6dc39f29b5520e2e09482a83f056cab548098bce2022a0dc0bf283d4f56065941a8ffb170c9ea47fb82361ff23a2c6690ff50a0605e82812a8a1d124d1c9ad134502160688084825f00e40975555819a5552b17c3872a494dc61be937087e70dfc1f941c98b4a07228dec37d237958b630180b304e958ae10c9276a3d747aca6f562982961332b13d28905b1589622986d0ac47162c2c89426a70f13c49c35621871e131a94ac20d2529587e1078588ac3b120408b475590021d5415b561b86ee032c373561981b20282b0bc38b098558561bf83f706c5153633f854cac2701ac03481df003e045ab08c03b02421be2b07c0d1016a0214043560d89de124a134c22304d2021ab05c5f50c5e169c20756098c061032b03c1fd025a1be2b02d5c1020d580e06b92dcac0316c42dd8412abff03641e6942c8e8f1d1c39443c7878e0d02afec0d30169462610791888113022c04485bcabf7093c4c5454381ba115a1fcc54307f20d7aa1bc1b5286d57e6069844ea91f17d41ce85d70b794a862e7948e85730ae495082d2abef19f43ed55f5872a0ed2af9d1ef0c2d57c632d9318abdf4eb49af55ed8c821924350427386fe0d7a135c2730b6209aa12fc5e304bd57ae29185dd0fcd57a627584f11701579e2798b06abcb15c435255e3904e336429b4501a4a6457c28055e185164a429adc2ef05a9443606a92dca20719bc251935a9dbb040c76e4e7b9cf644341f29102abbf026c1ea55dd8c92190434e5439868a154c3d347af8df61ebc256433b867656c4192840881f303e4a1c55db80e202e404b55d9805e0dc437d55d7aa86025aaeac4f90339574e1c0806ca5eb01dc97a55d182b600a40649591823a5642ae7c6930d3203baae6c03f1a4d572e3948196aabf0364aaf55c98a22571e09f84c6ab8b10441a555c38a72078aae0c019013550c60a09430ab7f15140f155bd82be56a2addc389067956e61e8809cab6f050434d838f098556d606a809cab67035404d55b186460df419d55af8792113aad6c387097d56ae06283af012d56a60398096ab4f0dac1a355a5842201b2ad1c5a70825568603880b9014d567e0788116ab3b03a42a3559b8bfe) (ReplayFast.packedGroup 6 0x2c9c2ad8789162a128c99b930b15424d643795337894617742ad87a7068a579a3c4d287164a148c33e918d15421d56a1d86f287df06640cd964d2bee0bac58a89bf09460b04081976883372cb40cd8b2507de0c2c55081990eaa2c9c49e88332f391d5659285e50a46175414585f70eaa18b431884312f621054b4d8b0701461e241cc83ec927b156c33391d50f9e5b7c15586888eab175414585f70c5a18c49bd97b1071a02cc227419b965a0fbc1858aa1033224f45838d3d162a128c0cd8755164d24f61cc8667164614849b4419baf3a20cc3d287cf03351d562fe86670baa0a2c316855116460b04290970f0d190fbe596866707de2c9c49e88310eaa2c9429188008eab24f441987551062482c8b38b0727ca34f42a8963b154134f627780b32f711d5634084bd162a128c6a0969a87df2cb4333875507de2c942f2872f2eed1d5659686670d0212f458a97a909461ed441990d522761b4427a8af70bda326c1458aa087df19fc1f78aa10bda1d5458384ef27ca4e342b98af706822c8c99b83351a791d56333973887df19fc2f881990baa0b04333828b0c622c8c20a852110021d5499b878703a62bdc135854f1936028c1a18b070bd60fba9bdc063015a4ce299bc2c10cce5c343aa87cb03a65d0c4674199ae664ecc0cc8305274e4cdc56b8bed25fa2ee4a10819925fa2ee430093890cf613cc9bd94bb17294cdeb9993b3274e066499b96db25fa1a0425e86672f6e2094ba784a3100613646b65337a70e4e242fc867b09e64cdc2e186b1104a207c9bd971ca74f199c0cc8681247a4a1cafb84bd274e128c27984d91ada200c3da91670996052c4f053a797664e9cb8d419b8cce128cb3a82ad08d9066633383072e5e2fd2024c1990092066ab97d72f104a207c401923f0b325d64267542197ce148ca10574f904a1f3c413927b17662ed4b6f82ab2e9d5edeb5b97b70a4627fab97d6b7140d5b6e1828ad315a2170c3588827104a49ec3e796daa7674eccb9757bb8862496abdcc60327ca0d6c8be960108160e74138838d0516515ab6dd6db05565b7abdbc9ef140227fca10c55b28412dc62ad87d716e21bcabdac7432f6309ac1029338a3d7177c8f553b38cce4a1c59293db0f6a5ec491e91672bcd0b6e0a593b305b55ece942978d1066164c40157b196562c9c2e19497a99a1ac2a41c561292e520abd7d53302120a5417157ad8e960a8abd5c2192d270e54b4957a98946350440157a78a4252e48e857a58bd65ce6b9c86d0af4708140f257a183aa5b7abcfc5ff09e644cabcec66124a55e6e3d08460af3317b4bcbc4cb08a647e2bbdc2e329ee54ccbbd57958bbe47e2bc9c28b19355e460a584caaf1f02240ab578d8d9e4f1641993c5106159862189660af170bcc38257898a5215fc6c54d799af249b2adac07d2b695e1e13b82bb06355e160e79162af07543c09b83169ddf07149f08eef054d5e0651e86ed15ed5bf62fa84312dfa5dfe89783d6aefb08640e282d92a7a0a9abbdc1cf038a0be4757577985164942bbbc8310da15dd6332949aaee71984a13577182b23c1aa13c3090bda086ca13549b89461bfc95252b984f251fa162c2ed058915a623092b90991159e2dd827085a7148c2f2949a858b086433085210b9a0714396863919b21ce43a9927d27c249b412182a105a615a42b380c3058a0c24993576f8baa1b22bb6d17b0f955dae2f783950fcd5bbe1cc96eeaed31184b6882a2aecf1acc2c784ce8d07040c0a582ef0d06133c2ce85992ecb34b416c57638166062abb0d5331e0d5d7e35886b50ba20bf44ca575d8bd61b3abadc55527c15d660a58a06aeaf0c24a00575590524eba97dd2fb0d695d4e10d82d88fd715845ed46838f6a1eec90a879d0e9a49f423082a305b21a0c2cd87eaad6f0bdc35a537b8cca128c3d287cf08d64decb5b57518b821fc299bcb91176a0e6499b574facea5b6c5d9574d84020a4221bc43708111cee3d0873aae975864b428630ae93175436157478e160292ba2d20322755d0e2a891d1164552ce2e58335072e17cc2ea913b0f6e33643c194b323a15d06a498341070a18aaa59c55129655cfe786911b08ba43dab9ec41524854f16401920b27895bee8a996faadfb10c4b7e969cae77177c2e193deae73114c8b354b58ec220cca5a54298b3650a2b9bc1031e195cd60c58187010602d2b99c4d921b5491e2fb9246ae6342ec856845d1dc55cbe595939516595cb61c384c6ae570e0c24957298c82126ab60c52307325b02b93d09b2e4b543c78657239f6a3c340b28e14ae4313c436e571f894629a2946c14b25195c7691f971aacbb10c4b2e56fbadf62002b8dd1672bd15a762eb84312d3957a627995e8ae3310c4b8bc39d07b55c561c28340a6374c6c087571381125ad26dcc16b1b714c2698484ca8f6310743d89166ad6358841c796b0ae23591c290970f901a5c3633386feae1717e42a454218cca5084b5b55f5870e0d023f7c7ef2be95c263f287c4ae0f12a4b5dc335260a5aeab82c55127c95c0e1a29220ae03014401256ff8a46179c1cc87f0a7b7148c9ed56fd8e1e1032b43c4e92d0d5bee2cd82d2adf314bc19b542f897650bab7bc603081d5a1e2179686adeb19dc2a456f3893a1182b78c3950fe15bbe2f787f0addb19cc8c356eb829639d2b5fd17b247e052cb5f56e982b2)) (q (ReplayFast.packedGroup 6 0x62a7a7cf4f1f65206640c9182afc7006405a57e1822e006407880b503115f7e33f85f127ca18b43158549051e0d4c22757dd8716113abedc6dd226618ec2d0914cafb35334359858d0b1e4da2b21c5f32c864c62b85c67b2e155f5e22183dd07aa513c1cf95bb29ad5f562218630afa31ed43dd880324fa166c16c57cf88621022b1dc2ed15314f7e034963aa29f180493c42db85b61a049ef97d127be453c6bf85230a42199cbe784a31aea140c9c4868314115f3e9ef914f0a460b6c33397cf0d0627cabe8c199097a12a46ba53df8cce200440793df033212a4be4564789b2446a9efc6671002203ca4186670dfe1d2c16d964727be27c2b23c2db229e199c37f874b2c8e5f44be9c5f324f1591e3338801101e591abe8d3df13e95f3e2fc9278a29f4354333914f0a425f3a8a7c2db21aa199c8a757cb833212a4be556239afe200a8a7c8010dfe203c3a593df2c4515062a0914eaf9b02cc8be47ef872a1fbaa58c5c10ac252fca588780ac77018422854c58bba156ca6242dba8420b6a3c0c5e1083a184216dd0d50cce0b6cb1d93a714210ed617886b485b70b6c0cc90d50cce1a0c254866705821a2c40788010a42284216dd7cd05b613940d486670d06199c86a89dd072e284429085cb10061e041da42dba1aa199cb6d97d1144a0b6c57857d1a1aa199c26991f71afe0bac401876123065f4216dc30505b55f4634189b6af9b435433397cd2f9f1a0c50857cda1aa199c29088010dfe203c3a593df2c8e287ab5bd6eb0f7649f4bc58a98ac77052cb5b8825103e435c40147e9872a1fa2a62d4c524cd0ed6b1d8335093a0ed420a851caf97199c400880f2f930b0434557c789c652aa925c5c524955ce633f9738af8b17d420657c38aa2499abe0c41d0c2d5efe060925eaf7b058423053cd8bea4f3220fc41f07d14d6e0a5935aade3173cb7857bb8b5e0f7abdcc2ef284d5ede17682ef132d5eb620e8421169d5ea6063925ea91717aca3d46e98872522a0e3c6e9038d44fe89f86d0af03010c08992b2aef70bb4177899aae9f180cba7577786f61be2bb4c1a92cc55d7e1458dccadb7110cb6d57598ab62022ba7c0b304dd5d0e2ea9192ae730d6c24d57338bea5eeab97c5d50e855c7610c971ca997052ca655727860e1ee2b90c5eb0da15b262f696c891b70c1c46d571f9dc63aac0ae81691d3250b46d85617ac2e050428c571d8bbe45d2b8dc5a70b5e18b2b87c67f0bfa152ab7ec06300c20b2ab6dc5d72ef1585e28c96170a355b262f58abead57110c31947558a461d52b51c4dd0a3152b627294ad0a3a12bc94956778ae619fc2f883530a9159d61459634ac77148419a96c8a79313849e445278a4e1bfab11c681058259dab06c2791325579e17c953f842e09e4b4c54e5873a5bf216dc14b2d465aac16d54bba7ea2a02a54c5fd295152d60a587d6a9070b04b3a5481937e5e0459148dbac46236a9efc2c11a47040c17782a291b74f7c2cb88da921b0cd4a41419b8e9a0a820ccc1990cce066c9cf948105d6243450282c102060a8c3a584d91a452436a40819b121a4e24175975f104a1d34160969b0546148c08189fe921b0664a4082eb03364e7c333868109b213c425e890d104a207c91f971b094635b4401490d8cce1acc8ab858d132a2434534549b85960c5aa40c19903364e7c33397af09b25204a66975ea90329fc502810305f23b7a86bc5992755066e0cd82c10332435c1808a81140e5ebc08182f905463194b86874aa8770184148419b8336435a516c1452475066e0cc943b06025ebca5a819929ee073ca4d819b145a5204567419b8cce0c2c0cd94e513fa529453b54b583320c04a7b81cf28764924a99949b0bbe199cbc654a582060be476c549b94f628048b18bdca8770c04a7b85d50d8a451432181cf04420b8ca99943b0616518e8548ffd053e3bb2a1dca2d159e26b4081977a9a475c34691950f18e950a6220833907ad4e9e29093ad2725435e9d390d6a7ff0b0417e93fca76714849a753a789b2436c9d397271e1a0ab48c08f40a74f4e540818a04a6b30d541965337808601040c150d797ea281c5edc2c1275e040c17e8bb1a7fe2092405c4c7092d066e18594008333199c99b81990d024ecc25e819b17c22f745d89287094615fc5ed953f0e5e435c3ec880f274e5b7a0cdd3b30336199c0cc85211002203c9ac856110161a0c4f753b3a66e4ecca108be0a767066c33393370a42200c3b087b52766508633e9720a767281c0a584cf0b3a0b641798a80a74f0aac3464d1785de345a9acc68314014cde0cd90d58cc25eca6a0c1031ddd345e1838661296a50a4b4d41998336199c0cc868313fe27f44ca85230aaa29762e694a4921b040ca4d4909843245d240cc1d50ec24ac415b419983364a1c0cc86670d06281a162c1032ef9066616292871032066c18386610be224344018761291a06642188a7714d24db4527419983321754315855103360c1c48682c10cc22422486c681097a14846a084a3176124264008803101e1d84346948d2e3d206634084bd03360c1c33084f521aa128c3c48b80858b066c18386610be21a0433f82c527ca0d6c2a8854f03a60b0415b875b10321a3424e960d28c6345a162c6610c0e066c3c48909121a2e3c1628a5c8f130c1cbd243ef82061bfcbd6419b8cce066c9438b2507de) (q (ReplayFast.packedGroup 6 0x1d945168b2914fa2ede0a5870497270c148c181d51ab6096a56ac64305c528b65ef8a2d1726492456a8be503aa51a40f38bb714fa2fac8144bdf97be28b45c99469176e29f417182e50c9616c4a7c81c51fca2fae17c8a02844b0a4c112923097270c045f88a7d22ae207c8968825145a2edc5c9864b0cbe48c41108ad528022fcc33d93b517c92e4e1808bf114fa455c40f912d104e2e4c56a8741176e29f49178bf30fb64a1c5f596e117c92e4e1808bf114fa455c40f912d145a2edc9fb86d317e50aa617c93f5020620943a682a8945b28b45f9814514fa1ab49cf8bf10ba2280cbc282dd299e455c40f923f172618ec324919e972752dc26783991725467e32c919f0cbe2f9429195eeaf0b4e7c5f88a7d14060bfc5db84d92145533e5db8a7d0a5a073c5ef81c519ad28b65db8a2d0da54e1e91f84caa2ef44b491f917723f1473e2f391ce976f5e145f88a7d22ae20949da8be5299e19b43398bf3270e2edaa67d4cf14f95e169cf8bf32f0a0c2c56a5785860253dc1108a0314fa502cbc28bdeb087040c153540b821254cca0558418b9e4d7ac1fc07d004960f6c0c8bf3093e2f5ac1dc1870106062ac1cc4332a615f3e1ce97ceb06f0b6c5a054b18cc652c292dc5f324b560d631d8b0aa78313ac9e047e98a42172c3f49120a2f319948bc56af8bc25abac19c38306bd60562909814b06313648915823b0464742c17c62b0c5a037c227582d8b760f5ac15d06b0a5e3f52c14c4e50c8218ec25981130929609e16d8b42a6bb19949ae582585b62d229a2d3450d65608e40d92fead5f1584b5758218486030c11e581f81960314120581d83520c5a3d6c7ad0855114e8b384532eb9606e0498e14b03312a40cc581799b24742c0ac5cd104552fe330979d282652fac09c66b13ed604624f846091b70bd446d580f860e2aa2c00c21722695bbe10d96eeaf670cd42314dc39b863f92915d22b0da11e1619a878527a549de69692768e8b0d0c2a98744adbf127c5ea562586122b22b05c81f225a47cab00c66d2f65569689790faa90719a4947538fa39a459a942d215106e4a128e2c5c9242545ae2a988089bbb10743588ddd22d531fe06f8450980331fc8e84b3d85220c6a59cc14516712cee6ee86b496735a448e292fe88530dc42144b3786aa126a597c6630b86156c96c4b258b865b7ca6186b0963358942654b0b89d61b7257dc55b0aa63002552c06900ce160c35247d3a2761f4c9e94a418812205e1c08360886f08d470a4341871a5692192c39724190a1e40b8b25050e13a4552839916150a1e59d8817164a0a1c9c78afa850f0a1c58c83a914822ce41cb8aa5165e0cd4a418b3d241a43e42ed85eb0bbe204c1a08325161610dc59b54839676196c33a916121f12a9640b8b25050e2c6427584e9167a600c5854a41850e2c642518a4108be0cd45974a418f3248fc89d49c38bfe49e2454c5d30126472240bc2871632205ca418b0b115217d4b0084f3167a19ac89d8397241a1ed491f85ed0f4a1efc55280b3138611ac27d8343082a5ffc2dd828b04e1270eb0082871632520c58584f3167a205c89d88a9072e483452087b70e72162c2cb85f5167617542528b390cb645344e182eb01265a64b0591c8ac03520c58588a90bea2cec2ea881707522904b0089c29153205c454913d0f8122a659b88170842520c5858287163244ec90a84fb106e5e5459e84f31152129459c574f89e622a2a41c817050e2c6489d923f0f7e105c8b54817b00248fc1438b19301e2cf4c09849f2e9e1e8440b948330222cdac09d3c309e6459c5855811850e2c6459c8665297e2cbaa41c7ed29062ce2c07d801225a2cec57d85d9050e2c6433592df0d9e494c58585ed166e10c4bbc8aa4b0030a1c58c849f0f325d3e8b989c296772cecc00881f2e9d6006c008b3d050e2c64c06c66b270b48fc9c2580b8b2a1322c00cb3b30021ac440f923f22ce5e7c5855809883a170c27d8ddd0d61601e2e19212b00b0e64c01c5eb24195b2e33086ceaa535b2c3da533fa2ce48060819528850f4cfca108b3d050e48048b358018ba22902ba7d1571481582e20a82770c615806ba5924ca67f2c2c2008b3d0cda0a1cbc6512b8716102a469d18126c51dfe1c6933e8db3207c896922e850f0a1c59b85df0bc62cf497e8aa4850f176c1438aa50bda2cf427886d8850f234ca2e88d325fa2cf42f58b0b016613bc7be8afb0efe0a1c0f192fd167a17ac58580b309de176c20785bb05165d3a143c8d325fa2cf42f58b0b016613bc7be8afb0bb60a1c3bfc415028a16542c58a411386024c266877f2dc50a1e14380b3081e582c2dd82052e9d234e97e8b3d0bd62c2c2ed88d111a613bc059828b04e209ac0c681bb044644acb0057ff81661032130c201037609840ef57fd80e20292bfdc65b0d855fe68398ecb08ba41aa7d8cfa51f621174755579ba3a20cd43c24751af361d42bfbc09f2cb2089c17357f58032018408357f3a69644eabf8c2f91f815fbe06b83d48337455c17d81c5033620929cbc221272d5fb6b60881eaca3594440d9392afab175cbea5429873e50a2badc5cd2eb5491e3569246adf30dd4b7c54e782ca539a088c05302215c863359720ae33175cb8c53e18b9a4f82bf5d1a300da01042054fc18b9a4f840e28fc0afd3175c31657e78aaa2ffabf2d73501a2) (ReplayFast.packedGroup 6 0x14a4b3651b59b1635342978ce69d0b054c0aa91fa8eff626c3bf950b30da0844742916d0d36543ca934c61b0d22ffa4b6d87916911dfec4d869b0b4618fc3bf954d12da0b24147988728e525b632385ab0b66194c29480430082011c4b6840d092e247493589328eff626c2bd877f0d3614a4296821103c616ac2d18631232660ccc4e8c610a52010c4b688bd2a6e07544998cf5190e119c6774c61b13662742bd877f0b56168c318844b0a5214b410881e3236a462c4b588bb03aa6174630589d8b5614a4296821103c654b62da826c8eff16aca9685b50a5214b410881e304da1dfc5f08551057619542d1863f061a45341708a8117ea4aac7e0554d8a5255323bfc77f2a5955361c6954c8eff14a4296821103c616ac2da826d313e0a2c3bf5867849a343aa39d14d28e554b6a9698672a5a14a4296821103c633ec67381d5313a2b7ac33c52917f6619c548589fb13654b434d85b50caa168c31f951d061e453417098759a7261d4673589d838a28d2c4dc5290422161403482cab13362645a482ff1395626617a82f31449625e39e8242aedb4f84bb6948c91cb6194472589581ae624eaca809ab123227c45195a2b11f0e3cc4452c3a58662360b2815b18b5622e108985ab113083c5f258878b56168c1868630b10b16ac2d1929ab0eb61d4955c2fb2555620e2d585a30c6130062e48c00aa4f549c63e4caf984a32cc1198caeae0314b429580592e014d169a28688b10308140f052c3a5863172c3fc2012439333e0fa81f9199d61f6294852d051a0a2c0f04c6b99ae346414e8c6ab0f733ac29d8d1c99db33342978cec997732ec657566dacda3012c3cd87515320bb4669587784f22bc2c3acc05038a2a6266fc29d19bd61ce6738d0f046630eac38cce71a560a7463e586f840a4872c36c52900ca018c2c158338a5214acc19566b8a5259ac2b08553181d59ae294966b180561ae3078d0eb0d3071454a5867838a339ac32c219038a49b496482a09a9333842978d48b0c71a841c792e4aae703c4ab95861871e160a7f5c29b053a3faac2fc38b08a961760818878b0b70e345f258598206288a9f4c4b127d1615e0818a24b0ab16a42d8862cb0a7138c36e58518182048c0b28194b09f1984229529787164a5ac26d01120f608cc70b584b9efe372c1198f8ab0930664501584782e6448ac22cfb5223613e488a58018206071475c5785a0e240141198e0eaea300cc01880351d72376c0b28f7eadef016c02c8033006a017c43c916312b95b8627281a92e69574e17c887286770e2419d54e18cc260649c294e097632ec435955a38af615f403654f99f6a05940ad8f0d020a3dcaa67c5a12b455016217840aa77b445c88483e51d054a1620e9116a4c7015c02984bea48b17d40238041073a498a91dd33b0f81474e7078f6d02be3c0a816c5eb2d9537be2a982869bbf17e433d96e69a5f0e649064c1587020e2c20444e789ce4c2a609c5712de9301e17e9488979f1744c004ba58702151c23f802106b92cfe6ef8def15cf080c0ef4a938086011c24d4a1b8b9e0cd49b94971866a3bca4b7c4671e851c6627781868da7011cae946b781ae037ca2f42e994361b4c174939f167e052c26587bb24fa1c62174cc1305d2485441491d285d31b4c4b78b3f1436132c0a282251526533c2e882ff05d24e245738c0703ce085c0ea902d0d6e2094a7c881e92df5e4450d46d392de286c3699791167d25be3698b3f250a305238cca1b02965e2c54946d38e32305436988310dd61adc50d8a9305f234bcb704719982a1c641858ae68e3330544b8896f04422f3c922932f29ee0b943258655052a05540128c15277a451c609923b04421ab41628c1509ee25c44b7975d24d21b3c5d28c070bb647749148357280a0a24bff85490bb21c62922d2450d6d2f3e16284f7028a492417583011526304c2e89213105a49a45d29383180e34f45e74c958732132464a8bf0a10b20c48a99084adc34ef440054f9a47e533c9c48c072d822e9420096a9179d533e2799167174951a68de84928d6f0bac18086b718252e4e41b86d28de317a45c942c59406286c54986f1058a2cfa5fec21905e62dde0a59626858b0bcc0a582c517f91bc637894cf29f2304c336822112e225bc50d8b7724924cbca7b815302aa51a40128ba5074647742748603016658b4209828506ae44c25bbd4f91826533c3368a9322ae207c8968b772eba2e925bbca1b1526455c413873905fa06a48ee84e92d0e02cc13b830d2d0a2ddc0c58093230208ec6f9829d1b6153e650d8a93060247dc5fe86ed16ed533e37894cf182606a4180831729f20c62b19c20d05211bc660a84eb0de153e610696fd0521533e573922f10621bac8e9475b860e5bb235bc75b0d6d51ae1cc916725f20fc2a34c5eb233f0bf492b47e182ca37d23adc5d115251bc69c48c07261644cc36e8ae70bb617fc32f867d174a2f3c0ea8bf10fb21f848a986eb0de21d6c8cf8b3f273e304c8e9d1571525467e18291d323060adc13b82eb2c6540a61ce96f69ab70dfc1b04bf38ce6200a5f8c66f239d2fae8bd9182903319c440c49218a5219fc1ad85fb2e7219642a7946b12412ca61d280b1082529f6177927e945b1484ba84a03945a2ca453e92152f22280a3e8c7d105b12f96294858497bf33649f04a7d940628b45948a7d05e6))))) (q (q (q (ReplayFast.packedGroup 6 0x50640b28cdf0d0a21be4378d268e8f03a46a68d812a36555c3a3954f19e6348466fcd4d0a5a549403581cd19bd33ce0748d4d1b02546caab87472a9e059406080290c8e18fc35198a9006e194c29484f91a3e1a140fe956f2ae23544a218703093e4b3ca928c4f00ae01acab9952f092e33cc5e45571a25e3532ab7c0e902ca35346c0951b018255c4ab7912f1aa155be03980290a56510c381989d012d1d1e07480c1005262a46a68d812a3614aca92833f225e01a41d481052ae201cc0ad80970e061d1ca218d5309f235423a3c74703fa55ba04cc70101313336223986c98a3025caed807318a233346534cdd984e5504615474783fa07dc68f954119b909fe0cf874704fd62ae01f803d19dd62a609598a78252348290ec1e9243a338aaaec0c92ab955d66b995751aad32266758c891a31629686a89bcb13b0ea419f40e981d23324c4e8c56b147141c6c3589f8a5a14ac020807b004a194c32a817502e203eac4ec1791b0d621e02092928ab318acaa540e98ab203a46a69525070a14a41f191bd0a5656ecc43962f0c8e18fcc52869d2a25621e6b283e51aad621642790d510e14b360388280973351cc49140e98ab203a46a698871a9a14acadd80a30b5616cc966840d1aae16ac2d1852913ca2e644f152cd8b5616cc2d18529237a103ca91862b259a552a074cd4d01d2621c6b452cf8a560cfc6b083a907a2576c6174d718a5218a497240e98686156405185ab0b66105420680e91a9a0d0c29595bb0a5227944f185ab0b463314af1855313ce37bc31740e99a9a62746a685590b660d0c2d580a3082a1034074962f02e6191c329849102de324c4ef40e99a9a0d0c2d985ab014610542068855006e4b3c07486470146194c31f88550caa00dc32692d70a5656ecb1781770922277c6b884a30d3a27a2074c3430c8e194c295962f01d2125c4ef8c93310a141c19f89e10752127ca158c30b10b35bc2338c909f4f0bd43594b998aa618ac4f345599a9a62142ac8b99198632062959558973300e405186470b5616cc295863f184a00a496180b92c5e330c660951b225e543c7d38cbf081a32f419f95bb196a1a8c1f283a9198a04b43428b988ab362146a6852b31463604b17951b225e156464095bb314a627c69c81631875627e323863f2a1e0c44350986baa6a0ba4654cd8b30d635a2640cd4d014636048978559190216cca8d85ab081a191c6548507313d32a663b815f18693206897962f0c8e194c2488177092d156661180b9005235346c0951b194a00e405185ab0b66103465183e50ab254946a680370c8e194c32a864d0c7e015c96b817719511566651951b194a58bc65383770c8e194c294852b067e56ec8c083a91956125c640812108ce2e0c2ac8b84b14b16ac2d1862ab1473534c4ec0d5313a3602c50d1690ff5627e36d84f4b13b0f44050589b8d4262662d585a30a5215fcc448630b10b62146c3566b808603c4b355887870a5492c42c17319912e662948ba1173215662a98559084d61f6075952500d2041ac3cc707012961d6323865330df010c0238496b0d3039c087586784a20a02ab3c38b2acd618e2d1863f0d85616e06c83cd014133360208ccc9ab714a42958d5ab07f0f3426b57e7b03212b2b35c52d0a5600c4c1f563b8402099490e552d80f64b82a8bc2751bde09c2643c5ab0b4661f4643986f0c59321e64385a30e865de4955c20530b5321e323863f2a16321a6a2c5550aa60ba2658c2c11489321e643869e9147010402282748eb31d646958d45055614a42968cb1114547be30991ef291132c63ac8cb11b164a662d585b50a52321c136828b23f615fa644c2b3191149aeb778826a3f7191c294863f30c61a7a6f7c5290a5a08040f14cd399a601146f748bd917a32d26f7c5ab0b6a4a64669c65524d53336019852d0a56020c075802499631d6432385a30c7e15443a1869f2cd5322e0ac8bb0990f14a4296820503c52bae391819493134aacb1d8b4892db321c64b853b191523962d5952c917b545c65848a383ce33ea3bfd89913411d663bf8d8b2a161dfc2d585a30a5237bc45e87590c5a302c0ea954118c233323acc8bd1bde619c15d85b50caa14a413b82e11146302c5a186710bd20c143ac48a3841a5f9c0a082cb0caa619c2da82e104ee18fc2d1914d0efe0aec2d5862b051e013c1c5929312ba262445182fb11c922f66f78aeb0caa619c2da82e1041a09dc31f85a3229a5f9c0a082bb2ad225b416588bd17fe2d0c1789865152922f631f85a330ce4534bf3877f0b5618ac3a1828f009e0e2c45e918a95d737bc31f85a330ce4534a85877f0b5614b4316966b310e2bac1639879039a2d0c1788c6119a537be31f85a330ce45348fd85b50caa14a4170986905e237bc59a58699a72619e3bf8d8b2a1661d4186877f310a61a467d98671a89621e8fd8c16b0d314a45728aeb0aa62b7abf3c77f0c8e18fc34e98692fcd61d62d585b530e961e62d585b50caa4cbcc3ac30d04d961a6296877f0b4616ac316828d039a1954c4285b505c218fc3629874afcf59ac6c54cf399e63542af1d5e3197959aeb35852905d25f9c6055419a8320dec1bc8d5ca83350646b9551b8a56546a679cd650a7633caaf1ccb10a763312a39d4731b1555362e495e32725542e294852d2a0151ce67d853b1ab149ae742965ea3f7) (ReplayFast.packedGroup 6 0x4e24a558893050e2714a5889ba90df196c4e389c10c8218ec2a888e510de272c33088d3093a0e3c351962100ce04d43438585093620341ad912d2eba26ea469c55111ca190431d8491092a44bc46948e58cb6271c4e089bd09464c1c4dc84d3097a4472437d389295615fa351c4d3260e26e2342d0eb07ca4392008cc99181a21bc60d886f0d461c3cb0c83cd11ca1a8c4379619079a02dc04d801125ba1c3c4b68c0d006214b46b58afb1bde2d742088d5b0d0a34925aecafb0c8e18fc1c5813f25261a7c22a818d09de563a4b6c6a310de58641e6870f181a0c4c472cd09017a314a437cc0d0d4625b443788e50062627a437c96d181a14b44378d6b06223452437c6a30e1e21ba4b6cc0d0d4602dcae0946691cb0c4c437d565188e02fc683427387ee09ca351cc3b0d46030c05c8c47009632cc0bc8d0a8d47239443784111ab6012c074832f0a522bec3518def0626320c6608cc52bc632f42338bbd2a8232ea351cdef16ba32641588cfa8d0b191c31f86a30d0a25b25aecdef19111a16074832f056233bc67c8ced08ce1a145e044118c8e194c208849692db34841588cf491cb2d7461d486f987603146b4886f1876030c05c80b70716303409f896d188e01046178c2108aa30a4613805d001254bc47280b49853191c329944b02f2126a613c5ab0b46568c3164c2192da30ec06180b9188e0ffc685496d981a21bc61d80b912da30bc62b496d8626308457d8def12da30a46138c55189614ec6224c299bde00d40198c2930f60c4462f4c2999f20ac46944c2195f614a46f783131842309c01a8033128e5454074832f0a5e33b4a8482b11909309e0208afb027e0e2c32386530c7e25a434f944b0936621c1ff94469843310462282b1189130360258cc890df30ec025886f16ba14542878cc296bb03146b4486f98760314323865310de125c24a84e104e635a2437cc3b009621bc6068c21184e2d7464185131921309e66085131add3086074832f0b66168c1ef851319912d7606180b9009603a42948c1b188632cc65e8afb2c76119caf18b5d066a2ef260dc5131b01303661d80c5009632fc6b085071ac521be61d80b9018a14a42958d5b06ca313c2028d6288230dfca9b404b809603a406080bb10de3034aad8c1b15f658ec61b8c29185e30b4190853b187e30846318c2301ce309c615834b082254ea615cc2f185a11942338c35186214241c5813b097d309e60680c1187e3084025955b0176306c437963b18522bec61b8c2f185a14ec61380e90642010405b8c1f18b6119c618838b252a0ac46154c6382fe30d262dd5c50ff5309e0748529006a251c2978c26987f303406080bb1836060461a4c0d8176303462b4c2f87f609ce294852b04e53036a96886e95f70e346b8492986420d1a437c0c71a1d03a66a6962f01d11e5e1b586fa8e8f0dbc37d40e99a9a14acadd80e8833f191c31f989a81d303a40f487470a5a0734a858ce281d31d1c6a68d812a365064074852b0f2e35740cf9559027230c40828ca72ba24604647419f8f2e55c46a9886f01d235346c0951b1aba03246b9852b2ada31cc01594430e4e0cfc1e8819f186121be6a68d812a3603a40c7951c8f2f35346c0951b01d224a407487970e8e35346c0951b283255c457d886f025614ac606802b0dea2ccc19f8d4d1b02546c07484f92aa204ac1d483d1185e0594ab795db02fe313a606c0e90f2e13e43a38d4d1b02546ca0c957115f604ac15d852b2a9e556409c833f19e6303461783a90dea2ccc62847979a9a14acc4e8d4d1b02546c07489291b023534a8d94190e8e55c43cb8afb01d204ac15d8c631902303461d86f51666314461f8c6f235a328a61fd51b187e04e40828cac987f31c462d83e5187e05fc63b4c8199023532631cd811a9a546ca0c87472ae22bec074812b0a5600ac37c8727033e556461d419f81d205940cf479795f603a409582bb1a9a546c01b852b2a4a0cfc02b806907a2556c60686f5009a2ccc3cb84251aa230bc6288cf3194a059404b95db0002313c2339573191931460ad95a8981b00b40148cdc95f7542cc554929816e5574aad807b2b7121be6a6912f01d235346c0951b1aca0324aab812b2832355c01f886f186e00a46288d2690df35346408d808e8f35346c0852b181a1d1c4379559186d21be6a68d81181a1d1c323863f0d4603a4c54951b283214ac19f912f07520f446168c31185e30ac01f868509f2032450184d31252460460f802b10de554c57d4929985a00fc61886470ca6125c610846712521eba606c52d03d230340fe81f7039a3342606c1e90a5214b469481ef03c633e23a3c74701d262a46a68d812a3650646068c5101d203040148d4d225e57346ab4c5181d235340b2815b18f261f46554c0d81d235346068c5102ca056c631987d193d31466a68d812a3630343a380e9018200a4c549419225e573468e4c0d8e8e03a406080290c8e18fc35198a91a9a3604a8d94190a56337c6068c732a4a0cfc89780690752354c0829443194e1c0c0ad8c50981b03a406080291a9a1a14437815b02d244bc501951b0a56549419f80690752134c6798afb007e54e48c08c6e95f714a40268797085610943058afb2426303257dd31f15f533ce6388105194921be342886f01d1337e3a380e9018200a4323863f0d4662a46a68d812a36)) (q (ReplayFast.packedGroup 6 0x2ef61d68242911317c460946df8dbe4edc44448658206219247dc10310a5206e19a881a9113222444d8955006600d4c008872911332fc47d865b060245342ec8889111a329c4764889997e23ec32d8301229a17643628033006200dc6718335177a2254420888902063b6c6d4816903523a825dec30111f6196c8a685d919c60cd401a80371779338e0198035110a458c4294cbf8dbe32fc465852111020714336884d05f2337e08193a3054d33762e68d40998719b4a6e4889910a181c02c803700be222422b842121dd32feb0086de91b719b446d4869820621a265ec5df0c2532ee2ea97fa994f217c01980310206024c6d8481ba2ae206c8a54ca58ba64992651c1d32579323e17d91e29913056c0ac8db098ef4eb48ab4c6d85821a2247dc8fb276e1b7a47dc8fb113231b447d8c8f110a176436f866118ee08849384c7791021a0c42048fb991225f464788fb0dbe31dc4198ca298ef1f3c644897d191e23ec36f8661186a58c434598192db631da651c031006e5e7481689752e32246264fc66d24ed322664786df191225443308c9f0602217c34188ca993f323c644895111da176461882212289322664f8033006a458c64f8ca5038a322402d805d0596328a652d1f710a5328e02d8033006a017c26398191d6a3fa414d8fda993f322436f8301193e43544264c9f806600d4c004c89838a3224180886d11b232460818c409913322417c886c991300cc01a8c891d5d323e6368c91191e2264376886c991f0cd402d8033006a00dc02e8c8f05b6220418082cb05823b3c7ec829f20fd323e19a805b00ba0b2c01a80370582323a648c05b00ba2544165888d0582217c01980310126040c6d14c8f838a3f62646c031006a00dc7ec8ded04664142644c10310d9321604981031b59320e19a81c51ffd32062f5974498db30d402e805b059600cc6368ed698ef25542b0897498e700c401b8e1921f60ebc88c4c71838a5942637d14922be40b2631c28b23b9317e92e914a98af156c4a34c55853e0a749a24c53838a3742627d159227531262e485c31295311e2e796448dbf1b7c8cb8c2c988b39f42654c438b863772470d85d10f2256c02e96f718820c044704c4185f2052cbbe4c2d985a21e261fc033006200d46d682331d6d30b644f805b00b200cc01a805d00be60044ae48c5866a024c6f246df8dbe23146164c3d80b600cc01b805f1b06448cb9f91b7098523466d28e9d02b63a4a463c1291da1231636f88c5118e453c50148c7918a453c0cc48c580b6017c27b84c7187a30fc46382db00be003c232835d0952231494388d1068a4412463c2db25fa231a61fc4f3261530f602d80590016003c02e805f26164634943867d2332258c1b081171256127c2798915068a40fc79a82b3219130c616d88ca8dbf30c436f93f700ba1804110800d02fe09d494381e2986b0b044be4c3193020b0402e805b05960884019887930ba3b5461880330062368c1728ecd02e630d2618c2eb060230c44c34c3582d23a6a618c89f0ba22ec2616c98105b62382615c5d1187930a603880b930f25ff2610c5210fce1cd49364c1b8b960714b444c0da7c20bb46bc4bbd838a40025aec6ed113d25b62e1922691cb0c84026877d28660d1a449c0d12e9921be10283830a8a160a40ac153052a597a38ac71503291b8686a8a208c7b18f44df86e1139620544e389c130324d2444989b8902b20544e2865b13921b844e589c12c164e4a3dfd02d10661d163e797c88dc318f44df886f138a1b844dd841d22ce48fc3df874525e6271a3a2c65b0e8a2722370c6e12e9e271a370c5ff138218f4c0c886f138a26fc31d96bb13722394370486f8c761f6a3aac6710ea91aee160933c8c7b18f44e5886f1392196c4e389c10d7626344e281c52c861f4c4dc486f8c7618f44e592ef13761d168b392151052455c4c6463d8c7a271c32d89c913821d148e289ba8e8b18f44e3865b139221bc4e289c10c8218ec4b69383272626f441384b12792138493d82870e8a12424b6c9b9304615442a9828727ca26f433593a690df18f44e388159382196c4e485c910de20544dd486f8cb627244e0898d05f64eec4dc91572e66209c2a88bde902b4c7c17d898c8c7b2704340865d0d7627144c6863d0b9a17d42fb85f113761af414382172eb65b043e546bb8ac226349f08cd90d472054b18463d938226342e681c50baa148431e86310c5a464cbea844b0aa252544dd89b92e8202848e885eb072a0cd43e58dd31f9608ac3f3463d93821a8c4c685cd038a175436482eb0c7e18f413b967b05165f5c35e89b9042e38d49e946a392da1a8c437865b138e1aecc0c89c10c76447c2aa8561050e27142f888cf0a92072c89790090a5e43ca4b6c6bb0cb6271c4e09819137e135c472c5211126272c47289bd0cca200c3da916709e626ea472c4011376234e8b3969b0f69224e33094bf08a64e144e289bb101a5f0cb9946bb8cb6271c4e084d313721aec9b6913b137a485427084e3106e26ec81689ca8d77270426989b9066a1aec32d89c70c8218ec43786a311262394ad28490912727044dc83350aaa158414389c50be25d0487c46a390de1aec32d89c713821274449850f0d4615542b08287295e2712449c49d10de196c4e389c10c7626fc25e8893139619848938555050e4f9422989ba9127) (q (ReplayFast.packedGroup 6 0x216c42084a9038a40222c4c23700b6017c26383a7273e00cc01a85891196232446c92f1110116261d3939f006600c40058009006a052c0ab8f511d3236fc14e81651eba0c3c7a645318cca5fca1d3c02711c2227a11bc6a9004e1b7c004800f046e196caf885310a4216242ea97fb10a61d6445d8901109a172c4348ccb12360e9c2f78857082a1fbc10a821729b2223242bd4eb10ad21a629882372be2009c42989010b96162443c805b00b21544bcd80933121215e013896b0dbe22ec02c8009001e00dc02f80b512360d7c3428857227619e43db893124f621960ea8bf08d0b1a1473648578a0644ec34e87b70aa2605a429c2370fda162629882372be2009c36f805900ba162445d890112f221e444f829104f2215a2c4c531046e57c432d86df00ba017c33a92ef10a6160c34e849d10ca16249a488a490cb4d244734589846e19d442985ef0b11214e97786df001a003c02f85f910e5162611b86750a6257c432d805d00be160c34e93e9093a4d2447988e9287223ba298c237004e016c02c805d00be2574162c675161508de11b8951004e017402d805900be25749cf8c30846f1b7c02d80590066017402f82c51166547c11b85890a622294269829110fa040c61f8ec68a631b7c11b88b10ac2170401980370a625e6c19a815f1ded08de36f8027117608dca5988a4858b009c4298981058a08dca5988f6858b214c43684f7058a017402f85890dbe016401a80370522226413c885711ee134c83b90690a5e3f3a42bc031006e2312429c02710a621e442b823716ba240242bc027006600dc02e805f0b1225e42b08857109a617477b4857804e00cc269985d1e15214e42994b3066a172c1d486df00b200cc0188009001a00dc02e805f0b12215c20084e3016a11449c481e10aaa474477b8e051cde43b481e87cb10d221941d582552bd515562b0855512bd215e02e805f0b120cd402d8033006e130c42b856110d222444924857866a33a2429d42100ba017c4298589006622b4492885711d2158408184d31e1522b602f805b098601744298589094622b4c1a9318915b00cc47988fb0ac23c12429c2372f8e214c474939f0cca1a0c460489189463bc2446c0270c5a17cc44f48858bf219ec439d38909c60d74a7a484d804e0cd448048478b9a3082344c399271d1506184821b2519096e17981c50a82523211bc4d32589009e3448237004e211c2f6887304b622644268885060222b2442c65b006e453485685d9066a2212426c84d046e1a2412d88990cb6211c0138873112a17042f68033006200dc175829f229a36c477c85d90a5e221465383af28e9213612d8033006200d475c8ddb109a3fc40b58840909b08dc12d8ce31081096e4238027111a08dc43982170b9a071412d884c911b016401386df00ba0a4411b8033006a22347ea8ecb053e41741808ead20c92236423802710e6016436f805d052200d47a3487380b21b7c02e8291006600c401a894b111a09e47ea8ecb1bd6224414e905d20ae0c3c42f81651f151a2611b8027108e1b7c02d8059006200d402e868105960a4443983010d12252c44682790582413c7e382391bc51a2601388470d1258f402e805b0d020b2c0188035112a07141608fd7046a373a344c059004e1b7c02e8291108e48bc41987cf00b61a04165830b0cc251fc44a82c10d112246019803104720a7c6d04873804e211c18590d511aa220495c88ca846f21cc11b80270dbe016401a805d05223f52439d3b7004e25d44398846846f4edc0138975108e08dc439c279113520f60af8f58846f4edc0198031046e3b2c6f5889b0472417414e883d20ad08de02c80270dbe01741484027a76e00cc0188891004e08dc43989570466040c6d84957846e4edc4398033006200d475c8ddb2ea2057c7a88173202108de0138891108e00c412d8237046637ec18081c511960c2470142379122009c12d8847042e00c401a8ddb046e213601a8ff10602211c671885f109a32fc1848957284e196c32f875699c70c0401880351bb600cc75c800b0012057c0ab8f50997f211c426977310d9096e018803525b5009e01382eb04b65354651c05b00ba32364aa82cb128d2556019803505320a6c75c4947806600d47f1829f1dad096e9db80272ba62242013d3b704b6009c4aa483d806621cc081830d1d95009e9db825b107a211c4488217006600c40138035038a49b439b877322964f841ba89471faa3ae46ed830d06223f8cba88f7f024a07f4bdf4947806a3fc212dc891006600d401b825b29aa34dc7f88ee3215a07144a8829d0cc21174a11425b908e17b44488217060232344658309291a1d8ca1387410cc219a412d89511946251a646c8470bda224410b8301006200d401b85cd197e32340e28c211bb60eb48004cbf8dbe00340048891108e17b410b85d5060208a435485cd006200d401b81c518423f54673839329b20f6a646c847042e2304936830912ae1cd2344c035191a3f1c29786889123224444c8661111a14849a78ca6912322449db94d5113522469db889b0baa0bac42385ed06022204184821b2582509c3b186610cd21d0444c92bb112122b6440821b22e9211e36f887d0dbe22b401980353002211a653c6df245e21f2609c1032d492ef617d85cf0a420714609914b22ae209c39c8bbd0fe1304e3b9882522ad) (ReplayFast.packedGroup 6 0x221c0e28ffd03a20824446c2070629221e17c89c0910b42a4a7b81cf1ffa595c11890652c060b8c17286430b524532440c2f725f521f636c92fe90f316742cd936890e719fcb73480b8cb6014c023804300ae18ec320880a90db16842d3840c90d318ec32084968b0344ec97c858090bf51e48e1979490b73634bf3400f8bae222495e85290392429ca75800f04c246cca6c484d8aea4282420c00923150d060048340868f1c2c3bd80a7000a0d1a415c13b070e131cae793308ca303040648e0e8a7b14f432883e89043176432d86a5061a45323abc0b30c064d322a7c0090c0619fc1ad854f2f9a2ca40ee922925a6045424d46df818231422c4c37106f2439a2b9c251049e40da2aace511c8e093473245478b8e085c13c823c88a33f9ca4a90aa87d70b049eb43b39dc605946fd4021803a00840ab424982b646e211bc0d3287d078601693f88017056c005405f8242043a02ec15b2a86507a02dc42108322c1a02cc65b0aa2154c34e8677050d00de3b2927d242a20acbb34035801201b494a820f0d3d00ce00480df23124a5434f40318012010c95b402788fe151c0108360801f175c2f884410ae618aa006d4072d0a0c62005c02901825642004c00f004e08dc36f8033006a00dc943800b00b2002445b88a5115e170c01888b30cc63c4c62a90128013002c006805d0dbe009c94381e100b60022005c027250e002c02e805f0b05016e86f8259209901660139287006e003c005858900b200c44b1855312a100c6013805b001600c202cc8ef0aa623b2004c00900b21b7c02d80b51cce003402e86df004e4a1c0f0800900b2016c05a8033006a392c71f8e21049a0a7c14e8e551cc20c3472d4037801609244a580270aa221042aa82e9001e23cc02d803180b200c401b805f278653c42d085af07b20f7c28284548493002c4a5800b046e25d4b2881c51129003e02d82490016244c1d984211216016402f83a908a2009c02e800f12220fac48a85870ab631ca1f5c2c5004d0ece02d8249110e016c36f8249114e002c48985e3046e24642e7805900be0ea42288031006e017410b82fb04f20a446f390671a0a0eb490c424980b2017c005805b0752114436f8031006a017412488b108320a44bc2887c849309242e9821707660e54013800b046e0fac20c897522ae209cb62938912bd0fae02c800b0dbe0174148805f00b60ea42288009016a00c4410827907d608cc3ab8d949043174c10b805900161b7c02e82910bde0e5402f805b0752114411b8033006a3b147e68d05053e44d4b4987f7104e185c35989748767016400586df00ba0a4402f805b0752114442d83b30eae0924410884c8493002c11b88950492226a42dc00b046e10644ba889505f64eea426c05900be002c02d83a908a2009c11b906f09d61352410c03504a208cc7fa47578dbe00cc018800d006a36ac6ea8de7053a093c59f43b380b2002c36f805d052217bc1ca805f00b60ea42288009016a08dc0198031006a00dc7358d951c72386c72783ed076608cc14f87871042226a1f5c00b046e25d42f7805900be016c1d4845100121b7c05a803519b638e497f88272de2095c7fa42498b8a1ac420c85c50bde0e5402c805f0016016c1d48451004e002436f80b5001a0174413881f0f161f9430b86110aa21d5c1f58c4d06865dacb85824903c239123abc4190b8a1b7c006805d0496093cbb581df19e10e9e13c964a804f009c616405b804e002c02d8979113e08dc01389870dbe22ecb1c895a80b70e9c279805b0eae17fc2e1885b0dbe4c4c459884d11b1216e36f92350cbe19ec33a89631166148c0ea880112a21f648ff405b8eae17fc005805b00ba017c34084f305964e242c38589046e00cc01a927909b24264806829d1e15213618292728eaf1d5c005974f05d217fc02d805d00be100493c82cb124a24e426282c1094a421a3abc00b080224943ab86df11620934ba782e90bfe016c006805d00be49e40ef82cb12721314160849f20451d5e2ff94d3296e19d4005867b08020e9c624884d00161ac4412881f247e1d5c174892512961554a6847578016602c8f8858912565aa44b143a7801608dc4ba86df116e13cc9e1938912fa30d47ab8966801f1b7c006800f00be2212027d48d038a45ec3ab400b801608dc02785d70b42009c36f805b00b2003402e805f03be4af4a7888bb130e227c4ae890110b625aa005c00b05d608dc01383a7130e260444f88790ba2215e160810317610e9e11b87db0c76192c32397d309b230f2005c00b046e013c2d08027074e215ca78898690af009c17d885690b7085c2f48bbc874f08dc02785a1004e0e9c42bd4f1113d0e9e02e8237009e1684013805b00b2017c1d394f112b90e9e01a91aa801700d411b80270dbe016c005800d00ba0e9c4c0889912fa0bec0ef82cb12a2071478f9421022d0e9e02e805b0596215c02e805b05960b048414237874e016c01a805d046e216c42f8ff1053a0b2c841485f846e328a42dc237074e016c019805d191a3b8a42bc955128d214e82e8deb04723f52426c1991275210636f800d00ba077cb5346f184361bc23f7c2db05d116262aa8c56874f162411bc3a70cea196c9cf82370d52016c005800d00ba017c3f693c3250e1b6c2c185ab0d3a0a5c8db84be8b1308dc02d803500be131c2c4885f10da)))) (q (q (ReplayFast.packedGroup 6 0xbb42e681c527c223843e587d522f61cf416c824302be281a669c2f91491329e0b38dca98cb0c04601c4d72edd233e1ab832c913f0a540a982e28e3f6064984468b9d3e05a46d343eb8582199c34542538e3e148418083eb0cb645342d485bf22b64bdca6a939f113e135ca058c3f035253dc172864b062e073c0a29161058e334c0ef8a9514b2268451a8397066a040c2f196711dca094c75f489f87d60c04a7b81cf2492051438f865b22b64bdc9cf84d719a629644d083352d22040ca94471f86020fac32d914d0b524bdca6a939f15162ffc5b983971422502c17c81030126319438f889f028a492456f43eb994e4e7c1f58c030582199c9cf830114220be4508810307de3194a878d1287d7329c29083eb2f96329c0e28521273e288cc2c82f9054e23843a7874b0aa248fc37f91670ce619c45d688cf27ca303a1f5d39f12ce59a40e285212e1a1f2c3a593d307d60be44ee4cd5866a4c149e94cd3a73e0c044b397af116e2dcc50882f90206024c38f48b7838a22dc8b189dc994f4e7c6538a96997f5c343cc4ca7a73e2a2c65381450cce148440187b50995329e9cf83012e222a54651cad50d891c160a28704991b0fdc27a43898bca177c9df432787120c9c19e4c7382420db423397e698af17143f2969f0fe11eae09084ad0f56017a62ac0c52b791d7e0a582ef2c521d7cb5e4c518bc210744a24c4d8b2a164c9b44c49a31e2e4a61fc65b22e130f69c0937f269130d63dd927d2f1530c63368b93242a13242ca859926a130b61bf83fb2bf1309e23b84f49843052c8b24c0d94864f845984bdfa2de45324c2c2f9138925eea6a85d50cee15c4853830d25cd25ce3cc874b0206348ca48846092cf0c048fb42d785ae39d2440c14b110125962fa85d50c5525662ea8630887b10f4a98494fa2d256824a2c4fb2e121842497ca7504320bb447d89fa922f06940d0806c91f7052c47ad19105b1233e47a8bcd060233645e288fb17a6175436294d50be218ec0e293e12296154419a862b119e2d9422181cb2e6612f4c1e84f5200d244e13c968091f72f7c1808cd90ac22f5c32d914d0bb22d940e293d291eb0c0466c88f517a62f1447cc55327c123d6a6a8bd72eb62f12478c39f065923ae014802d005e00ac75b8d9f07a23aca46bd6c7281122fe2e193792f291c86175802f005a00ac3908462912f163c2644863a026400c29d8fc490a336dc70884671c11069e2a894d68347068c0d3806c8a6b20248fe92de854b14d4152885110c5220e404933b0fb121fe907874a81df03bcabe4863858a2562428c16d0cd2148cb6396dc90774d2c8b347cd893a0aec35247c98616244a29ac16d10a225ecb6e879d104a455c44b42a590c605b4428887f110623e43e69197130a5b6c4b985c10a6a1f2c3e4866923fe1f543a9912d0bca1b44016802b05560a923e6c8b50f9a13ac4c2866909ca13a44978917107607548e7483ba3aa20cc36b47cd8f9a0b144c247cd916a20ec01688bf125e12c43e689730886259a45fc8b50dae20d493d830b03aa1bccb1b88fb0aa225ccb998916911f1a6c18e4883805a00bcaa6487f82da21444bd85c918421dcc412889710a2455c4bd4851805200b40178851129e21fc47a91f705d60c0444b914b11ae17343ea8219312d21fe4288863129d214642888830cb60e5c014802f2dba1e7c3cc8783247e0ee42df85d3229a20fc180964110fd220eaf888ea90a357c442885cb0b9a220a428c85110c700a4016878490a357c4428888310c65354478853526065b72431c02b0602310445f4535805a00bc2a9853482db05b44314721ada20a9a0b6c16d05f2223a10ac66d228105b60b6888f0b9a25120b6c029005608540b687210f3a5b7210ac14502960a1c6068965005200b4015830105ca223c10a82a72592090a606cc0d2dba1e74b724c21805a00bc29b4c0d90c60bfc4474bbd81ce05425d8c1e503ce01ac011835e905f19bc1a285e7073220bc1f440098012309a5aec009252d2cfe0048cd2965300247424b198012568a369c0090da518d60048634960f0024bf5498780124f324c0c0092f0125f600494ac86b300241ac4979801246524bac009256525ae004929492d30024ac54967801253ba4b1c0092311257e00494e892b7002496a49578012505a4aac00925a5254600493109297002496b4947801244e249dc00919a924e600489688fe700243f9493180124a2a495c009252524a60049228924b0024902491b801246ba48cc00923450096004802480db002403649158bda239a489c1d511f523961b488e4922328e453282f71321242e6fd82331fe12406185980e91f72fc48fe972091ef07949d082050d4923ce0d18f9091df00241c5928091db13dca70489f8bc6227a3cbc03f0f2d0926094824880bb030402e425b8432096a474c5c12d5d239e3358b1891c3173477748d988ba03a2415d62f1055153e277854e91ab1ab49cb48cb84323032464c2ed30c923162e88fa691830e74c1c47858b961e1240cc305103122ee176977c916f172cb4448b386d224a2013c381004d224e1328892916302ec6cd48af8cfa614a456c45926b1229e05c97fc914b175ca14489f8b8e52f244dc663298922662eb97d6912b175ca7242d38cd20b4a3eec5dd0fb9107e2f0841e8f2f03243cb4891875e1b7a442c8852152) (ReplayFast.packedGroup 6 0x94c57e841d21a120860048b5310422bca0cfc00914aa067c51b8821ab7e094a0cfc19f05de263a2abca59232e28a20cfc00914aa067c52585572b7e29622abd19714524b043b292152dd6263a0cfd5bf2e9e2962004c19f1842338c51a94d505d625ec004824f0aad1ebe9ad814b09a1155e2908557133219c4bf9470d8f6a44ea2abc1032d7e1e64bd94009833e00246108ce3146a5354175897b03d6093ebb6948d0aa21d8c3b086a519b21d3415d8c5e83d714844c78a530ce234b49ad419f997600240cf851109ad067e127868f0af625eca6a85d5197628d4610800903d6067c32d831b05160a3c2ab96672e6a3eec49545579976002428184d6849f175465d8009049e308414681d112f6535451a81eb2bea503466e8ffc849f25eca6a85d5197628d4610800903d64b9c33c87ed0e86067cafa940d0c0e18ccb0c850f19b6018c06981d103ca13d46798fd11f86376471e8fdf03f201c438641ebabea503434087210c0e0b1ca18830f061a07443a18633274258642878cdb016e034c54581eb0aae093c7d0852f1f39155e775852f1dc9093e0e281c3007a048c127852f20be37f492a81650aae2662127ce0120c6399c0b295fa83d700f47fd8f7b1d623f247f98e3706ea07ec091824f264d067e2ea94d50bea067ca18929a833f17540cf8ccb0012135c65d419fa81a28d477694951ffa0a748474009946a535439083010baa181c35483a900120f8c1f39245193610c4b9996612f260c34188892b292a04640f580e91a32335c65c987f033e34fc0259523315607d41b8842683d717d4a47967b2e3256ec00e80230451002665d95f1146a53544bd87210602175432d86a9104215eca4a8d0528621a44187830d2a1e2a1c3f690dd09ea342c004903b1f46436401e812b09f23ff477690cd20ca43440f5836d018e0f348ef925e80131aa432d897b29aa0c04410857b1a0a1a443408a3528620c3c18685d52be22a1c3f690dd09ea342c2328009206a3e04819901706da04ac0638cfc80132084682943129aa0c343f695f10d0225ec3908a35292a1aa486e84f50012196c180857b0d22342ca87857d0f5e347a004c2c930ea620c66680088f5f119432b8d1d092e008c018833d016e1eba68fc6a90cb625eca6a8301104215ec68286910d021c8451a949528620c3caf887ed21ba13d468584652a1e0b242be8659064e1ebc05b88412b2a5ad499b47af807a433468f8ff31dca431c0f5812706da1eba68fc369007a3ff477690d903d65a8268ec657052e045424b4d0b89060d7cc1996d29a0b57c44108d050cb6342ca6a83010afa15ec3548a35292a042c68e87ed09ea1f8433c801500261a8414b8c6b236d347618d828f19da24aa689d5952b2e055a687cec305623a3a685c7ed09ea19e425b86a09a0f0a748084d05946a437267acc3113412a1e2be8a8703c933c6a998186904357c461094d506021fb44108cf125ce1a9433c940d09ea33d467dc06b00ce12fa67ac1d1202233ce679852f1dea0a748484cf39e1e0a7484e4cf1858e0b24187830d0c661104223806d19db565caca8157266d20863f68cbb2be228d4a6a83c50c660a34186882103a24b9ca06867909ea3ba47fc829d211530866768c210fda2842610c1ad19c628d46108765242a5e422cfc2190ba6167a676c1ad19c628d44bd8ced141233be29186691a5a5232676cce3146a33a60a58c4899c75354180897b050e148c17587ed19c629244e5867102062cd437f81c50e960a9a671d4d5060225ec14386690a4628d4401943499bb33742978d4e99bb3bac14e908c8def14bc1ba86f699b718cc31685f52fb92a2e7df8f81207240c475e8e4303ee14bc1ba812300721bda544d13b146d297e51c93e1161128d651a830714bd2a1e2bd85f705165de4bd8844700822a1252fca3529aa0c044bd82870bca19a4175830b0a7e5354180897b1346213c52f4a838aa2238229fc1030a460fbc40086ff05760aac3ec87990a7e4c3c2304a358fda535418082eb146a29244e58103166a1bb447081c51606154415397330e96483c589475d8eba1d2a51ac7ed29aa0bac2ea897b060a2a0c2a8857b146a17dc14597792f6201040698a85963221040d0831a946b28d44db8cdd15bd2a0e18287ed29aa0bac2ea897b0e8628d44db8ae50432148c3388a7782965d92535c3051469297e2fb972f051615ec3f0937b10820c6a528d1532416052c51fd6bd2c511f860d081a516311e9e786940d223516063f08ed8835b1604545866d035a4a3c54441ad835a1604545866d0f4e2a142ef978c835b16045458a87035a29dc16088ec835b06b45434a2f8352265e2728518835b160454590d5147e06b49db8a8892bf127459741ad8b022a2c336830112ce29444cb807f2f5e040c63d8ee31b62200c0b187b52d2106ae0d681ab12be2c6425c85150c69257e0d681ab12be2c6422494ec8f4f53541808a3f0b02580454545818b0219f4671918d145d16065358ce3145e16048a78a768b03336c2c084f314bd16066718a2f232e2a1c252918d0cf62a0c2f38581068a294441787a7082a10742a8925b1509338e66d84f109e629ac52f8c95250e2a0a64ac1d51929336e66d93c3150d336e91e930b145e4e245418a850d47156cbd0927b0d451f560a582f7060e454239ecbe10aa2094c5968a810432)) (q (ReplayFast.packedGroup 6 0x2a2e0a58a3705f24d823e3c65b229a16a4172419f801a196c97b819f04a6196c8a685a125ee456c28193131606052c4ee45818cb645342d092f722b6160412987e30a064c4c5b98a591606277408188ba8b03003432d92f7033e1b2c006865b22b64bdc00485110962140c25d810b0f8e3d2c7b181671d2d08b632d914d0b4253c20dcc65b22b61604a79849d25ee59640a2800d229a168400481b9151614442588503262608b456c87c793ba275c3e389ce95b32b649a481ac95b3538c5088a0b13e2177c55cc66b227d1f1e2ef88e68373073c00d801f03721f1a45bc1b9039d013e176804e911b03e432c937d02ad16062c08a8a8fc7003432d92f7033d1a2e2f185e10bba2ae22c0c8b70fc60b1c0e8865b22b646b497b9659028a0034283888d09d61604345488d969e196c8ad88b70a0e1f8c8d692f72cb205140068ad90b0222342f58af895b31b2c32d915b116e141c3f191ad25ee59640a2800d001230fc2c0864b14aa1a742a893870f9619b49f089d315b2282a5a7c4e9116d2be62659215106e537a56cc5df227d08b61168ad91bb20a7c6d74ad982d605a47544a5f887610d403648b78fc60b1c0e891ad001a22da52ac98f1342266c4c2c5df0cda44fa45bcee9214a0a7c7fc488d93c6264412789ba8d17268445b8a108b0316046e28f9502d63a7a2c0c58102ce1a2a127c2ed049d221ea2d91168fc7196c97b915b09ae1f8c28383168fc7196c8ad86a50fc60e3497b84d7035214723f1c0090d4a196c350867725ca0c523e3cc3f02ad184e210841713cd0eb650089d10832278211cc30b134508b66fc8ee102ca3e6202ec3350f6e1ed43c1879d27e205acbd9400d95b209dc446865b25ee00348a685a129e2456c0048a8b04723fc469b8dfb2f063b8c02e81ad045a0adc7cd8165141628444e9866d0bbe315c396405d9fe2071402e42b78a0e430a02ed7831dc600346fd8d3709ee60741898f9b02ca048c4d0898f00ba19b49ab42399516196c8ad888d25ee002411c83ad056e14442588503062e56dc62f9126856f196c97b914d0b520024006888d056e08e41d68c0d05c2192c8b082e5028a502c350869d057615443098c53066a2952309d7f11836275a1d6c1ad05f2282a11cc65b0012453497b8ad91516456c15b8277111a00342df85a90c2606b4443825305c2502c2ef864b052a45843e386a10d3a0c4c2a88cbd0fee1f8c11c822f19ca3dfc800913502d20eb44e947e39c0e384422e8db08f8f1f8c27b85110a1e12c4281942f062e56dc3e389851bb6381c7078dcb1b6236dc0fb83710192059c091803b1a4d261611c90108f8f404c11c8e188c27196c004914d25ee2a2c8ad82b7111a32e430985110962140c18b95b7224d184e32d92f7001a22345458009229a2b6415b8cb904ee16fc2d48c210c26094c1728cbd028a1f1c3fb461395b2196c004915b25ee45342d085a70b5216fc4468a8b0c261a8416482bb04ee53c457c85df16da20d493482870aee5b9c4a88985144d184e13b864b0cf219dc34882e125ca0c5c143838d0706141c2ee8b4f0812184c3fc877323aa297c8b5841915e930868098e190d4a1a7411c83130c9619dc7dc82e118420a1a65cc65b22b645342d492f70aa2317c34e80590c960b8262fd5f5281a140c9418c539df20a7c80042b7aef65edc29082d1059e1684a7885bf05da0adc62285df2d2d311617789a08a5f08e429781ac984306b4521898d0aa605a48624c0d938a290c6298afc96db33643f2861318192d3e80290b70532424a4c2c1c527c23fc43b989850ff232f25a6c06500d60a4257ccb43166a29244e580592fe12bde7f692db20f5016e02d8af7083a2bca56cc31903522a2a550cf591eda183c7bb4a8b8cb6152e97b854a950f02cc4964a6b85920b1c42095972b2a055c903488d83a20b1c446459f85e6167a529c253168528a633c8a28946b39e44538e0e94535cac34e48a38b5216844514a278616289a442c30714d51f8e017802d0052374a3eec7dd165a0c1456c47dd860e0c2c55046d5860e067a2abc14b2f2d152e26b915a85ab072c0e8828504d90ade18383050aad067e0cf883122a60adca46854b05d60b540a5898e8a97454ca46898f05de42a215bc19f10660adc51b8253198606b215bc2b70a961f74143454b8fba067c41a8cd90a9623e457c454b80122bf42a5864b187d152e5b6912d0cb6208417c89d6856f067c41992b1106a3364004865b0cee1b5457e8b6d04a60c049f0914d0aa21684973854b0576074c15b46d58daa2be43eec30111091b5633b819f10664ac441a874119b244b432d882127c20bac2a8914d25ce168415d854b03a61f8c36a82b78cda0ada36ac2531606465c54d419f833e1b5461882530fba28a4ba78b02945319dc32d82ed291a45ec410974f16e51f76618819f1452094c0048b0315fa0a1c8cb8a9b04f2085c3ee8af89453067c61886d52e9e0bb44ee814b188920862e6932a8dab067c4108b4d0daa094c57b948d0eca269690a916690430024226819f0cb62084176948d22f626945a985c714522d6433a932b169d28a6004971d16a526960cf8009089a208436a948d0eca48544d280092dd6275a4d2d48d0eca48544d296eb13b92696a46841d0bc21d9490a919714525bac4d24a298b8e52343b187e523b1208600488210daa) (q (ReplayFast.packedGroup 6 0x8bc175804f14de27d42c987610e9a610c0e28bbe809f002400682eb049e013c50f8a9527c608642cd8c0b0cee4b9c5418bfe8b3719cc1f7c52314ed013e3398009001a0bac18396fb1062013c91183070f72284a027c673060e461433b804f0f72266a027c3070cb6013c3dc8a0a849f08bc00682eb00120aec3a8824f07de166c50f899b0432327c2908a0a8b37348c3a5875322f6164c33986390b3649fa2c9ca6f2c562f4a1f7d197250e4ee41f78a1315c2348ca9e918287df148c40c89b12746348a127c751001a543c15d822f05d6196c2c9824f232e19d49438a6d0ce60fbc4cc8a3117d625ca1f7c52310321bfc4b9898a849f093c53a8993060e19b40818c6907dd093e33987670e96348c12747678dfe14840d6475d8bbe155a2c9c7510b26086400682bb05d61d7469146098c061f1a2c9c751001a08bc18082eb0f46164c15d876711923f042a98609121228622c9c5c70cb619dc2c989fb13e20c1c02745938ce62084290859312122842410c219193e20824f2c521144d1e8e3a8800d061a0aec11782eb232e53c494385ff13ca2b644d786bd135626a4291866f093e0d1440087a308d52b6613c83051032460c68189f317e61d823f3c21911f51d46006950f061a0aec117830105d600243f391970cea53c494393a10bb617fc1438751137a268c4dd866f18a51d46143875116362a9c9dc8c5316191d4608182870ea228ec54f81d504f23aea3a8c103050e19bc3a88ad904f228e4629c1d52e052b6614381d51d751d4654e93fd0ea21d3c2a896cc8fcf2b643f3800d06022cd256cc7e7045e00341808b1715b21f9c006830113811c36b54870c8f431e84a044ad9801a543c15d82eb0cd6040c9fe874b18f61bfa3f3c009001a0bac180822f05760b1c0e885212a1e2b644e287e714a52b6656c85213002292451d866b07dd311608181c51d6d289e37f932a8ecf1d9c4e0440180361002442c885144d30fe0de81e2987b0cd464281ac8ecf06b45088767141130864ee83071371306ea87973e981b17742cf49e593ca20644d34b6d89f23db25a7c421115129b653688191455289e5138a4895f3595458341438342050a552c0d100d929ae6878ed6930b3e4c84a84f9212523d647a8dab0192367247ac0c501823a8a3e9ce131ee2057c784478584322dda36ac7832dc5100600c829684b70bacb8e422f845e2a9412d86790cb61f4c10c916111ea26143c284012842171c27b84d7190628442ef913b1afe20443db44018f0a19e44c288f50fa6096c11784f7154a00244e981c514d6100436a89dc94d713dc22689cd083a40124c2c1d1292a0b1c97348f58fa62a9412d8679001a0bac004865b045a275c2c08a0a8fa72a9412d800d06021e144dc89c10b0307143e9422f954a0034180822f290219e432d84b10d420aec00682eb0f66154412d8fc1115e0c0459a800d05d619e432d84b10d420aec12d87b30aa22614006830105d63f044e0422f84b619e4006830105d6196c10c822f0f6612c4350830f09ca14741c68581028a23d22c0c18901a629aa117c25b154a19e411789d10cb6135c4fe9161038a0cd466a8fff093a1602552c00d060200243c28aa5138a5084b008a1e954b1e140068301154a508456cc45113952a96a10878504b600341758aa504325c744f685e122ce0e643db8a2d14212a962ec8679001a0bac32d86a92e3a2a9490f8a190a4619c4410c6ff10422842552c87b09de0e740e98aa5143217ec2a791b106b606eca7a4aa58bba4ed433892210ec20d0c8c197cd136d2a2e022820500d9295678881591f6d1f1e05993388f0b1e1400682eb0f8e0aec4c2c10305461d2c91f84c90b321f9e33683ee8f8f003417581030cb619e4116825b06024b9c3508551093a503499f84610f3e33649f08f1109de2c223c2c22f0206096c33c800d06020baca1087510aa2238459a47518206196c973869d057612743a893fc845f196c33c822f0019096e33c800d05d6196c12d822d001a0c043c2942114911e1600683010012290c228c5df0cda5e3212dc00d06022634a10824f93420c1c67a422f85d608b60a593d912e507ae91f9790837342b4b8a90b6833f19dc9734059ad8e118a006c00d03721f1a006c65b229a168402c822d001a53c459a400d845a01640f5819f072e003432d914d0b4252343b292152c5253c4508422d83d607143e9819e80b307ac0cf83970cb645342df92f7001208b41278521038a1bb44e285df066a4f4c66a87850f9612743f3858100b208bc7f7949308a1093e0f5822d033e00340048985166108b60cf800d0cb645342df92f700120bb410c948d0ec649f439c8839045a148412d976d009e49b440886770c121794509422d845a024c0a5965a845b56fc50541eb801a067c1cb81eb045a1ebc00486cb0cb64bdc52a422d83d6067c33680091486177c006913e83d706b40cf865b03d6292433a8c3c83d706e4006822d188a26840a58f5e833f067c0dc800d0cb645342d492f703d6263c4e9824f05ca26e20f5c6a90cb600248a685a3033e1f8c0dc800d0b524bdca5281ad03d60b9451b82ef2d7e25ca0f5c64b0cee0b9c0f58a368fc75b54a87810b0cee2a922c0c1d1292a0b1c352419f8372003432d92f722b600242c0819f0fc612c4281940d0f8e2a2c4e789b9131e275c335908523cd) (ReplayFast.packedGroup 6 0xac01780291b512fde62f8bf6999b43f41b490ec96bb00fc5ae411f999a3a1c08f8e9a9a07342c6814c5f818e317a5fbcc5f0196030c6e34563805600b40148d9e8abb158c2b5855d17ed348627995549a3f16a4c164d1d80ee2baa68cc0c900760474aec95ca8b1303240cb87270e521be43cb858899eb00bc0648cf499cb00ec6724bff818e2ffa687c60126712fae5f58bfe84ff031c13f4c4d824631325f5c0cb17d5342e0fd81f303f22a247f04d0580e246e4541872504f25482681cd03151307a4a7e8a889a0707d40fe8fd299eb0dc46934cf3846206b2672c03f007a3c8a671c045040201b2536ca6d092d337610f81cc99b704940939094918f08bc4634cd7818a03246e546518ca203146e547eb8fd6280a666c1250246046c78a4aa580822a92661cf591bd622448354cb9808a01b263dcc7b22320dbc87f4c7b86f20dac8854c69817203147274c5f98be03040648de698bf37040628f8698af24a48be461b8c3638b405c8dc098a7314c62b80c5017e364262bcdc7017238ba629c0c1019202ec6ca4c4d8252047474440cd808203340364bffa8364f5472747eb8ab61faa30dc0c10176364a30cc38f0989162e30d858b0c312fce2e191ee967b048c59e40878446021c1374beb817a38ba5f4c04706fa01b25dfc019022d2dde091819496eb08cc0d64b5d8072389a5aac0bd018636425a9c1332b3d2cf6093811b1e2d2bae053929f15d52cc608e812b1d151d1e01f8746964b036422b4b238e860a2c4964af7870211fc09a84c49247119c4914ae1827e56b256ccaf711092a6e2d185b307b50f861f292f507c222ca544ca89153607ec0f6902495372a2480a81f120a92a260f781fd03f24072541c19525460292370c6e1139129de369838f26ed29b60be849094a708040ef4a31a76200923ffc8d102d21ffa513c2e9084210745aa49f18cfe125a4f2c30b15a5274e9e796ca91970bb446597871f8126660b081631b3923466dd88d0931f459c5a9498ba22a38541d790f692e7395c1f2906c925f36641f28e089217388c1f28efc90a7214c96d890a907b20f46f548fba1aa287a470c20f12312326626978c90f31744909484f83aa2c92410cc95050d1f8e08981428f8f1f8418d47b989e24f0a3b2c4db217d1d4e08b81828ea30b6c51145938972164a39ec84f05ea21d2386d33522cd1bb6258921a8a7f2cfc46a4341827a03741a044638bbe086417a917487df108430b913d0fed0f260208b5c869306dc0e6425b81ce0ddcc0c87aa849f07f40158125288508be093812b025a3a6a116c3e525ea0f841a441eb879258620e0c0d9070a56ba02cc13f097d013e19a81ac801b019ca1d4009849e003433a93470cb61a848cb822f001253c436e85a12ff6140c8bf84bf00ce04fc59e400d845a07ac02c825b0206013c006830107de1c34a40825b009e08b402c824f001a0c04175846303521cdc3da8a8922ce132c89d84c9028a2bcc2ce966309d20c6c54d818704ee151c8c096650382056c78e446383d6016412d8103049e0034180865b0f3a118424e86a10cee5aa414343ef845a016412d800d0602292458186ed166908b60f5805904b6040c00683012be208b459698110f3248fc2648599299108b6af881eb00b2096c081804f049e003418082eb0bbe1c3451e8103045a0a1c33b92e715062c8a116c66b2d5214fc8f241eb80b2013c117800d060211445904059801a0bac12d87e70cb607ac98c825b045e00341758059149a08b4b208b770cbe4e9202cc05904b60034169c2eb2e4d067e43c88fa80b3196c0f5931904b6040c027824f033e29642e281ad0a420cd402c84630cbe1e7c9738cd9249d067e32d81eb2632096c027824f001a0bac169819f0cb64c645fe8b72833f040c37688e10eca15440cf8b7485a708bc49741eb845e0b4c49782d304b6093c00682eb0ea207ac39e8be90cde0fba39ec6770e7a4b9a1f7c21907dd07ae12d810303d51d46169825b02062a040f5d81103d61e62386d79527966042169c25b0206003417580090cb61aa411686470ea60c1c776425b809e093c117800d06020bac38682d30ea20b4c027825b0cd606b49d9979484b70b4c0068301045e093c027825b0e190b4e0068301045e093c02782d30e1a196c4d089fb14221d9450c86770d424b9c9a384bf0aa204fc465876784ee0c6a3b2c5210cde52e447c4751ae3a264a386c9cb131a26f4bca883519b21d444e042d3801a0c0416989cb045e26f4335898d009e093c4e0852129721d42169c65b2632093c11782d31342264c4c7866b0e1a266433b92e7035a1544bd342d38cb64c64027824f045e003417585c704321d943b389cf0cd61ee44ea96a905a61d84419839905b25d5c4e681452ed21af23dcc67713ca274a3b3c22f049e013c32d93190b8e08643b287b9072e0b4c4f986770d424b9c3b389f08f7308bc127804f0cb64c642e382190eca19ac2ef8307227d1d9632d89dd13f60e5c3b28a190cee1a8497387a394221d9e24e8551260d1d9629185dd2dad1d7e7fb9089053a3b9a3a9d40d0fc51d469f088f90aa2067c14346398c065ffa2cdc21902960b643b292150ebd164e25d89511b99013e127800d06020bac004804f14a62714521866d0206164c14385230dfe1d2cc2181c51661164e33b92e715062cc2027c00d0012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186c7508e930c3636bca278ea10752092425a945f096e12740d28271151615546d78551222a41e4700882f0c1a31444d54e918c36181c0048e909d27445470083ac9d235ac46d7461b9d423a7c30d47018cf23a4c34f83271d21186e3038ead1a0611341d482498c363dcc7da8f0d21363854ade870104913abeab1912f08b2126a756c38b1d53037422a4ea7830611ec0c44ea38c765ca2683cf111a0e427a750cad122453a7e27791229d3b13bc089847f2256131a74dc13f2c422a824a7ce151e1a3a044a78f409d2f426c7a082b12091253e4a787fa9a0b186c6824e95ae4620ba749c6790c823a46897849a9a0b5c8c7da8d0520f13a368328f29055a415a745c5451761340e069985e8b673a24354888c881f16cc2d5840e95132a24681448188f212040c54e898d5a4f4273ec6ad1cf93a165bb819502523b4a73ec2dd1652196273cc7fb0e221c8c5bb4e77855a0aac7924e6fa1363d04736c2ad21b539ae88b944920f5399e7a1909f055a4372417c82f1d0137768689093055a3ce243bc3871bba57d22b3c6030ace5822299d4850a65212e43b90d5109524064808e67060a2d1a733c90115dd3996c42887a9cc3479c8f68cbc9cab46040c34a418a5614a42d985ab148139462d085a904d9393e82d90c10c1e42d2725d391246121b61ce886d07ad391eb018d5a9c8b3b7c76982991d6d382e7d58eff02ca382a715c5c10b8e06b26cbc89f020d2b3e70e8d9702be38aa2a9cacf04f2154a721c01b013538fe9c882e49c733ed470a815b1ee538de32d914c9c6b0e2c28a94529c5f02fc0658e569c4f06a425e4d259c4e1b72634c0c318d1016e692805b261612f468589c303525cd409a97e087670ecc7cd4d519aa236726dfd2a7191236fc74c4e2d9616389e899864b27cd388e6db81651d1d38860fa81ef1f892d5600483028c372d5430d4e1b82d2059c6d84e198a1e1132682cd051e813846091811d1d1d381609181291dad2e3e303844d171d38067b98f0d02be3852692c05b278529e6303844d1a49154e0d6855314f137f618b8ccd841a234202dcccd29e6016a6fccf3920860ac48494dbb9c323ee40b28f12999b33346dd4d519b8a05946dc4ccd89d6333267ac0e91a4e33d41b48d509bcf050425f4ccd999a181c8bf974f30bd378e05d80c11b312b460b9831a959f2b442a98ace999b378c666869b00b605cc6f24de38cea1b6c0048de309b6379a6f6c1651bd537a60aa82930049379e33a805b02e613cc36d944f1a493796b01831a999b016c33a86db199a378c00496031541378e0048dda999b016c666917f285933362798ccd001213546924d719f5e383c0b28f029a4b3ed470a91151ae23c32666c17300b516262c48d271a4a3332687d2871a1d016e275805a9bbb0f542ec83dd073e0cf202dc05b0c0e45fcc2f974f0979368e0ac81671ec9016e25e867522fe498c02d918d1bba348400486db1b4621041c38de29b4712f400484bd0cea1b6c26c8de515c25a0a29dc53b20f92a8626c8dae8ae73674550857302b2368a6f2c4bd0cea1b6c0c18135097e0e1c9a38de389b25a0a6eec4bd0cea016c00486db1bb71364a274b55818e2d526e9ca6b1ba64a726ecc15f02c237ea6eac70f0305374e53581591b7f05946df4dd19e8a3ca43078f388a77407c29d906c9b9f183c86f4bff8b425eea5f5cbff17d536a681d9027055a3c9a621cf331e4e0aac7954b8f89aa36ba417d42b1c29016e275860722fe115c25e8da9093a5d3c26b915d00b60eb494393f31ed642cc86782d1171e20bc4dd8c431379016e26b917f00b636a46b09403013a006418b81830282045a02dcda90c0e142c25e917f0012115cba784d527e6436c85f8f73222a0b4402d4dc98d3636ba6e3cfb5217e05747b9403581ae00d26e2cdeb1c32183c7074dc1989a44626dccdb91d9536a66d48dbb89d612f26dccf130c1e3c0a682c11d1c2a34147404db583f2497a6d4d40d1b5136be88a90790c1e44926d5d82b20f9115e1c584569b5336a4275974f09ae181c2268d79075a44526d4c4eb001201641c786750db616c4187869f0c86369e91883029b4b034401a4da39d96183c7894da19f5e3c0c0ac8f6c9b3f367c7c5499993323ed26bccf0d1f6a05647b94573954236740ac8f028aab15cc2aa8d7920c1367e76581591eb136768d08f8a9ac74e441e14d619ac2358c6fb815b1ec1358e0ae8d629b27364c7c44c23984623426cac03b1e6d35366a68e1c9b2737a40b28ec6946353dc44f8a309b23089c0124d8d8b6a545a6bcc259203135c60b283ac96bb00ec5ae4d258b1234946934d0b80ca01842614d039a06342c7e381f720a930a67058c291ced26667de8e9502b636b2468c14105951ffe3ff88d1133236e47484c2380d6516260fd2c3184a623460f8159184535be1078aa49ac705a46de4d619f2e37240b18f489abb36d40b28e8c813302648dc4b8f940a0bc44df45738ae615525b3d7ad171e5eb420c8b669ab735746ad8ea69abb5a540b481671b59356ea738dc8989b181c6ad411f989a047a1d6c607075a184c20e89cc9ab7551ca884d4f87020d8a6a6c1651b2d3506acf818a97f714842918bfa836f06dc0e74d3f803e079a513ca27140534b6091925e9a4b0dd41b790e0849708ac1258c289a4704d4acf482f850e2c7c4178b1098bf) (ReplayFast.packedGroup 6 0x2425b84b505d624d448e84df120a18ccb0c894912ba296450d81ac92bb4fd4412874d190a25c45b949499342277440d8a10920b1a6c48280510f8d247643b8c9b05d600245aa89351292257431997e930aa111c48e4971838a610a48ec0090cf212d424e891d1082136434f831b0c8648c40b9966f02de3abc5ff495d85d621dc00489351292326c24e869b123a1f1a4a4cc9b134216cc4f64935a81a615c4a484df12692526512849d19364cfc5d749058afa154458c895d1802241248ed33f123924d65bf95f512e2301243bc877281a4edc004800b093a222e50e810309b23c2499f84ef174d21de004800b05d6305c9f18a9522ae20943a68c61054d1fae17586b5103e48fc9dd898e8e032c6427d8935121e222c2e6931e8deb2e4c90a916714ca33bc5d145b38ba24c7a27dcb3b09f515765a0830915d1126e074832f19ee33146b28c371956574464b43bfa8e62522005c00b077e55a42948607061a0c448fd97890aba126c074802f0a52181c2328ce71a563324bc48d6903ee04a402587eb08421bd46818d868937181c8fd838b0c8e194c26381351ce62e5c617887709350efe1df8e6f0e02002c30380091ce63a7c35486c109de135c1ce826320510efe73785b308f20efc00586070012463473943d5954a583ca7d8604877f39bc2d9940d077e11dc23d87010016181c18880091ce65ac4a548dd30c0e5ac424e83d5144e382c6e04a278c0e289c5b594bf16cd186e30d8ed6877f181c0058e6f001239cc180830d0d5216cc23c86bf281a1b04188847708f61c0424e84d71d2252a41df8c511ba7580c6ea43bf870e0efc19e826300423a9a628ce2b0c0e0f64b898183112661246e98d83189a314274dc5fd2e250e7e1cf92e12cf60074ab196829d273c0c849829d200916ce8918e6f001216cc00586071ce61c3c449940d298e0c04188870130923a4cb878e9b083a360c726ce4d1f6d3a6e88c8e0f1f5e3c0c0b28c4c9d27002c3038e91871e587a2d9ce6f0d7e002c188818b1d4e120423a85b29b8b04d40c5439f873e0f72383d5db0e0e229a6d2c0411b490e861d080b496d737145b5841d16b10e7e1cf96b89d0b580c6bc4e73969a00342634e719d02441c88a83e5129d39be005830d306211ec736c4d91cdd39a6736909a9c9b3c440b28e169c6b13646bc492f89b25c8a485c90b02ca24ba019c679096e00ca716c5c32be652226f6c65b098d1c06303800b0716254c18887011bda0024263806709de037c0c580b3052137b600586070716254c26c8e9e8e030e2c09a870108f660c26e4c6c12f1d37162108b6a9b6f39a412682511c9928d67818a3531423ce26d8cf2918d30ab4832400b801631a409f8dc92c4108b61b5822c9b3b3bb4701815f1ed120f641e8eca8b4b16942db83da9b0727b44f490d5137531a60058dc92c42050418d461b82ca37ca2b9cded1d9507867d283e11f5100a66d887fb1b6d002e6e4802900160e2c26381412b920c6a014cd831b92002c2328e6b0052374401d95930c364b746dc802b02361fec38b871103c25724187817906ce2a243738e2f1bb907866dc8d9d0ae61c8c01581e1018e0652014ce6b1b8a00a40058dd100763724232940d1b72046c3fd87171c5a5724187817906ce2a2463486fa9c5b11946e88db90ff61c443918dc530a23672704c70f25ba06321a3c7fb068e1c5a37ac03f0dea01343b7877d1c11000609786f900021b9c3848775014e22cc7384e079c0e059477c4e09864251141a54de99dfa059470445658aca0cda0f0d07120fa03241bc86e703c207c47ea81cb203d373e08e81949b93002c6cac00909b13636073953a9a0334042054d0388ee356243bc3ff1a050f5643b83d49b0711ec7354d0582a637a25f5c4eb1c59231e09188c6887b17d421e49138b8e244a5cbc5ab1b192cc60918b30971f17d4be748ad874622b2019c38b0065248627789208a7b179c29e4b6b972e10645b544079c2e08cc80842499b9e4342005c00b2a1e002c0a084070016092402084b510820024069869b15411c86b7e92dc8493002c18787210016050412487211b92002a390c7212cde3a9a53cc18b2cce03c40124721801605041c584c70d321a4c75387210316010c23a8e7d1b06360444648e587c6253a390c17d1a09101eb1084c7071636ba005d40d080e1c3c0054407880e2e3c0058ea10c0e1c8474d86071d42002c2038beb0e430e2ca2984c7027e29e2203c00b0e1e3a440058b8f01aa12dc25a840715422a2c84d90db05564122203ce9100163a8425b84b50c0e543471a83e309de481c0c6840708fe07a43908d951e1a426c83c8e81220e239487b4beb9af22fac7da8e850e464a7c09791151e1a426c83c8e051ce600ac0fc841b24bd3a46005870f1d423a9a739cf73283a3a026cac03f007239ca472c125017a23925c7d8630d52002c0049593063604fc263838b070e4e4404d94072d060e842ec85bc94f313bc74e81848e030024263461b82765812306c03f1b29104e2d685b70825002ea06800a8847267486a898c849358846d7400b9d3e186c7508e910492002c5c79621027e29e2005c3d5070e131c09f813530923ed488a909b20f238547b98f41084607e400542498c363a8474982490c360f5418d817902ea1c02124c61b1d42183474983a907aa09241c395c68c1b)) (q (ReplayFast.packedGroup 6 0x1dc6cc497180ee619a467c4312a3110de85f843720f11a4634b86910cb120be3108970815302a489143c792a60f1c46747dd940a281c9c189ee815320bc054840580126122054c82f01521f7492484f507c630bc3878181080a3584503830b135530be6e38a05186231423eec7dd0e1e358450389bf09ea06040598c4908091f766008f97217204ac7b08e5f01760674391929f283a0f8c27a40a982fe20bc0be87dd29ee13d41f18a1b21723e5c7968e5f214604ac05d82b3055a067481590810e46080c94f81df048e02a250dcc2f186228123eec17d180242e47cb8f2d1cbe428c09580bb033a1c8c393929f255e31cc85787dd048e02a450d83e32cb2580cb3793711a3e5a0c1384c2f85fa30ba630d79915ad314685c8f9702563e5c72f80bb18a110161ff8405219e3d9c8698f312196119c12d4c519ec2397c68e8f9696d30c945b44c49861226aa61ecce9165530de0958f3c88c728145038995137e118c50048058bbe2012618c2fb132930be53f82f91409300660082fb2569300653f82ed16552fe606c8bf896d72dac0ca482f863220bc18b8133041a53fc08b801f039a403c85f8bff853e3c324a4c949144920be891882f030613d41ff984497f358649c894409727446c7a08467220d25c63138970905f20bc0be9122905f54cc89184f502fe0f8c5c983a917f2356c4174bf9acde61125c9d845172613d41f1817f191a446c7a0910708ce253a5c9ca6530892dce233834696d704ac08e8f3a8133030404c4b678612472a309c9c905da267a1d6c3ad0c25059e7da81671e192d56bbd89c496775dec17c8a4295d7609c1744adf860e263256ec5c30b8e267a56dca2505f62682568ca1d05e22712551c0bb15d52a3e16d8bd694cb0364a164a6184425782196c38506fe0cb2137c1dd04dd289ec128c18943737dc4538e5e8f4f27243d38a2093fb2b7c55190d515b527462ef9796934b12a4637498f96321a72223c447088201b237bc1f70ded25de05d8d1c92e30364b4746f58dea288a49ac5a70b5e18c2482c5b50caa2ca491848fd95e20c145a448db91b60ba22d2c5a507b25c4a47dcd5d1e31236e47d89c491733dd470b815f1e21222e6a68e308ffb378476081651f051fae7738f6702be37fa3d3d0d51449184e30989d687bf175c2dd82271a3e0f7c223809a81f703ec1128d9124611bd616d89ca8d73402c84b829d1e1118be2d585a3313218aa2d0c5f72f6916461c7838b0c5d15761b5837121c515261c7838b0c6513ee074837506d2355a15fc5d7117100ce004803309b2360211ec041008e102a019c00900660afc25b84b5047911fe883947720910e7e1ec862a847b0c34147892b19c6010c26c8e9680670024a1082bf0066002c188940d09b208f43879723143e4edc50e423d89de13641f184b51d4e3404b01945707523a52019c2bf096a254c019940d09b212dc25a846505120a144a89893154a1b4c0218e70806700cc15f84d90cf20c3411e983108e211ec23b839f0d2a15241eac0031d2d0e7e18884b70cf212d47448da51d4d08f601982bf09b21ab4a0684b512a6002c24e85a1073e1fac4454033a84200cc15f84b7096a0c44147892b051a33b2019c009057e12dc25a800b05d600cc27783d512ee254411e43d58f4e1ff427d423d982e15745d389a5172500ce15f831104ee002c17583d508fe00cc9c587fd22521acc413881f0e7248fc89684c924d2167454a8c61047900ceb3384b70cf212d46d280331a0111fe25a84b70622599c4a88c170aba2d046748a1c87ab0afc25a84b70622599c4a8867900160bacbf28d8908fe1ae40a28ea7154a0f54a7d85bf2252148c37a84fb8b2213ea37acc170aba1bd45a046b98996485441486b5182e1574624443d887a169c35c48b987b218c243bd2cb0b9249aa3e3d2110d691e9e31b97d88b23164498f8ba911b629822c8c5910ba2327c54a42bfa8420afa380c5d10f8d13ee98f8b0c857f0afc380887705d612743d38633082a13ec40d88b9104a1e748b9481b93a227f440d89948f4f1c0400484df093a1a6ca4a87a721360a7480742bf8e0221dcafa800909be2414a0684b7001624d431980092c32317c24e8971131e040c7638ed31e163bcc6d681fb06ea030c61e88fd057e30c41859326931f276c4cf8a0f038a33524b8d61900120c3c16394a3079225c40818d93224a3e7c6d68e1d03f60944966497193b6267c6418a0e926b1c042a8800909be503424e973712691f1e10b97ec8e0321dc2eb90a719362d5433c940d096e12d4175849d0f8e1c0431998550e8610542238d95131e13ec4b882c710824e841e48555115525c634f864312e1263e27d85b3932a16cc4f047018f8e21dc25b84b50d3615f464d85d700120bac24e87010c62376cc4980d506351c0620a84470e0122e69fa92cb03591f1e43b85d7214e2d54482940d0f8e18ccc2a8743088e25746ca88b90c861a644b8c97102063c224b8cad1246122e600484b70cf212d434f82c710824e841e485551171257648e89ac8f8f21dc2eb8b55281a12dc2be869b1b2a1f1c4ae85f72ef20f248ed495da92a15f42eb90a7001207944ae8a8f1466040c0ea8ec092bb175c853857d03ca00244ae8103188a3b040ea8adc92bb31145fc47c7801221d43e3493593b64c1c507491d861630c2482c877281a) (q (ReplayFast.packedGroup 6 0x66450186732fa25d3c1c94a81980229fe26c86b5104a29fc58a86732c4529fe60086b502964f6440f4059880a01623eec5fb2cfd016602c87dc87875f44267405987860164129805917ea2a042e8935f1776293e33994cc948319ccaf749efa42a5d524a0c2fd0d6657bc86b881e90fb0c0465143939cea2e52136c5ed064901662028a410786286c43e85d713de09b45dc85d1263a1f1c40f8b81225a0e7429f8ac30bda1b3cb0e8059001e280a136c3c3148227bc1c982210bee298414591dd04da1c3c27a81cb30990e4e1e18a4113de21f43358a1b0d5a293c0a2980d103e4c744a08ad7120a17b490691f907260e644198b950f4a10c4a47822714fe2a1e26c969c94ff1c3cad981832f8a0434a074a4fa2ee207c98e8c6093df29fc9c18a6890fb0f0c52084db149e21f411085f714c20a2c8ee826d0e1e13d40e590751c2608cc805487d93de2ee45ad887d158527be50d89ef0bda2b5c8f48ab2949f29fc8f48a4e93df19ac4f74a41880a290252ac56127c129065208bb51772177c2e182fd23e92906228938317d927be92b8b6893cb0de4b3c43c3880a0f0a29ec3450a792746be884ca937f2b0c3798bb2930f02cc54385a087870f0c5968b1527062caa1e1c98707862fd24c3c7d5177619cc9d38be09287156c5f9490f8dd6301a47dc66d0bbe1b3c17b882c9157207ca4443c3860e30f21e0c0a101362fe41e183c10bae02041eb4701abd22ee45618a6917661c049fa4015802a12f2445cc89257d07360b58ca6802b073400480150fb91f266508cb68d733b8c7cd81591ec9016633586691765005602c801500121364a068d788d27006c8df82708c4b475c7c5405980b21a4c503885d13de1ae431289bf0d5a2ca427a9383140a535465d82df291e135a312c6b90d26281c4f7866b10ba051400a8625135645fc14587c88d731a4c4f78a010d72281a349c05902fe0054931917f09ea0f8c34994f302fa00243e484d91c8e0c34b01811f1f3e222c47d88ab121e5682349c1450d26132c90a8829297600245fa475b85ee5222349c75b1b2a016427a94f322fe05f40bf8145002a002496e8d5b1f3e222c47d8693048e4774186811f1156229c487c0b9253e1c8c0ce82ad1f1d22ae1568df08d271a4c4f2475b828a0024600875b0d27274434947c98636152442046b9828a2742349cbb90b864902312d75722aa2d9a02cd3c300b1186626b9685133116b652a8f7482cf383478081651f5903e62b98f8a810b059c85f4059802a599c02c80850d2a1a3c1c7869b041e0c5c2d6828b0c5207242b886250c3e24ac09a81872fca079452080f92e260b7c16e9495037e261a2ddcd410311021600a966700b202142d686192e6600240a084df02764ba435c45ad810a016400a85ad02821a4c34c85bb1b4a02cc5a645ad810a016400a87c9010a016400a85ad031202cc5a684be8f9304d4bb1800c8c330a34477891e810b0164042830d0012286c231c4d92179021602c8015001216b40c38189026a045ca7f80d1010a00640799231016a0a2c38784630b6f13644cc45ad9a46399a02cc01500b203ee34d831a80b3005402c81410d261a6416385bb079203ec0578a410da6543c30c818728da16b42db84088c3302bc319800909b236bc96e8f4f140116ee0c48b53031503ee00a849d0c6603ec0c3810d1cd62ed45f78b910cd6459c999846c81f718cc0a28e6b176a2fbc33584cb0f6a53745ee40598636005625e80fb0d3604fc0d2830f00120c4c16386d3039a01642a4863330aa222442083c92522186400b8015128221744a188ab0862233c17e830b0142540c5ba9058839b243c9e1405981f60b1c1898009061e1a6c02c926315c20e2c0e6817315420b941718a310b761f22550c38b18022a843ad41cd97c653dc0e684d91b5e43d45ee4be39802393c3ad4b2784a2096480d40aba37e02aa48fc5f5047a16bc60a86348b5f169c2d7862a85030a0473f48e1871e0162436c64b0d3d1f2632b902081f712f407d800930611866022826b0f9103ee48f80fa881b3ccc84782b12075100e496925081f712f430c8403062a06940b9817902ee04fc43682e505c6365c2d885bb0c96195c07d88e1081921b6004886d09b63004593486d8012016457084d9070221b2593d0a321020ab47964619880605cc09f849d164e186427a805b250e4fcc5f1964d24b630043b24b27921e13d2569d0a9126f420c1568f2e8807100c48fc38b00b1243e24e805b09e61fb49438be28eb72fbc5da8bed0eb62c9a124c24920c903ee34f805924c6190c81080fa8807100c2b3cd950979100e642840309ea0c440bc856707020162201d40d190a100c27a47c9926e247c4a1890f0f9222aa201c1730806321418881791956325c25e868f0c6636bc5f78a0115a60c2c3f54c97992e4dac02c4cab862217ec64bcc9719f6079264bc5551c0226aa646c603272209c2201cc8509ea05e420180d5027e501c1ce840d19f61b4a201cc8509ea05e4201940715c221b2642c4f300b60c4424e928717c61fb42a4944a97c72ed45c88be30cde0d143864c8389522e22573cae7062d31ce79e90d9055a4252637cb31167a3a9254dc0e9065e2a6a046c2270119314625496de989301a4030845496db2db47a64c319b9613e47074887910e3eda5bacdc31fca2dd46fa4c2f80e6) (ReplayFast.packedGroup 6 0x9ba250c1a92d0e137405984e90a3212ec2dd41cdae3e07341d943a3816613a492183a3074a06a4bb4945d14f111bec2b8ede8573385485f816b1e1908f611e80ff0af2289c0a584a10bda239c237423d80b2087407f84e90de208f421d842f09ba15e42a38577043619c40ea82b911ee412215cc515097619dc15c8107003e00640f38f531f06056c04e8de08573371c4cc82eb2806593c15c4677a8ba299408281e70ff915e618388fc847b016410e80ff03521bc411e85468aef33a4608423d89d2146c26e851d097208f42bb8611015e595401381848aef0c14274851d097208f40a280210fae205c3b19315280a59543a085db014621043b3941486a317ec1a885772de9076633b857903b25622378c5fb0cee5b9c27481a90d1610ec21784351082137428c854712d215e418b82eb23061d843ce874d0f9a460c93e8839245d1a2e27481a90bf619dcb73851b0a3a137425c88c10c2321042794553831653fc7cf454790ee2bc207fc059043a270c10e80ff00b2118627481a90dd2598426e42f7887213a40d4851d047a23cc58c891e81ff154c07f803796860bdc0a5803705b2086454a40ff8aa6016410e84e903521a2c3789687155a184421783e30752170c35988250f3a209c3f287390bc6238c46f851d093a117c23080ff1492085c13c89130a8e185c0fb8375303e59e2378c6111606170c359881f247e1bc4bb481452d211bc62e186b3104e1ce45818aad2a7e2922345c2f70d161d6c40f917b23062b34bb4870514e91a2e4df875a8b1f04cca364553843a01642a987d50b1e2a9cb438afd14860bfc9dd458f963619cc0d484e90bda0c2c48a86d1227e20cc4188afd0f3a482c375842f099214742c7849d2f7a1aca2a9c059043a23ec2a991eb06162a7cb43976916722bd22a9c1a90bbe13a42a988be8c1710547164553927e5e5a2a0c6610cd62c7210ec059043a5f4c10e80590a820c0cb3a45418aa615045a48b1f0cd62aac3808b108a83154c2a08af10c162eba2a0c68b17162b2c1cc854105e629ca345c66b0d165bac90a8837060e5c82345cabf1156450a2a9c5530d162c4c8b3921510524fd4524468ba7062c1443c8a3a8aa70bdc34586f1159a2e342a98bc4878718dc1e146f191a626fc4628a668d170bdc3e39383156e086c18488808c230bfc524455f8cd6450c55744a1a1aa2bb2237d0d517a911ae16d8b7c87e31984a0043e99582435455e421d80b2128427583e9043a2c7c5888b410bc20e642358aab27824e2432f8675050e2d141a297590fb21f7c905878d0f52133c1f8846f028a028c086818c88d713ac9c48820843b08745d396eb0f7649f4a5a914f15d108768a784eb058a4e2410e8bd5159611ac5e5421d843a157c305c14b2dd64a243eb455f97562e8c235c14b16e1087655f88b5043a2b8a1f4c05909420fa42358b1b058a51e4413927b0abe453c54f455f963a2c6c2758a8088d70b14235855f229e2b1a2afc21b060a2202235c4eb229e4e2434584eb2712453c2e1805b05ee06a428e841508d61ad4413881f0fca45ec308855b158a052cba9446b9592107c5e443e980b2128427583e9058a453c9c4828708d6453c27593890d164e24143855f068a170c291860b2eb2530ca3c460b95521a24a35825721b9157e587884f153911ae586841b992a2a9a1f4c05909420bdc93c8b0b0c02197c1f487430835107e37897871031106e17b8abb060a461a1f4c2f70b86225c359421d868a179c337852307325bac3db87b50f1649ec3d283f107d2107c404846b08de182c20d855f2c225bbcb7f8709043a02923e6d85727fa1f3423048ab85e62442250c4a113de2c845ec82f717a622ac5c6839902964eaa4f7c9ef171617ac58f83070cda1b44418920b2dd527be4f78b1b170e0bdc3e349ef8b8623ec9098b04937f19cc44b493f82ba3eda250c4a1127e2d245d7814b2d6d24fe339887708a62c42469c2f70ce61d0a44bc81f247e532c4124877860e33a23a1c14b2fa25baa380c30b2f49154e290887689e70c0c18b44a180f20bf42508ba92e4e2c32250c5c32912207c89684a12f2a2c4a250c6730296250202cc0592f3e005402c89e10aa61c043f68a03094213cc4ff4701a73e280450285c3242627822a9c01513c201642a9870113fe1fb42798a028e03128402c4553880a00545008a050b862784600931e89e7148c4694393a47a1d0cbbc828b071a16840bc958d063500562028059002a154c3808be7072613cc02c8bb9172a48f464a889715ad1c0650d870089e713cc91e4813ae32204c5c7470180b229fc2a980150d6a207c91f923d04aa1c0444bca6102fe4fda2a9c059002a128633d87da84ab225c550407993de459a00ad84900b219d4a5b801517da2e448b3921510524fd453d401580b219d4a5b8ac3002a2ee449f8b9517ce17848b383990cde0d143db87b50e1a51ac3c5927b0f4a12841f4841f17e22024237860b03e25844b7f870900f20954052401587262b0c26c85c300b219d400a919729e216c44df85510d3a1a94321939d2a1e0c3418792311b5e154cb378d92958701642fcc5f929e126fe55989bf29864d7a559caa1242a20a49af4aa189921f462cc8a408b3b1acc40f923f029613342ce87d08a4b14944014a81a7125e8414347f58fea18421c9c05918022a045dc8b2b0296)))) (q (q (ReplayFast.packedGroup 6 0x205405987572cc607740aa8a7906ae315a07ec5c3001e051c33294968123170c35888250f9e199463685e30b861ac4412874d104e1f943a08739103e4e0c332856d0ad6158407e82ff042e09e4120953f0c2e0244212878f253e568412f825d055625040af82a281fb1d3433288a1113a0bf416089410a4e149407e82a10292071a0a3c5c307c6154c2f1938312fe260c54b82fd180e19cc10b82791c5a209c412881f0a4e250429291f10e7205240a383792bce607c37287908aa74e0c577400f801e01648a7805901e2003c27582c51a4a15e42758d2502aa0b140d486770aa6147233bc1a909d648f422295fd2e6a16ec0068133063515e627581a92d46154e69197e52e6a10a6b7e831a801f003c21484a197b22a64339841f180910a6078842900b21284b6d84dd102a06a4530975f0e1e4cc47a7817f1331128600784a114e619b420f8bc28943003cc0284a08853003c2148baf15e20e648b387b7153260546024429801e10a45c58acb14e60c2c2a985cd1785154e1cc91672f4a1edc31b88228853016400785532d9234bc33596c9157e10a42649215106e48b2214c66b0b320e5c5ab85d70886040c2149775175510a6a7584288aa7003cb648d2f001e12865d3866b2f2a20cca6e8b9a885312845d1400f801e0164214855322ce485441485572db615de8ab984114b1154e2a98b8c8abf25046458cc6885301e42148a5b0cda2e0c8ab94dd1049003e007855f171a21e453a455f85fa1f1c2a9ca670aa6455a2abc82922ae4d7c2e18a948aa7209433994dd173912862f6830b276a4792007c42900f2003a1f8d84122ae2932007cab70bda12845c38a5b22ae207c89685531696003c5c4830b07e1003e00786d71709154e1cb96491705128655b846b8db2301a214c66b05fa5f6220fc2f90abd0f0e22185d707b90d0e17c8a988677027c050870f003201843a9416785f229ca07fc5fd04e103c611e979f068608f407f8059078603c419d8b2081e3016407f823d06860f0c0b38a3b15ea107c2ea85f52e965d0c13b84390126174c27481a901e2147454f940d0bda085c08182f92d3230741cb94a0883f2c6c2ef8a3b07862bd400480f1163a2a7c13c968d162d0f0e27481a926490cee5818a49001203c45a38aad042e0cec5a1974302060be413b96a50e765a6219dc009168e579c08187370f3a5a920b3c05901fe08f40b380f18c0602cc27486a903525da4bb185bb172e348c07881330a32372418b416780b203fc11e834309d20f8c0d48009264a0f0c30384390baa17d4ba18ccb0a3a5d2c1a2828d06760e3cadb849d281a2c1c08c8167072e106e081856882cf317c4618aff02063b540b38ef511ea0b0c21443c389d206a49928009068a02841e18aa715fa290c1cb913b0bda085c04985d3186647321e1c0a100120f0c9268aff0946040c788940d22390f0e2ef8325146d0d0e11e979f047a03fc02c84e903524c9420d84390baa5de428e849d068611ac90096408687002416d83c314e22b245b082f30ba60d0a20dc41b00121fba20dc4e903524c94004841b05b6107a235c00908d5107e54b8bfd16f9106e27481a9264a177c2ab800905b629c45fe8b608787052c335857709950d16685934285af1464169d72329e638e211ec059047a0b4c275914f27120a1c16b923d161a106c58d42d789d64e24143914f058a0b5c1a28b1d0d462a7a1a2c66f068a459c38687b7094649ec4328aa885af13ac9c48287229e2c3c3518a9c85a708f407f805905a62c4c590839922ce1edc3da879d05ae304c5a342d78f0657c45818b35194a2922169c23d01fe00241698b05309e2c72169c05901fe08f40049805161e0b4c26981030aa50b4e579936d161109062e38279042e0902136c7e515ea2c744748b16847b03fc02c823d04da13ac004923d0fdd09b602d826d1616197c0a585772dd509b62759389229e06a458585192fb6197c26982eb029609b4be8964084db2abc20f8b50847b03fc02c8009047a09b416b800905a612842f5814b2dd60f0c2bbc2ef2fa10f0e33083a32db60ba2169c26d05ae00240d483c305a6485a2a9c4a32eea31d4a068d6c8787435417442d78aa6002411eca8f05ae0f0c177823c8aa700242a9875d02965bac90a8c35106e5e74538455f8a42071466f455380121d74250cd1717110f0e54b814b186a5baa1d1c6370cc22d842cf8a7084db09b41d18acd00120f0c57743a3801212848b3814b05de5f4433083a28943002468b8abc84db09b425095f123ee0bac16b854782965bac3dd927d2ea50b5e16b8b8c8943086c177814b0012589c23542d787862eb2136c2d72be247dc175814b1a2e09b216bc2ef05ae17b4184821b09422ae42af44a1ad862d2a16bc14b0612086c16b43c38cca1a0a1d1cac90cd627421a1c14b072e0f0cb1f426d8612086c48a82d7171108f63328742843b158446540ff80b208744e180ff047a087402c826d2d0e2c0427481a92ed2291cbb180f111ba5174494973d115109b607f823d00b208745a48aab04da2c7c1a182870a462c7c2f6866b06164d421a1c42f0bda19ac27485fb262a0d0c185868b168a48ac9ae426d963e2d24555826d160108f610e8059138608f2137cf9b1bf6056c7b2423d81fe087402c823d0352128451383a32d0e02cc27484dd2c320c1c2a9421f843e) (ReplayFast.packedGroup 6 0x135ca26948f248a326cb9981b7051a0a3c804939105320a7cb8c90951e0e04e48b641d9864a00dc0ec8253078e03f41528665033e0d0a152cb470fce2a5a0ecc0fd006e076415280fd006e13dc17b82d718310a96b998551054a45e4407879b28110a9660c8a9722ae0a9441242f7894a097a0ecc03701fa076427b84bd04a60bdc1e384a50cca35d4298819f16050bde5be8b47152e0f1c3c241d981fa13dc01b82a306760f9c25284db1c2a07640498b7f0d6a207c414923f0dde0bdc26543e796fa4eec60c43c785de334a1c4c661270a4a921b0c2f90b350d161a285410cc2589467443458d9e20cc418879d24160d141a8c4a909965ba4a3d4345963a5ee4564434389ee60f45a38665020615a42cc88d684bf12f4b234241894a0faa01bc0fd048200dc12f85d708624914004830319365ccc1f3828f12564ba43f0884105fe4b1c09d92d084bf13dc35685d7248a17d41ce8009120a326c2de828f044e026c5434037806e0d0c004825f276e2f4212fc009068600dc0b3825f24b229ccb8e8b1e84bf090407e8009073a13dc1a2853f167e20548ee88a304be136408483111d0a5c8a1a2c037068600241a28a731596171c13c821706a10d5e8298fd1053a3b221a8c66d0616470473081d303aa15443ee8bca868b00dc1a1800902ce49621a1c037064b03f433593850f32502217bc15b09f9090601b80fd05ee090400484f709b6059c1928303217d0c96631833b064a2ac4c0d8a2a864b059c2f68325149a2d8c33684c0864b17b41cb91e914e659245e14241801203f401b82f709ee136c120830305fe42fa120c33b18c64e0c27b84db21b638541208093064a17b4519433bacb2501c19d416785fa059a17fc2f905de0bf452342f7801200dc17b82ff17a247a45af42ff81fa0bfc5398b4f16c50bfeb0583f085ef03f401b82f727062de489d82a50f690bde07e979510660a963ce940884830c2c55a403781fa13dc3ac8009006e07241208c9b291e0a3c9c88a8684830a8c1208bd914ea2d942bb85d1072e024c4138cd90f061ce41db8415054a2f12120c2a304822a645bf85d3012644ec8e487b7082a336439c8c05054b07149f09653047509062bb881f247e076426485d10fa100de00482a301fa1d6427b824105ee00dc5ec893314ea2f4c8ab881f22f60d0c566825f176e2c8212fc603073a49248ee8757265e235414286571a0a44c41ab83510c720f1cb7a403784be002415182ff054a00da17fcb490fce2a62152c5c31565097e00482ff00120a8c27b825f09b25ebc237425f854a171c12f42f7801203f427b830305ee2f6453a8bd306862b343ab81cb178a071426c900e868758e45e242f780120bdc17fcc17152a174412f42f781fa002418182a50b8e0bdc40a8757039613dc12f8c0509b2042462242f781fa002415282a305ae2bc4a04879f0e720e9c60242d78f42155a152c0091532170c12fc557242a2a82120c00901fa0a9412f82a309ee136c699824114b22dec5bf85c71481097e07e800904be0a965ec8a7517a62d942e185770126108436a882685470bf41a1425f85d603f427b800909b6090452c8b7b16fe171c6bf8a408483076489d8b4f242a155c60b41d995324eec52c41c78b8214ca0a4ca4b14c6296c1cb84a3083502c6058830101e1051e04f97f5014103f602c80b101e206a4004830112ce5ebc03f8345039902c602c800f138602460078059012211840d484e901fa5a1c05896a281fb1284274866d028e2b2c07e8ae8828f19b42f6830b0da2350c9a740fdaf2a36149a740af80460d82048c059001e118404880af01fa2f6c17440fd80b2003c2308091015e03f402c80f128f2207c89688250bbe06a427482fd028e09048ee80b104ee182c28e4147a8f220943a6805901e2051c9ff814881fb0164007846127060242058c1a909d25da46919762815f0164078800f08c207643369383015e2f1c2f2919e815f170c057890f0fed02be2ef8059001e13a40d49667015e105421d84350c2e21043b340af80b203c400781d90d020a9427481a92cce0f8c479851d0a3616ec25c940d016202bc26e884112760ea418d81e90402081c13b92e11d2632f46df8cd706f205ec08f8da9007a59e2048c2a301222f4c0e38bd681230a8c02c81a905fa4ebc40f809105d20b04332970d0b1a157a048c2a3001e01642e180fd04be0244bb48145128103f600780f100b2051c07e42a380b2003c27482a305ee0a3c21e42a381e2016400781d905462f345e98523180e19c49d642a380b203c400781d9275e155c4138825242a1f9415196a918150a8e02c800f09d206a4b3382a3082a10ec21784351082028418d82770b16504428782d285471a0402c80f1001e076415284e90352599c1f188f30a3a146c2dd84b9281a137405880af07522104036831b03d20804103827725c23a4c6df888b19ae05ec267811f1b52165401e89e523e1076627481a903b210bcb0c84dd05ad07662fd84e92cce23cc28e851b021616ec26e80b1015e1c3c98a893b1b7e0d5c0ec81530049097e3378665181d09061c4866d0da248bc5638ac5127a2b22048c3e3275e209c93d809117a62b345eb97a1179902469d7882501225aa45724091a75e2094b548c0b0122303a0eec67329b9071e2e182fd10ad05265eb846b1591051e27481a92cce)) (q (ReplayFast.packedGroup 6 0x1ab411283c10be2079a00fc107003e14c629881de8503151c140856b031a46043e94281801e0c6c18a8547034a0684303856b240e063408a83030d5a08947258905280e4e44ad989250782175c45b806f0abe18741eb916d03d2155414090748abf157c319456b8636151c0bb8e968abf084c2234557835219e401995ed092e1a9402387e08aa738a41568e5c811f154c047823330ce38922a9cd8f12e236ca2a3c31b0a8706a426c45418c6218cc2f897a28a6746046df4531909a079a235d48708d5149e017802d1ffd14962a29880892b3cfc158904680c3042c08480612b8111ae24a843d0cae256a088c6790221089e171864b05ca089c9249207031a11ac05a43d38fd60f4c56781f912e2619c0388dbc899f4e4494844cb8d5a19141f344c98cfe59dcb738575122d1286b969468891319fc1af448395363a242d243c796620f1a237d65f044209ac07f8c3e88d753dc44f802512aa2cda230c493008e255a21ec63b0c82125221dc4890906223221ac37706d64402218d3a911a10f1e59e8c6f02423a1a1c9c70f031508be1178393221e0dd487443a1a65e0a42117c377078d0496463822f02490ca68de83a107b60194194442583ce079400d80630169106e1a78aa485fb0e2cae442ef85f20bbc65882fc87435c5c1d083da87e30be444243e780fa0e22092cf8d024a04a475243c786e20de487843a383ea07dc72d439386e60dec8764389a8ba255c08a815686c312dc25a806c86a314a474d434583be1534302434385f20bbc59d8a39006e28f219dc05500a60b2a17ec2f905de0f1c4768a44811b0234012426d85de0be451e8b3b083a28e212fc919092d096e10191be84ab13e412d423d84d60354ad993910d2507661748bdb306d073616d8aa682930ba40a48aba833f14a4b89411182160424a06811082d30dfc22a4167a7521b4a0afc0d71ac5041626c96ad1bee057c7b040fd9dae3d740af8df281633d946ec8ee280ff0dfc2a140798842313a01bc41d247613fa007c00f00fe01e400a80b123ee00dc11e85d5229a190cbfb81a906325ebc14781cc80f301fc00780fd0baa01e401b8009273e4a1cb2682eb072604145c48b1d0a8e2b22082d39f020a13dc0a4d819267d03f603c800f001205240b38b1d060253dcbd781cf01f9059e007800900f205245eb800f001201e41778037171217ac4848a708293003c004803709ee13d427b84bd0952447203fc07f002a06a40078037047a0c0418b97af12ce0cec00496fd039901fe007800900f200dc03f8b8922ce1ed40a49287276a2f220a4c079001e002401b8b8917ae051e336845280ff003c0048079006e01fc9cf9287020a1ec40a34105960a2e14331868280ff003c0048079006e041403f8147a7d64cfa082cc83171a040c1c4407f806e13dc27a807f001e002425e85e1250a31240859123223a0f34c1e8343117103ae27a911680ff01e4007803702924e7c943807f16be2e1c58d8bc714de148c2f3859e80ff003c01b807902924a1c9cf807f09ee11346b380eb16962c145c28c0d14b503ae01b807900fe13dc2269117020a051c0758e0f216e05a40b18faf02e63db2082c1051b42501c8e9410582e659646b840eb89ee00dc226800f00f201fc88a86c105d6445c6b4939f00121aa40a38e0f01d63db40ad84ff0f8a1f04528826c81d705cc0758105235a0c6cbc786010019052603f84f709ea13dca60407f80fe2d2c2108b8680ff10749fd407980f2097c007807f250e4e7c0048079006e05243328167050e50242918cbe829307645d0407f806e01e427b84f5001e002425e849f223901e6078800f00f20e64c01825280f3003c058805923ee03c401b81a9001201fcbd7814905f20eca007c037033e003c12a8079250e2f2c2918671107501e60cf8037001e01e412acb8b05fa4a1c5c286712fb1003e01b825504be003a12ac19f006e095400792870ce62e8c29188d684ab4ebc40f923f04a90d0e0a2839913a50c9614582d786060c52152c57b1509097e24f933e83b3148c33788d6833f00dc00784f709ea13dcc18416785de067a07ec34314e100debcf803703b2059c12f80fd09ee0a9417c82d708625e4c25e9661064a0d441a285ed153e2b24330836086a313dc25e8b21307a052c7b781032ec10c96180887d02e64b4216bc5d50bea03f427b974b18ca0b5c192866106c22bd404983970ba630e41a88a9f2ef2105445443518bda085c89b432585f22d943c28b2085af2f5c58e8b61072e0d843d786cd07450a9612f80fd09ee29c415282d714760c0425e944d21750b5e86a8a7484bf03f412f832505f20d441f3866106c20b5c58d43e785d25c7458e435185f213dc18094f7097a5ebc0e7834305ae4fac76e4343a2c62f02192ca7114de0b5e2ef83512f39097e07e84f714ea094c1e38b210432052c16c87610f3a60f48b9416784be076401b82d702ce0d0c192866106c20f9c9478b1e87cf03f401b81d902ce0b5c12f8343064a19846319395159617b43678351906620c43ce920b06a10c965ea832518c620b49178ac8868729c45398661228e495c0a585ed1476318c515432597aa2c742e8859c84bf03f401b84f704be03f40ec803705ae0c9433093eb24123142192cbd505d20bde336920885af03f427b983d04bd0a9617586a909ee5dbc362863f097a) (q (ReplayFast.packedGroup 6 0x6a404084d7280e3802040c31b02ee05cc15f80810262367407e8103055a3a3a0e6c2c105d104c616b8315063605e41358b970bb206a4007942100120c04c2484ef0d520afc0c7801f047a56cca2382052b0e176c09881031b7104c6174947b15d5020618d800f28420b5c0048315060205cc15f80811b3a03f4160890081030c6c0bb800f09de0b5c35481a50352007ca1095b32722006c0408ea9234a511c2089441071a0d12040c2d7062a0c6cad980810bb205dc00781310c76190435f977f092d04c616b831506020c6cad984010036003ca10801f031e06a400484ef039a1764c248179025e05dc0b986a9057e119436183d1039e23acc3891a7011e0a049b28a89045e09246e88db90262221408d871704fa1bea140c2811bf10736c2482e915d607342f6947a85af0c6c16b839f835260c2194cf0d1ee6058485f42d7863605dc0d48e6c8427073c2bf8212811f023c83842bf826e0c6a140c41d065109be443985b224508de28e985b0a3108ce755829d1efd078627c97711edd050e624810a826336e43fd8dd0811b38140ce408b9e9a0784719401f803e04c40b78317001e02346f2831b051a010c089892b028608cc18085d5230204540ab808b080a09bc22383db070e221a119c16f230224ba0a1c28d050104c6046800f026208cc146828f0286068418886c5087a1b4c751414384660a2c1468131011a007c007818b2cce60ecbf29533028608dc15f843912f908de0048381046e0d6c2c28964857f04c4007808d04660a2cbf285d51d462e3c98041438926050c20d4233803e0c5409885d5001e3734046831b034208cc36180090602069496e84d70baa08cc36181711efa00840cf84a105ae0afc17e8492833f1754354867f0be2067a16bc4a106be110415f4131803e003c098839f008e11f4239838105ae0a34147893906c20c5c18183d38cba39f21cfc08d001e0b5c145828f073e06a4b7086e9171e13721cfc08d30610e467768e0302d642a2194cdb7064b0fa454e42d78262003c18d83150aae37340d08549098d089e6db9065203e096472b4131811a007c00784932a66050c11381a905ae56d426f813106220ae2098c00f011a1a9c00f95330286124c11381a9034a05c416b95b109be56d42328325026218ccb8d837f11ca55ea192c01f011a003c24995330286089c0d482d709be3a5a16bc00f011a124c00f95330286089c0d280470bae0b5c1468be91232111c886839e85af023400f800f092654cc0a1822702e23df42eb81a9008e0b5c53084d9064a15045d8884d088d0c9624a9096844f011c18d828b2fca0d3c495408d803e05cc007808d044e3794272826f89ae5c8a113c00f003e05fc0b9826f090211c46f2831b044e54cc18b830128ba35ac3549871111a1afcb91426f803e05fc0be800f02e6379418d828d051e089ca99826f16ba047c1d48317060251746b580090516139430381431a260d9cb3b8441000661244c28c530ac635c4710842712164d9a137c5d7008e11dc0a18be91232111c1cf4227803e05cc00784e51bca023449741858cf257b424b408daa66007a000c3690001007e007801f051a0a2c147808d00821c3c0c28311035206840bc8175122e089cb3b813707221754bb786c509ae5984751844706510616046870f1b7e003c00f828b051e02348c081090e325f8a046c01f051e0a2c007808d034209bc00f808d03520c440c28c03003e0614b42808d034206a418883251b2e136c15c432583520bfc3b24185801e508400f808d03520614004887d07a60c44192817721850f4e1779848864b003ca10984905de2b4a0c2c01f011a06840d48311051a0614192839105ca1364a2f83df0882111c00b833c87230bfc0584325803e02340d48311051e38fc17f832502ee118a192c01f011a0c441478e3f05fe06a426c90811cee428a0c2c137011b007c146800f011a13940c28281808626044be426f800659dc671408d803e0234b4285330305023600f828d001e062499b8183062e3a9c0899181090a1234223808d0d52002443e9849308a547435f865908024b846df408da66e007c146800f0306044c223828f00da06242459181022a3a9c18b8303044a2414492826f29b60232137c6ad0bae59ec30f839107a235e20c6c06104dd007e18d801f02f204dc38788b8803f0c6c303801f280e063409b83d2831b007c18d81a909ad023e8368e5720d60f847ac401f8636007c2ea81a503420634140808f0a621504011801b088256cc545833d2e3655e2140d72f08061104545408f801e0c6c00f85d5011e5cbc2fb84c90b41023e18d81a5003e17540c6828110fa04dc0e580450342181c2a0844703d222e40079421026e05dc6ce80fd107a023c4424281899e0f342a0418d8636007c09b800f0d5206a40d281a10c0e0634ba4986310160f4c9c895b30782007400d81cf0abe56ec30e9682831b0c6c09b82811172003c18d801f0502063443e83150d7e1aa423295b3079a0f4420089590b56123c87c91091d063dd41f09116811f0ab40474281863605dc09b810314d508ce21e85491bd9007e18d801f02f2151c89140ed9fee41841198dfe803f0c5418d81a50502321c2aa831b03420a0400f85470c0e0f4a00fc315020e007c07685a91b4d007e083801f102a0c921e9c3d31eb5155626783032722) (ReplayFast.packedGroup 6 0x1afc36080e108760222070d45d04d603f4a80408981620c0c0008029235a003c27884e509de05cc0bf8721020a5c8c36086bf02fa612403f830d01f24784354945d110a240404486492e26176c12d86051b6e153419281490aa210742e384a912890226007800109e21394277802902e605fc39091ad020a05f4a2e950301620c348f088853096388c18197230d82612403f80f9025e5bf4354856308ca27c4a8086051b6e5e3c044832502920384114841d04f6047c2de8d7106ce0fd2082c00f005205cc05883030baa00040bf8721061a46b4a2e972301f21afc0cf95010b4236dc00784f1005205cc00091ad23c22214a2e9503300227f2058c001005205cc39091ad026100a600784e5000202c4a87802900661a642a581cc805300a400780010162543c272810500120c3c2db4105801e000405881052a1e19e401487ff027a05dc17182c7034a190c32b825f0d3904160588029001e139400082bb00120c0c17f81048163003c2728001024a0c3c0a180b105c60b9432185a9229a0732058c14300020494007830f062605e409e802909e20b2c101826b01620fc46ce4125805203560a18dbe805305a4000800f09ca04941879407005204f497b8ded0716035418985492b660074ab184ef09e2309c71f818f0e1e11941a190b11eca398c85b83e1215900a600081252b660354007830f1c7e0c4c00e940702ee063c0a184ef02d24bdc2ec863b0c821b2424b985b07a200a400784ef09ca0d0cb9841698002049400784e5061e050c0e6412582d200240924169801e13940008125086205a4b7e83011c7d05a60928143001e13940008dd50226121424696fd0596026c1068401063261246bc86a930b61afca8e865882af5bf40504125828604940074143aa1e0002092c4e51c69047e0c981912635008621e914d0b52008207ec67f06a10296364914d2b9210f2049d66f26465962046c67909624f72045c6790cb638dc01986a081030acc813407f88225472014c6330c620e0c2f8835e804300840aa94f705c2192c23040218926011c235401fabfe04c2000c081003e003ca108465011601fc27b81a901fa1aa400481692a66050cb0183012cce5c8c8f086bf0d8251746b5856330e2000425784b30a1e2544b0f888500420454acc847524e900866b88651023e60ec0c597e50452224c55283e304ce07a46728c7b0dce59e438880930051000600f80fd00120204045807f035205a4a99800f02860c04b01972328ba35acc3884d300421afc19f91e12cce1aa427b94210a3a1f8c0b5811502f6055c14b806f091e04bc4b181250ac611940008247050a2544a54836703c63ec46f18de91c0e023419087230e4e1dd494f86f9069602941d188628003037c0928901169a0a449948c7f03d2378c6f48e0707c600020b5c0212cce60ec0c5849307120fec1bf848882d339546df8d7909a65a120b3cda302c23d3207ec07f035213dc0458081003e003c07e95330286580cb33972302ce12c425784b30a1e0c0c4a88d7105ba0b7c0a9815509ba0ea40b4959908ea0f4a0b4c6512cce047c0c597e511262a946b783e303d2081c6d48563037e00f4b3c802506aa31ea0b3c1a92cce54cca10851d0fc6037c0b386ad05ba0b7c594815302aa1374217843f07760f2c4bc8ce312a216f410381bf0c0a19fc1ac94fa82cf06a427941438352580c098c169076503f603f81a90116020472a80fc80ff022c040800f026206840d2831100fe059c00486c709ae4bdc321814302de0b8a0b3c08b306101fe098813701020c440d281a10116007c007942108ca059c0b7817102d600240a192f7229a456cb018391126e0fc412382851146245c03f8493299e0bf40cc407f801e119403f834f033309b451a416b826204dc040831102d6136415c416b8102580c0b3c00f010204c41888137039a508400481ce828710f40b38ea28263022c09881431c9905a670d8dcb02d63aaa0a1c081011604c4b0185ac8263460467840fd9b7e54b40c4408b8332079c18080810622002400784e5309203f4045817d1bca51748f08d6b028604c430d414384663e4a045c6a9001e11940b48dbf0c321afc970870f307e0f4420081831d4e54746d0848f03c2022a07ec1e701020c4400784ef09ca007c8c0940d028654cc0308c7303f203f47d141f99862056c5b641e78332002400784e50102508418b8173026e152c32182e3039f612497482ef258d05760ae8e988333003c272808103320c440b98137039b13641944199801e139426c81692a663794b9141699af2018471c4131855a388a07ecb6d130a30c40ad82ad1e35020616b8009063606a4098800f062a002c04080fc82630c6c040813102de399a098c00f003e0c6c16b8081026205a415f88b882d30c5418080090d5206948868e090e1e501cad99391191a481c2ec801b080246c40f38169085a084c48b41698bb21aa4205840f091e1afc8979260826304c418d81a9001e0b5c18a830101020afc0d2801f033222e40b7945d092605a491c956b1cd5066618d81a901020afc886870f025e43747888e831eea41ec84f911d0056336c05e82511b3607e494f91232c3660fc88b413181020b5c00480fd803e073484f408185ae0c54004831b0352063c00f800f0102127400582e9033213f43e187cf07d5020618d8173057e))))) (q (q (q (ReplayFast.packedGroup 6 0x59400080e9005e0c04211925f195d041601c84d881f361cc211407d807205640b385ab0b4601f42c8862d27522f9203ec15900020522030c00102b216ac2d1862d2a9500e601c85051b0d012e0ac813d2a9500e60c985a30c7e018401c8199229900e603081050072543ca99918103b237bc0ac810b00d2622407c807c807301842d1863f229a147408284d30c8e16ac01c86db0eb2012cab48301061a05740bf8b970d7a0c2c63541498a5215fcaa5404b8b4605642d58148807305a42d1863f229a147427b86470b5614a42958c1f02be55a40e68301061a355436d8c6b09d213941b2818100960564074802f065e2e5c4808c21007233d41618d1a839b168c31f914d183e057cab486470b56194c32a864d129658ec186807d0db631ac94c875906161af2082c4d302b204120a4c5290c6207642bf814880c3628c0304199861e0c440ec407d82b216ac2d1862b039a544c24d406183c2018403e416b8b56168c2ac415f82b203a42d585a30a5218c42bf95131ae6117463c407d82be580c0ec807d02b25bf404d415f833216d432a815f05ce05642d585a30a5a05ac6b58d150ab20564c4c8069041e0564165416b82b216ac2d185290c6215fc0b58ca915a106660cc81e1953613720ecc1590b56168c29486310afe61aa0ccc51d09ee056432385ab0b4614a40ec96032cd618c436d857f195213a40cc41d98b6a19546d3419989ca0564294857f0a5602441b295132aea27d20bdc2f5185505666c0817b033218fc2d1815882f706a40bd41cd839a07f40f88cea839b34a40f78cf8833f03a41978529236a0efa0bdc17b281a06640cf95690399073e0748d391b1630ec2978ce6839b34e463e829f19cd067e0cc831d033205ec34d819f2a8207320cfc199063a067c0e783cd02f61a6c0a441cf83320c74aa0817b0d3632a4c41800101d20cbc8da8a0a839b03a41978d351a1235f46708d4919e5067e6c081cd02f6191c31f869f033e0e2c2d185ab0c5a143c5928149aa8205220cfc1cd195216ac2d186310002067a0e6c199111e05ea0ccc1991b01067e0748a0b066a275a0ccc17b0066191c31f819f0276543c0cc81cc806712c401941cd897e0e3c34f419f82f6067c00492ac833f067c323863f0d3e05ec0e685ab0b4614a4ab4820b0c6261820e6c19f30e10526074832f0291067e0cc85290a5605ec01988170d36550400080e9065e542ca3991b5141106660bd81938a06361a0c8c0392c7662aa061c04b1966030c612400f801e03a20bdc63f0c8e1a84a87816682d734c446c8c6682cb059466781f319a104b609698a7198100e601f8039189505a6ab68d4a82cf03a41979526825b04b40958cb482cb333c67f415f8f92328464e816118b9057627b84e501e105668a684d88027004c029810682af035c0af80a082a712f40544149a36a61cc0d641318b56168c098862c8287015c02a8be4827b332463e815902ca32b4b018c3a8263622c3184125a1a213e486c411f851a111a040cc43055a0202082d40701425a1421440f9987633240ad8cac81c31ae40b3815d1d55035603480a580d60b2a049c385089d01fe1e6844c80530f34a8340218b0a18ca007c36906e6354a000c02900fe0004004839e8003000403f830f001e008436380a48043000403f800f061e024c010889f26620ae2010c00100fe0bfc007830f217d003e06a807f000206a4187813d0052003c16593a9014a008426b816f15aa4bda052c00f005201fc000830f062604f4165806b04060294a87820901265084429888507210296728826b02ea029206ac54300fd02c651881550049024e04980292245024e03f8001027a0b2c03594072b920f44000950f00524d8a03fc0e101620b4c03f80b10052000406a870f01260622070c001005202c403f80e109a603e4a068e4c81f300240ab40e180fe02c400080d5801210c203fc00f005201fc08880b1096200cc042807f001e02c425884d880ff02c403f810505a501fe08280b100023334070850f00fe543c27b814128620b2c0f4820909ba0ea406a817b1aa22fdc07c8dbb1ae20de421587950e920a0cc258e110f590416387807f81620414169810500fe0004058800f0052333407094310676543c28786331aa20c640c5848108ea0f4c0ec410580021c8403f40fd9ca2491a070c0b108620002058c001005202c407091ad1c99038606a80b1805208dc387800f0052000415d826f00fe4b74b0196592cde014405b96fd0d0219e40048d9509960f9c5948393063250f405880fd090e1a4407040fd801e00042328fb52e4a048c082407f831200a607e800f00fe00a40b98001235a13944978301026103f6014807f02aa054c00786ad02fa05cc00091ad09ca119496e96032cb259bc05b96fd2e020c643408009006650f491983c7016203f434b91a7020b611488d8fb5222a10d467e40fd805205ccc22800f09ca000415d80e19b5e2fb453d93ed055102c631989350bae1a4419383d680ff003c03f802902e600048d684e500120c0c18c8d951c8d01fe00784e500fe00040148173235a564c96e80b10002003c2728029235a05cc03f8141098e564c96e8387071611e4238831906065c8c35f86c10906135a058c30d026102260f8874680ff02c418186a900020c3400784e5005205cc0bf872102fa46b4c24972300fe) (ReplayFast.packedGroup 6 0x5644d5942113525d3c4d38673049105a60b489b282b305640c989a882b31af412f89b709d64f0c91e938902b226ca12fd383293d064ea4f89a310921394a1089b7035243544d984b103261462124c39913521fb433a89b100b61074c0389b50cb64a1c34e89af0aa214f211ecdb720c902ae05589fb0cca288a0aec15d0c2507461c785af182907362818074832701d4258819300b60bdc35781490399064e0c980fb00ea12c428186af278605240e8895d143d074625d84b103a216ea0fcc191136e0c144e541d18972164c0568840832701d425d84b90962140c35781930b76034430841bfa63e299a0c9c6af06060c6207dc075097612e4287892b01f618d20aac1d52089035698f8b5880eb01d406a84eb247a134ca1084eb0a3a453cbcf93df0b76020cafe8bbf030d03e64e289c7050e440c4dd40d580ea134c00080d501f2055400481330cda062c6408d8282ab272c4ee86f5026627b44bd8a190a46179c8b387b72f562682099c439120d03e606a800100ea04cc07c84d311b605540c5c193137105562ef866d2e8904ce06a800101f21bd206ac07501aa00042698253001204cc180887d06320c5c3629675028a0a3416586bd032260a448a89ce826701d400083970cda0c0443e9675028a1af42f684cd242a20dc0c886d081ab000403a84d301f203544ee845113ad03561cb82530cda0c0418c8317041a0354b7e8291006249240a281330a3a5d8c63f413389d2133409e920281f3002403a401f803e038203ac1650a0a01d491e816500ea03e48a78505271213dc9e19421138603c40aa80d32bfa5cd400c8133022d055627b80f10a0a16ec0c5813380d2019c0998587062e03f4175881d138e26cc18281f88107020cafe40f9a29e14149c4939b28422fac58582dd05be566c91e81550c9257f42dd806900ce4f7c1b181e5078a23c407c81d1037d07e651096ed138d05a616d89a282b326d44d88159135d03f60b489f681330c3417040758002059420a8075144a13742178445087e110c0fc89eb143a459c3db92150fca20dcbce8a2110821a942a8831b04ee283c2e0861480eb00040b2850509ba0ea41e684f71f6e447470b812b0182026402495d70ba21c943588b33103e025c91f80750999003e00780fc82af003c0ab4239801e163a11bc00f078108ce007882e810f003c04340ef801e03ba117c00f2cf508a60078268843f003ca47421b801e098a07ac00f01e90786007946e83b3003c2de41b78ba2173c52c4165836e05920b4c2db137905960b2816903b2289437086ed0a3a07844fc41f98bda177c4da96db143907864e4866b09d21e244f541d982d2059426e81d90a3a07e49ca81e12db613940a180ab09d2084ebd289e883f3272c27489ed22ce485441483b483b305a40b284dd0a3a07640fc96db09d219b410981912f49084e4dd89a713c64eccbab41f989ca07e44e289f50cd613a43c489e683f3170c9c1921309d2277a0ecc9cb03b2287c2eb96db29d628445fd89b71432172410d85e909d21a244f641f3a63e27b20ecc5c309d2073a0b4c1650a3a076451284e909ca05a20f3d157134107860f0928f09ca02aa0f0ca1f09d2170c90981e683b3059426e81d90a3a1394b6d89ad09d207342f6866d03225e940f086d083b3059428e93b7143e13a42e181d913d9079e4f4939513d9078641994dd13c5076656d931e839f484c4f641cd93f619cc56d97d882cb05940dbc4eb0a39067e2eb94ea833b0c841a5416582ca14720ccc5c30b9e275a0c9d0d513b10646183823882d728749c189f482d327e4c0289ea82cf16a42d8862a82cb13dc272809082bf0284bd2415d85f60bc44c640b1a9ee02c20acd47927b620920a4c4f7058a0242050c307138d027e050968500c6027a0a1c9c7061226ca055c6613025027ea01809f014209ac00d80aa827b177c2f589e6826304740ce408d919e18ca045c08d01150176034805c802312d4008412d8bfa087a08cc5c507dd0416095885a81f329e40c440e981762a0a061c1b705a901f601686f680c313dc38f405d80d629da025c5cb00b9004621e8a28801f36040ac86470ca616d432a800f00ae0044025851128962a4c0b984f1246200047324011801e014c02b81590022131c025c00f30ea05640a18047008a010c2948d77193251cc4918d58802305640078143008e011402186470ca614a40088a930096143c6498b988097003c00886530c8e2a4c029805702b2130c28e40118a0a056400781430a06015c31780111952011c0229569033d0046c3a81590286011c0218529124e25344b08d452ae9003e6c3807d001e0044030985b2ad2073a01cc0df009500460078311001e00e40ac800100c20044186807d2ace55a40ac80e9065e54d48da8a0c80970e2c4b5401180c201f413984fb001e0644ab4800101d200bc025830d051a0a2c643921d018623bc08c81350022497c45e40c382b203a42949535142a31f422e87bc80fb0564000816b00c3168c31f8061229a0412030c00f02b22becc47803906225474c24400f80c2041403e803902b214a431f857f0d8a14b4a9581590a5215fc32385ab0b6a19542d180010c62559cc2d800f02e61f6c91880f90eb1003e0ac85290afe191c00787db0eb1003e06181590a5215fc098812d0b56168c3188273001e4aacc55852d2a56)) (q (ReplayFast.packedGroup 6 0x41ec0bc8e5702e63d6400981e50a72069448b86d307160e1c836907120d60c84116401ba0f605cc7ac81791cae01dc0cf8f2920ca004c013871d055a415c0ef801b034a0c3c82e809b00ce09f2013c00708ca067c794846720da009c83e907b02f2004c046837f20e238bc023408d808a245a013c3830a4a15140574007a0f605cc7ac81791cae01dc0cf8f2901ce4194013907300be1c5c385800720e238bc97a95831b36029c836901f048e0f8c745907b02e63d640cf8f2901ce009c839805f0e2e1c2c0bc8e57000e41c4717906500ee560c80f8d9b048e0232047c001143d023683e8047ab0250dc7ea4007833e3ca483d81731eb2039c013907300be1c5c3bd81791cae01dc01d8013008e0d9c1c6838506fe41ac836802f0642067400385390a7606bc0f1404781ba067c7949065002606840464027833e3ca483d817320ca05e4009813f02c6009c06e808c804f41ec0b9817902c6004c0138047122d009e83d817920e238bc0cf8f2902e6419472b80051a2241b4047802706d60d1c76582ad1056415a0b1c38b070e0e04047408d9972075a033c1631bd5004e0338db10025019e0cf801305764bac7c5402984da395a013c97302f241ea009c06700c601ac82b891b0412084480f8fd520fa06c40d18f8b004e02340099071005241b40b283a920f20f448358dab06420cdc3b8876d0e661dd4a3284ed048e0f8caaa897282cb41c4108808d04123f54031806b00ce246c80f81e900c650b47ac822f019200b401e86e7253e4bd40b24029a0ae0844013808d04123f54016806300d6019c48d901f007a068c7c5801320e203240f480290002497a014c11d0256048c79490732b3a3b2a009c02700d60014009802920f1004e82b802703d601ac00281a31f16004ca2a907880270f8c10482111b5641ac0468fd5005a018c03580671236407c01e907d03d200143038c9b285a004ca018f591cae5074384876b0ef21be4276856f023a04ac83686811e522bdc839408da0fa00141bc837506de41c4835906d03825434191808c804f009c82b422f823a048c1428f28804f068c7c58deb04123f54016806300d6019c48d901f036208440f49065004e395c1178f290567060483d4285a3023b2a141cf5904db05fc83d422fa0ca018c03580671236075e159901e804f030480f803d20fa01c412c95830e121cc40eb82b30a7214ec794802720e604acbbb41a3833e3ca4031806b00ce246c80f82b32339067e0bb907a812b0e345454005800a41e2021c1fd0e8d004e06080bb02ca37aa002c283000a3ca4021849d034601d2002d079000a41c4282907a800b0254002819f20f2004c03a409584da41e2002c19f1f16032483c811d09ee343476580e3045e37ac2b981970e461c94394929f0e222ccc3b787932a7619cc40086ff0e5a1fdc3cc80951cae010403a849d08be0dc41d78d192b56351c395842b000a171c2b296d8812b576c45395a100e20eac1d88823012908be83c822f050741cc136c50320f508be765819f1f16032483c849d06ee1c3c03a8e57008e41b44b98b728347141c83d419fa0f6141c83c4165a806395a0a4c423134103ee3878e56819b178c2ad87f52f410246314851e806b12c433c80350f661904c3786a5012218cc224844b1081024604884b1006a1a9410686790f661904c3782c900ea25d40664091896200d43528313096200d4319850d012100d627280350af615f42b884b1034604cc28e832b12e900d625884e504d9005e22182830afa15ec00b84b10dda139413681a2802f1fb400b82830af615f42a88443033e57c40e4814902ca12ec34786950d3603ec11780351b99059622180fb045e068c0b2422f90ce215443d853510b103ee2eb85f5045e326a048c26d0355005eaf880fb057e06ac14188992be2110c07d87ed057e141c27b8017248a09b4add80910026011c020828510a90afe221816481f72264221819f2be212c428885031026052414185510886067c07d885910ce220c42a416582ca147a14bd5f1128e24ec0b242858d0a3bec22e8e7a85070a140d596ab088616bc14183c300a6015402b9894850b5aac22182830a3e12e42d783c30bae0f5c19e801d25c10a0e142844305050a1622185d70c565aac25d84b90c6a0a341424283ad560a0caf88164850b005cc4a833d07b10a0e1899316819b1a94189851e819711d4239845908b611c425a8679096e369401984b108ca0f8c20485a7073a453419e84d5222a41e488390f71e8218342ae80cb116600bc3bb877d166603340f4804d023655f478640cd896e00cc25a8041019a0d8421b8e15019e53e46a34281a33606d48df96f484fb0b445de427b84a203a20aec2ff02b909ce258805a84df01d428c426d80864892134c4f100b1099ea10805884c701d428b425f8002273a07ed41324cd03e694380fd01f2002412440fd84be03e6131939f0012271c14389c5131a171c07c984911361074bcf89ba81f34e7c1438009138e098c4e2855b0eaa064c273930d01f203f2131c2630012099c943824884cf098c9cf9287050d098e2f9800904c649e4c24426389ee148c9cf800904be18f44e397490cc60b04c0c84d70e5e200c40787b50d1a459c2a897331375097e29182db0ce2002440187b522ce5e7c4f4424985b628520c9c169136e58044d1416982d2) (q (ReplayFast.packedGroup 6 0x13dc05097c7014e050c0af82472db600840f4884b0dea199c0c58397040a105421c850f0a2a14240168d830bd6459c9718d7b20ea15a47d987b70666031c0918d2d04fe5eac46642058bee18ccbbc89590aa216fc96c87a6804303f4010415f8286028425984af2f8e12c40af812508721bd433381912f4a360a0afd431014212cc25780a71b99050e05084b1142a12c4be38a230cd2050c29184b3095e029c0d4820509ba1ba40af89e8840b5d0c41d89e8828712c4be38a23096612bc05396db1936050c10940a1896208141748a150142285429180f9144619a45068c4d14ba2672050c4b105d22884050942114450286050896c840b081416d89c4840b081416d849d0c7a27241438663263226e448689c0840b12741028b2f050d0816258895f049107ae1808dfd0631078ea0983ea804b0d6c01241e1851e05420ebc13502c501068079437209100a60208028839b010414b41c1808207320d8c04104dd06be020826280eb010403a40b1808202c201cc0410071047e020811e835701041a041a380820d820cfc041122d067602082a4832b01044c741898082111a0b4c0410355059602087e082c70104477415b8082153a0a8c04116310496020863481fb01044ba40fb808225aa07ac04112c503be020895481cf01044a840e58082251a06cc0411275032e02087f2815f010449840a7808224aa04dc04112510236020892480db0104036408b8082210203ed39128bd01ee70a87071d01007e00f808480c3142c2889122808300040204057823a30da02acf272082119c8224053a23a25bc8844051a05e0ac4841402d8b9600b2022d79d0cc203f2020c04110ea011407c80091cc901160208875001221c4022814500a2599c0c781a900c22172028c045008221d4004830100a601540b9949a808b010443a800910e20c04129887d249221ac0c9963d10c10106020887b008a21ac2ef85c30cda323c4224045808221ec022948310cd0116020887b0be221cc9c188588083377c433805110d601040c981d50be61fb4afb927910b221c4029804500ae217426284a5208901062f98ddf00820154145933880a301444388ddf10ce17743578045008201ec424860104d609d4422827704421cf44a1407b80a221c46ef88670ab6015430380570b0e01140ea904c80a3181c6ef886700a2011402b82c510ba465c0c981d529e217fc42a8455083a410a038c5e12f810096038807b2e7204d49f296210cfe17ecb7393e5071e487c102807b2e7204d403685710d2a595421983c922c251c420988ad074a03d40f080250526248203dd3e5071e487c102867f0bf65b9c03e962100da1a6c23a864f0c820f8c232807b08660f2406c94cf01161354077894e80fb11d432085fb00fa10249e385a7011901f67bc864127ca01f49c68623011b4c0491b407dad664f9203dc6410196102a038d3e5071e487c102867f0bf65b9c2598a5f15f101363858d9a808f17841ca841907d900b61cb936e8053141c0e64027824a3e8a009d6f30d49001e27b8321005e00fc0fb804d0efa1da4b7c8421082e01f4ad3868108ca12f2002c0271cae0a0c0138e57005241c40038f8b00e237ac060802d1666004c83980471e52047400280e702b61b7c1d48c2d20da1c54122402980e200b4599801320e6011c79480271cae001c7c5800500523d64661825508ca119c83d957720d900a60138028805b009c72b802d00f61c940099073000e3e2c0238f29023a41e4aaf907101925752016c725000e3e2c0138e571bd60304016826d0c4900b60038f8b008e373c7944013800e3e2c0099071008e3ca408e808d0e4a0324016408da81a2ccc0138e57000e3e2c009907120f605fc7ac849d1d9601c46f58c5511224b8a038c02701f5004e0238f29004e395c00983c9028231a482b4047804e0acc72b4027804e3d6402380071f1653cc7658001017601c4232907b02fa39e47944071808e41e4002856680cf1c543fd4047808e11940138f5920f605f479480071f1641cc0958001017606543918e8d0e2246b43fd8eca808f009c7ac80071f1641e402390712bfe37ac038907302560004551907b20ca00040518013000a0f8c27a8d0f02d24a1c12c81e5203d011e0038f8b20e6000405d800509f20ddc082846500b1009e01381450146001c8c08182804f3b2c0038f8b024605146cf8977000e3e2c76581451b3e02ec5bb80270bde0f8c76580071f1605146cf80471e52039403b80a31a1a1c8c392871b166605440c4806712e641c4ac297f903d6459c6f587b70dbe5eaca0f4067800a122c27a9371250e353cbfc4047800e0514051810d0305009e0038f8b1162009c794811d253e1c8c05d802d80020652013d181000e3e2c458929f0e46051405d8ecb1b3e2dda003c19f1e52419400381d6803700040c94007800e11940cf8f2920f605cc7ac80e702f2395c01d8013008a006c0238023035e04b40da86091faa0d94016906d08ce41cc0138916808f011400989170036091c003819f1e5241ec0b98f5902f2395c01d801306ce011c839846720da0dfc1c1837d20e241f48358e2f005e366c38496072c22415c0fb825b1faa33741384047a0f605e400981731eb2395c1c58387070241c4835906d0642570c116402780ee0e2c1c3907120d64bd419086e28037006c839813f008a) (ReplayFast.packedGroup 6 0xea4303911527be042cb8a973e808f06cc34080470f626122023c1b30016171402384e300b6446c251921313f1011e0d3800b26164e240c985c523d2033450b400b81f200240d9800b141a267429083950bc20494a4c97ab138d002e00581a70752181c0238119037e00a488b4119a2b604940e9863c808f1abc0cd81b32e0e2694508400b834e0ea4303800b0d7e011c075c44d2229011e07c800b03660e542f085c5008e0c0431e90d503b9011e00481b3072a17841758301039d002e0058009036603e417585e114460c044e389091339002e35781a70752181c0ac844d0336359c07c80eb0016444425583010d5e066c0d983950bc2069c2e281c30ec61edc3e2883509fe40b44e589a1099a0864a46814f023244d413d8787008d05660d381590d8200a430383a9222e3864aa4807482b30bac00481b3072a17840d380f90602071c0e781d3131a05644e041dd9342284410c85210dfa29520e9c1a921aa268410e8a10839f271c4ce8a0d043228b4423874f04ee529c9eb41c78752181c22681a72229070e1ca85e10b8a1e0c3c587e50fe20edc890824b00e106fe2268e1901d906ce8f489eb03661a040df8d8323d204944f541bfa3d203e44f541a7a73210640d391571321069e20c89eb034e06ce00489e8834f10644f581a70d961a040928d82834f106407c89ec83371014502418b82ae0ff403f4013802628420adc15b0ba226820adc4a50d6220943328744804b016c01241598ac207140e3402589d606a40128518829b227c058414585ee27e400489f7024a6292076c51300e9004e000814d002603b40ac8017001228943bf84d90b9205120acc6f5029b00040928a250b92004c07681590b6226840a681a718e1056651286ad043e073a0a6c12509b200040928a250b92004c0768adb028b22540f9410380e227b2009c18b02b20514004815b002661dc60b4013829a05140ac80090316004c081415b831605140ad82fb22ae209c39c926d042e006a0adc1590012062c2e6814501da0ea460b8af10bc6056c608966d2d1623e20adc0090a42173460b85e3042e1a245d781c502b61cdc39f87f924da08fc17c89130aa21f740e9942b04b9056e00481b28207272c4d68a1f144a2b6c0ad81e68027040c0e28c7122ae0aa42a8882505761e740094159811e05140ac971118322bbcb1c8a9682b751f41d34159829a00040f54145828a04940a68b43028a14845248009168e2954b8687ca828b05340a28001139505160ad85c902b206fc0a281c30336299a0e1c1450b92071417d9157265a20941cc874d040906fe0ad85c902b2070c35988250e9a06fc0e281dd040b610c4f641dd82b617240e1931e837f17240df81c385d649220cdce75242a20a40cd415b82b22ebc54c81c5144a615c151887f054d05662908159182e2a640ad8c1111f219c4a5c415b953214840e1855127c21f2ca64815b17b1070e54c93e517b219cc20f8a2483671dcc0ee93e12e0a2f620acc0ed02b2071417d9157104a4ed40d9874d03ba610c50c93c913f506ce076815901da180c0619157104e1ce417d81c5048e0ea400091dd016609dc26c823b0e0e38ea0acc1590b7e066c41281dd276a29d40ad8a9083374d7c0f3418b800226820a6c001059a148450f85c1029a28943bf86b3104a200c4d0819b055e05ea0a6c0090ea1049e91f917b147d0406b20928914f903b610285210422049c48188ff14b22c0c2e681c505da086464880ed042649b4c10824303f6070c0c5809702021c0c15388bb0e9e1d2c0a68cd922f61bfc29b948d06621b9415a81b284270bb40e282128387086417681c50b9a1be438181c30486084e39b87350e9a53748bd82a1055e52320e1cc910316025a076c37b06ea03b20c5c2ed00e60e6c0c541278b02084419a85cb072e081444e88a10386262454c86b3188e4dcc09341c38422292416d8009152d049e413882519b21e0c3ce93d307724a8409381c300e60de406292a8842300040928948840b4e044ee810314b231046388b03024a2dfa0f5c2531395049e19a97b3024e117a0c5c21909a20b620afc4ef2cb905661ce853e82871984464412584a619b4464410989ca06c2034d181281a042c084849700d24d02076d6cf08bd02862e291c92496092c408402d82d218cc28f828f051a0362012c1a92842016c03a402189d606c2007c4b1093a00840a1800f004a00b45118a1f144a170c5978a190142073a016c4e3093100960078143096612bcbe380a7004a27b464d8948804b050c00797c7144a12cc25780a7004a110cbea81250bb617c41cc97c71432148c2a896db02b21bcc3ec8bcf1341009600797c7096612bc24e89dd004a049420a802d1421009600797c70f462772007c00f0a1e1424891400f82be003c0c584b3095e029c330849d024a1544343880f101a482c375912d25fe07ac07684e1004907aeb6d922f02b103b68b389cc804b009464d926913a9003e0c584b3095e029c0a1802109623734468899f2862080c10481252e36143c2219619001e0644076418b8286057c330849d031628740f584e1004a285c2ad86870e5e203a0f5c15f0cc2050c24e87bf13d5062e9ca815f828612c49db8a208287050c937802082870084258851103d50086010949d09621bd405081471b0502862708024804312cc25784b1093a)))) (q (q (ReplayFast.packedGroup 6 0x17402f889f01620b9418f834d02de05cc884805318b63d0a02fc64302ba017c8ad408581f2057203fc17721b901ce0218311002a0c4c14d908e8087010c776831305563b5a021c0431d85018e37a80090efd017e07084d90cb603e409286f5060e18f2021c1cb062200541898ed705323ae2018d391046d00ae0ae8006803f2cec5aa4007800e00540608f9a802b001c69d810b1cc602fc05c80bd216e37ec82e90c30a1a42fc0ab86210315001e0159083002a001c85d849f0086430c968801f1cc600c479781051dc6038c189800502e6017c7b290a90e2e01dc12897468057041400380152176127c02190b706ee00c47978ee301c6046c015803b0576032c373871100bd010e20a800721760414771973108ba42fc1e281b8803f430c00a8007003e034c1ff84f7000e041485f9731078a024a00fc17925a10056082801f008611948618063002a00a4194910d0571018e08280850382005200fc043003e001c85d80311e5e041477180e3217e1eac031981880a307ec002401f800e42ec082837706e60dec1b690b7215a4314858801f0356420c0188f2f1a760ac408c902e808742fc02182b70141010e0d3800780623cbc0828ee3023634dc00384f700863e6c064805100e6065c39187110ff6119415e94c921061d2cadb82a103ee4312039c0070086041404280638052430a028c00700863e6c06484f700623cbc0828ee3023600ac01d8063003e42dc02886f90e4e04c2031c00700863e6c06484f700623cbc0828ee3023600ac01d8d2700a203ac85b4051800e010c7cd80c909ee00c479781051dc6046c1b5837906e242c486290ad0646018c0cb87230e221fec232805080c7010c08283b32a8a0212021c07f000f018c85b849d00623cbc0828ee300e601ac1b3838707020e3c85880430ff6119423484bd0112001c0c78d3700b213f440187c2800f018c7cd8001218a42c485690b700623cbc0828ee3023600ac01d8097205e0a047f881f7000e162204bc02b007607c46964043a18a42dc0188f2f020a3b8c08d802b0e2e1c4439180890e8e010c0fd908320ba0c4c7cd800116ed022606280bf1bf61c3c7314073a17e038426c8ded028204a2031c38b00c63e6c09f84c7021e42a2031c063011203047b280311e5e42fcc2d8dfb00e60414771811b024611948bf84bd2376025c1d484df29aa115a087c38b01ba022c018893681133d940828ee301120ca2031c10f0716037409f806d00623cbc082814f00c64b1a087c14908ca00c479781051dc6038c08d810f0e221c8c7cd815930a237ea0acd5ff217d05261c58de7025300c4569410b82f2430a082c1372186041401490be820b042c7b28105281a42ec8618f9b00623cbc85f80a125a2616c6fd812308ca119c85883f706fe59f41ae41239b1a1c4c59986df0752135a085d1ad062d0416a99818c81c32f7c26c405180623cbcadb91a900a1032606480e1216d030606081491bf503ae28790be81c3030405d80e11bf6398c217940281c334ec06380c1017641746fd8e63280655541de83cf043500c601890c28113616c6ec407f8a2242fa018c1771f36038403f808901d642ec968831702fa3d9485481810256398c03b827b20ba083406f803101d2091c12c9613205d03ae0c0817d1eca3e6c0708e6300ee0414858810b1dc6048c07590a904f6417401c90b707ca25da075c105216205f47b28e63026a038407590a8820b04d404484f700fe0e0425f408980fe3e6c0cd80e1011242c40be8f65020a0604731812902460562094c1970e464a7ca0e83e3174902260449083020a05f47b2810b1dc63e6c091802b026a00fc0cd80e1032e4b1c3918727253e093cac290c5216e0e3c105836b25ea01b46da8e6301a24172044c10502fa3d940858ee31f36048c015813500fe066c07081970e461ca494f95852b6e42dc86292f50f2e02240fd8e6303d240bc82e8aa504ca584a085c07f29fd03ae03b8f9b210604a44bb80e904f60f9412c905d216e03ac817410581c2069a065d08303ea032c7f8407f80fe4604771802b1f36066c089817080ff042c23d90bb091642c41b68f9b025611940cd80e11a7605f40c084ef09ca3d948548e63020a42fc03b92d1079a01fc13d823320b9042e8c0847b2176122c858836d1f3604ac232819b01c205f40c084e51eca42a47318c2f020a09ec968905d02165cc20d3d0bf00ea02820cdc0bb0302398a0b8d08308f642ec24590b106da00fc7cd812b08ca038427281051b6a4b4482e80f524be07f486240e1a30205f40704159a9fe3b8a0a4c0c9017642fc85b95611cc5032e84181ef039640ba031c203205e01ac065800500c6022c00090a9049a064c135817102f21c3c924930b10a605220a7c20903fe014208cc32307f25184ab5854503760fcc0ec410b841a0e1406f803081d708040b140a180b2066c4ca9157104a61249da89ff014217e450340a1833626548ab8825080a4ed44ff881f247e286c0508a010cda5cec8b381911a7a2782050c0a104d2281c02c866d09de27842f591c700b20284277933b13c10286202819b1436206cb3085b2804b50840124047808e02840058a250366171490940a18366069c8b387b7072a17843c583ed0fca114c31b80a0819b06a40d8404780160ea426e81a70752181c0758047001647a451081a704e6) (q (ReplayFast.packedGroup 6 0x3ed413d800518b2449402480e9048e09644a99049070a50dc2938041817603a492f824704b207dc02040499f6a000413d80e9000a091c12c828d18b2047c31390492fbe0792015c00100910026004802a81ef0024c18403f801200fa079c0090f4d03be004816a8103002404040ed80122b72075c0091441038e004899e81c300244fc40db80122722066c009142d032e00489ea819300244ed40c580122872060c009144902fe0048bb8817b002454c40b980123022052c009141d025600484da80f3002403c409380121372043c0931c89021628c81630a35011e4e6804713cd01be103937480d719942919355284901766858088809f170c35888290dde209c3f2841d00e21e04c0484ff03f60dec25397a8804306a4010404d89ee012e26c80098012050c0254009809a002412980010de9013600080f8809700040258009024a03e44e3804d144619b49e2975724a6064cbc982e88097012c00481250002271a025c04b00ba01ac00480850f324fbc0278a5680d700244ce405d8096002410c805d01f228345118521193d017610c8009192204045b7404b8012012c50682f30359012e1768009133a295c0259640809b00244f480f9028e288a01bc3ad0141004601b80590002021c0088037000e002c002942100fe06840d280b900d6246c118805d02e60254ad9806f03963ff47908e411ea209f412880bd009a1c7204ac1cb25b501760028235017238246cc92db1c0609440da819300ba5402043c011006e50840d080a502f2069400081a100da082403f800b1c12214c035c9a1017e2672008c03700fe0694035817900b20044045406b806e001c0d4800b000202e40e58d95201e04dc5ff403780fe06a41878037001200cc352818509b205944378e96806f06a4187807f006e39b2022d0db04a23a0201bc045033e02540bc84ef035200040509421061e002c0d081a5031e0c0400280b900d600dc0c981e52cee04dc06080c504f20c244c640378142001405c806b010e236c05080c9006e27a2064c0a10cc25e7441987cf0192606428040c98c1e499a035ca2313da268403580870f62287a035c19304f2287cb3b81e4808b02540bc8001008a06940d0800b010e064c187807f000a04dc06282510aa50116005800103525084002809509de01ac75480a1061e01fc0c780c11bba107430789e9008a27b2060c2e913ce522c50f4095861e01fc733408784d60254591407f82ea002c043826b00fe05dc060801a810f05dc065830f2302021c8cd8d06810f002c0ba817702de01fc065830f034203248c080cd000a00040d281db01fe11bc1a49391080e021a066c001286e03340c940c9a6164e24a6380c8819b03341288356819b396470f829d1c79025604a8402819705dc06580cd019601fc0b781770016069406d81df0406016206dd4371c86089456c40cda7124e8402c405d81fe16e402e408795be268202ec92d0bfa04b433f8353010e01740778490819701640ba816f00160684924826b040600ac00482ca818b423c776829d1ffa072c13580c4819334fc08b40c5847a064a060cb271c92093472940bf83520aec47680a0817309ac113819281630004050409783f607b482640878446021c114827081273fac7ee829f210102462eb83da806b00c418d402d82d200d416482c7005a03f4adb8088805b0b2407e802c802f002400b84dc811301d428f40698962033201fc9db008e2872015c303005500c63f68030807b00fc01e904080a7190c436403180160a3c146805300d2365401840858296049a040c2a315b501e601484d880cb13ac134405d80ca0172039c50f01d9016618a800b062d010e3338c76806300c40058053062d00c602c8031051a002402181d71a4604d40f0811702ce03cc6d3404380a63a5c021807300a60a2c00494370002064c4a4830b0ebd010e03c828f051a0164005805300d200c4145969d008604d427a97e480f3016400580531bca5a143878043026a060a021c5d7051a029c02183872d065412039c059051e0a340298031051653fc09d86d311120f5202cc00b00a61a943149845051e0a34034803100b101a606c807501221a92029c28f011615ec03481670b5e0b24186805305c20b94321864b0cae03dc0ca90210161014e186805280d30b241868031051a002400580fd02c6062426f80a880630a3414780090cf2068c018830d01160b242bd81952bba190c034837f000e057453682e280d319e4147828d034600c416481950c86022c2bd830d006a0024005816705c200040ae92d1014100c6146828f03461a940a880312a661f8a018c00b051a0a3c0d186a50c52054430f95e52bda19e401a81c9001200c403984ef00d21f8a039c887022213643e980a080a70024015400b826e002a021c0f502c61a9200ac0810819002e0218311062600540398053010205bc00581611eaa0aac7ae400b862601cc029808102de0c4400a800b00be49240c8812515b5017e9cd817327e5002e188807300a60054042831103f20a2c00f815d00be453497b85a9184258b4005405380e60c4400a82610002014c170808503f20c4400a800104c2014c170808500e606a4050818f0516007c0ae805f25ee01e4610405f8c7a0c1c0314053862201cc021800101b60684671836704c2080400a81a90c9606f461f8a530a72) (ReplayFast.packedGroup 6 0x4b8402c820d004e008c005961709d200a4b198247249205fc16588d101124f7c1d4807a8053002c06f805c804f002c0258075028201cc0e08093041a16ec06881cd11a1008e0138029012a448c0118001009200c40058027005e00a404a81532d0a61242329845222a3ed423d8cd71e82503408e80671e19008e02480310016009c0178029012a054c31486270c42008c18b912309de011460d402980020124013802f0516002c0148317023e001c09c8081001253dc6b580398322518a014c00100620124013802f0516064c0148039007a044c05388a5029a009402986f4807b00e42eb8027005e01341ee945f001202bc1704039804e012a014c027005e0124018800b0096054a013c00b00121ab4020802700521ba402184e90126061c16f821e804f010401e8001001600ec004828d026a2efc05392e1070e0e3c0b385af0122024c0139231052a045a014c0010092002c01e940d051600c4146828f2e6a00a4468804d113200e43af81cb1d2d01360058dd2808300f4145828d001610e428481d72fc900f6000800b00920a2c04480750266110c86d80398322030404081b727760352013c13502fa0212011c00b00720c5a010c7ed0f720084011805b0081008e3f687b90042010433a80210f7246340118005000258340c940238cea00843dc918d0fda0054017800b000e0164163829101be005401180bf05f629a2011c04b30890086010802300fe01dc33a918d250e23dc24f8154804300543dc8021004e19d4943918d058e079434d86db0bfe353c0388022804f0164017831a80471ee401186750db617fc94387ed00b62e7c05c88791519008e01180770f7219d48c693c3250e1aac013803d000a23dc113817906361a5c0268239049a0182026c697047223dc02a403d8cea01fc36d85ff002a3164005804c804f1a9433a869d00464a1c0b6807f00ee1b6c8c693c30fda0b2416388f7007a01e40028227012e014403680cf01a6009c1269045208613e47c240519a421a941b3800100a206049a9885100ae5efa03cc6430bfe16c4943801501320a1c5a6800b12a60c14013402380fe01dc3dc86750db617fc8c693c3250e5854abf836528a2008c3529673044e002c03c984480ff005413340778cea463400d4061a642433202fc32d12a5014e184842302f603ca017c061001a0a2c018800101ee0bacc2481930bda19b4367883310621f3c90586eb0d6a03ac017824101c100be277916701950036006800100ee030403b807f000200bc05882eb2912209c3f2800d00be09dc081402f81ee13bc02980770002003401789fa81070b34004407f8002003450f407780a6000403b80c501ee0ba403f84ef0cc20004175899b027a130203fc00101dd01de07b80530002003417585df014201dc05586cf106a20c466c86eb291203ac0718a55014901de2ef84ef00ee170cb0e921313d101de07587b10195014e03080770bbe0bac02985c323e901c6025847e80a703dc1868277000202848f9866d106a20cc3f287a501da01c465e80cb0aa213bc352814500961274029407780c209dc175806b0002266c35a85d10cda209c8f187390b2e49b4505406b80020312030c001001a004a02fc5c30b8e02f2029ce6908d90036006804980320022022c62b070a60ba006d421061a01248cb8b4d001a011410792870b050126a10979f0016002400180b1231a012c0244045897e1a92010c0011c4e018402f806b00a6012cc23800900160084b2f817903260114002406b80c2238202fc1a9027e017c06e838b00da0b1c02f838b2b8d017e00884bd00a2002c0d2808b00020c3c2a48009070e053400e806b012a02744c5805e80d7007402595de80bf275c12f80c910be2772028c30f00be0022026c04d3089010e14785f5001613a40d781d101f60162017c02f014100ee0078108804b00ec012979f139500ee01d80db0b92270201dc9bb2426036a012d3b701b500860d480f68033000c3ed4015a29e13dc45784eb0dba000c078923d250e270c01281a9036200542878d4f0326284c0ea89e7277a109482540158362146c00a8dc50b75005604195fd030e0064acc4003807600548a78015138619ec33a867d09d600840d48d232e6a5bf4001403b97d6005633a80153091000e001831a802b03dc0218015007501265a6800d098a254cc22401585d6197cbec40038006005201dc64b007619ec33a867d05c605f402c805f1846012cc2296151725010e33a867b00765e7c00080eb019a01ac0654041800227d201dc0010cfa264c33a8001007619ec33e89f713e6148c021403b8cfa00040704033806202cc4c38571164500ae019802b223500be060815b144500ae01584f700220004c22912309de048401d810d08ca3ed40178c59000a031c5b580670e463c3438898692a663dca017c6790d4a1a748928869225e0dec1bf90f7011600bc05b80df00a2497a015cf41022a044c0248a2f0022000488d8fb5025600acc22912302fa13bc0c0848b1ee6436c0978e81220e01dc1b6827b01d20014123825901ea00c48249125089a50dc08388eb008100ae0088fb5223604ac024868108ca00ac39392af095a0db41b99107225e43da024cf41009200444cb9848809301fc88d84f7022661148918fb502fa13bc0c0848b02563dcc86d812f1d02441c03b836d0002))) (q (ReplayFast.packedGroup 4 0x7a00cca61003d0056bf4801e801b00a400f40078bee007a002c0190007000c8c6801b000652dc00a80030dba000400f942100ca00c4002800d000d00c613c88431326038c41f804f132100be011819c8053008c6e6402789ca01a2010c0232d55007e00f802700420ba435d806a804f023c9db806a803f02c400081a9002a01ac50f866d2fb20bac00ec0070631002e0d48108800f001c00a804b0012227c0a694f70046001cbcf8015003e023400580df288e017c32b83a08017002400f814d003a001c00a82670016009c19c97af005201f4170806f010e03ecc22402981ae1adca278806804f5fbcaef401f8012001c00a80232f3e00fc22680372166444c00f82472492027c0bf82fb1851007e0118047002a113401b8d5f219e00fc0cc81930bde1a2412b92ec800f008c0058059041a009c01d80070052012c86d801f2f5e4cbc7869375053e403a00fc007004a007c03182d1059e2012014c00b004e00ec0258193004e436c0fc90db001653dc0a68ae7003a412412c8e8101a23a7c05a402780b20024013889f29ee0834011800b0052054c05491230592379c8bf81630da613d45a6809b0c7100a60048059004e5ebca7b80292a0600bc01c8012805f0b24106800b05124cbc07380e501b2190c325838d0d3900a6004814d003a) (q (ReplayFast.packedGroup 3 0x12c0648dd70fd208ac7e74017801e0014060866d2789004e0078005018219b400984530195004e00780050182004c070804b0006008c00f91dd0192064410a4013814212940f180030046003c00280c1205a47e406585ed23ba064a002c083000a0092008c1a90052005c016400fa76e00240028012800711440078009000603044fd8a4f28f1003e0078011004e0284025802b0039003e00480030066288c333800f01025f62019c66d2412003ea1084510181002e007800a8063008cb1a40038c0e000a00fc15f003d00be019801e805b00b400f4029806a007a00bc017003d0086010801e8047008c00f401b805e) (ReplayFast.packedGroup 2 0x8009001e000c002800b002203840758007004203249b680a4800f154400780050006003415d803105d6038c7e080a4800b003c00280c10006004c0758007005e24740c940078006003c00980eb000a030433680a10046038c06585eb002e1b440c880070032028c056870f014a030c00d81c5002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35231 : (runProg 6 (evenMask 217) (s35231,get4 s35231 0) p35231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h26 h27 h42 h45 h46 h47 h64 h78 h79 h86 h90 h91 h95 h96 h106 h109 h114 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u42 (R u26 Z2956 26) 42) 57)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u41 := (R u57 (R u45 (R u42 Z2089 42) 45) 57)
  have good : Claims4 f s35231 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R (R Z7545 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u68 Z1002 68),(R Z4885 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2016,(R Z5860 u114 114),Z2016,Z2016⟩,⟨(R u117 Z2847 117),(R Z6854 u95 95),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4134 u86 86),(R Z7693 u46 46),(R u65 Z208 65)⟩,⟨(R Z1207 u32 32),(R Z5177 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2225,Z6170,Z2225,Z2225⟩,⟨Z3052,(R (R (R Z7033 u46 46) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z4510,(R Z7823 u46 46),(R u42 (R u26 Z456 26) 42)⟩,⟨(R u96 Z1530 96),Z5530,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6456,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3373,(R Z7160 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z749 79),Z4726,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u68 Z1853 68),Z5718,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2714 u114 114),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3674,(R Z7414 u95 95),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R Z7579 u95 95),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R Z4901 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2044,Z5962,Z2044,Z2044⟩,⟨Z2895,Z6899,Z2895,Z2895⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4187 u86 86),(R Z7733 u95 95),(R (R Z280 u78 78) u86 86)⟩,⟨(R (R u26 (R Z1310 u25 25) 26) u58 58),Z5228,(R (R u26 (R Z1310 u25 25) 26) u58 58),(R (R u26 (R Z1310 u25 25) 26) u58 58)⟩,⟨(R u42 Z2244 42),Z6254,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R Z3101 u128 128),Z7074,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4599 u114 114),(R (R Z7849 u46 46) u47 47),(R u4 Z555 4)⟩,⟨(R u1 Z1663 1),Z5558,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6514,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3454,(R (R Z7214 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R Z4767 u78 78) u86 86),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u117 Z1907 117),Z5744,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2737 117),Z6736,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3713,(R Z7459 u95 95),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z3978 u78 78) u86 86),(R (R Z7617 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1100,(R Z5110 u86 86),Z1100,Z1100⟩,⟨Z2068,Z6034,Z2068,Z2068⟩,⟨(R u121 Z2933 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4374,(R Z7766 u47 47),(R u4 Z345 4)⟩,⟨(R u27 (R u26 Z1398 26) 27),Z5267,(R u27 (R u26 Z1398 26) 27),(R u27 (R u26 Z1398 26) 27)⟩,⟨(R Z2291 u106 106),Z6330,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3204,(R Z7103 u46 46),Z3204,Z3204⟩⟩,⟨⟨(R u68 Z592 68),Z4668,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5582,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2639,(R Z6581 u95 95),Z2639,Z2639⟩,⟨Z3540,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z864,(R (R Z4820 u78 78) u114 114),Z864,Z864⟩,⟨Z1957,(R Z5804 u114 114),Z1957,Z1957⟩,⟨(R u53 Z2754 53),Z6781,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3759,Z7494,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4028 u78 78) u114 114),(R (R Z7656 u46 46) u95 95),(R u68 Z168 68)⟩,⟨Z1156,(R Z5144 u86 86),Z1156,Z1156⟩,⟨(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58),Z6118,(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58)⟩,⟨(R u57 Z3000 57),Z6999,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z387,Z4418,Z7797,Z387⟩,⟨(R Z1495 u95 95),Z5303,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2432,(R Z6386 u46 46),Z2432,Z2432⟩,⟨(R Z3263 u95 95),(R Z7134 u47 47),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z658,Z4696,Z658,Z658⟩,⟨Z1815,Z5677,Z1815,Z1815⟩,⟨Z2677,(R Z6658 u46 46),Z2677,Z2677⟩,⟨Z3593,(R Z7358 u46 46),Z3593,Z3593⟩⟩,⟨⟨Z966,(R Z4852 u78 78),Z966,Z966⟩,⟨Z1976,(R Z5842 u114 114),Z1976,Z1976⟩,⟨(R u53 Z2809 53),(R Z6814 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3792,Z7520,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,(R (R Z7560 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R (R Z4889 u78 78) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2024,Z5864,Z2024,Z2024⟩,⟨Z2866,(R (R Z6868 u64 64) u128 128),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z218 65),(R Z4162 u86 86),(R (R Z7701 u46 46) u95 95),(R u65 Z218 65)⟩,⟨(R u96 Z1216 96),(R (R Z5181 u86 86) u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2232,Z6190,Z2232,Z2232⟩,⟨(R (R Z3074 u58 58) u64 64),Z7042,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z4525,(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1568,(R Z5536 u114 114),Z1568,Z1568⟩,⟨Z2485,(R Z6478 u46 46),Z2485,Z2485⟩,⟨Z3385,(R (R Z7167 u46 46) u47 47),Z3385,Z3385⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4732,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u68 Z1860 68),Z5722,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2718 u114 114),(R (R (R Z6708 u47 47) u64 64) u128 128),(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3683,(R Z7430 u46 46),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3878,(R Z7588 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1070 u86 86),(R Z5061 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2055,Z5978,Z2055,Z2055⟩,⟨Z2904,(R (R Z6916 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R Z306 u15 15),Z4220,(R (R (R Z7740 u64 64) u95 95) u128 128),(R Z306 u15 15)⟩,⟨(R (R u26 Z1314 26) u58 58),Z5232,(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨(R u42 Z2254 42),(R Z6282 u47 47),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7079 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4609,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1698 65),Z5569,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6526,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3472,(R (R Z7237 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4775 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1924,Z5749,Z1924,Z1924⟩,⟨(R u117 Z2741 117),Z6740,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3722,(R (R Z7473 u64 64) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3984 u78 78),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1130,(R Z5114 u86 86),Z1130,Z1130⟩,⟨Z2073,Z6058,Z2073,Z2073⟩,⟨(R u121 Z2937 121),(R Z6968 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4394,(R Z7777 u95 95),(R u4 Z352 4)⟩,⟨(R u96 Z1439 96),Z5282,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61),(R (R Z6346 u64 64) u128 128),(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61)⟩,⟨(R Z3208 u128 128),(R Z7115 u47 47),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u45 Z608 45),(R Z4676 u114 114),(R u45 Z608 45),(R u45 Z608 45)⟩,⟨Z1788,Z5586,Z1788,Z1788⟩,⟨Z2660,(R Z6614 u46 46),Z2660,Z2660⟩,⟨Z3550,(R Z7303 u46 46),Z3550,Z3550⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z4824 u78 78),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1963,Z5808,Z1963,Z1963⟩,⟨(R u53 Z2758 53),(R Z6789 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3763,(R Z7503 u95 95),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4034 u78 78),(R Z7663 u46 46),(R u68 Z172 68)⟩,⟨Z1174,(R Z5158 u86 86),Z1174,Z1174⟩,⟨Z2209,(R Z6133 u95 95),Z2209,Z2209⟩,⟨(R u57 Z3010 57),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4478,Z7803,(R u65 Z415 65)⟩,⟨(R Z1499 u95 95),Z5308,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u79 Z2436 79),(R (R Z6400 u64 64) u128 128),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3325,(R (R Z7142 u47 47) u95 95),Z3325,Z3325⟩⟩,⟨⟨Z666,Z4704,Z666,Z666⟩,⟨(R u4 Z1822 4),Z5691,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2681,(R (R Z6670 u64 64) u128 128),Z2681,Z2681⟩,⟨Z3613,(R (R (R Z7369 u64 64) u95 95) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z970,(R Z4856 u78 78),Z970,Z970⟩,⟨(R Z1998 u47 47),Z5846,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2819 53),(R Z6825 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3803,Z7526,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R (R Z4893 u78 78) u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2028,Z5868,Z2028,Z2028⟩,⟨(R Z2880 u64 64),(R (R Z6877 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z242,(R Z4170 u86 86),(R Z7709 u47 47),Z242⟩,⟨(R Z1231 u86 86),(R Z5186 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2236,(R Z6218 u46 46),Z2236,Z2236⟩,⟨Z3087,Z7053,Z3087,Z3087⟩⟩,⟨⟨Z523,Z4534,(R (R Z7836 u64 64) u128 128),Z523⟩,⟨(R u96 Z1646 96),Z5540,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2493,(R (R Z6492 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3422,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨Z771,(R (R Z4757 u78 78) u86 86),Z771,Z771⟩,⟨Z1865,Z5734,Z1865,Z1865⟩,⟨(R u53 Z2725 53),Z6716,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3691,(R Z7441 u47 47),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3882,(R Z7597 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1087,(R Z5068 u86 86),Z1087,Z1087⟩,⟨Z2059,Z6010,Z2059,Z2059⟩,⟨(R Z2909 u128 128),(R Z6942 u46 46),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u79 Z322 79),Z4238,(R (R Z7753 u64 64) u128 128),(R u79 Z322 79)⟩,⟨(R u27 Z1349 27),Z5249,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2274,Z6298,Z2274,Z2274⟩,⟨(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R Z7086 u95 95),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4618,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u42 Z1720 42),(R Z5573 u114 114),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R Z2581 u58 58),Z6550,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3501,(R (R Z7261 u46 46) u95 95),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z814 1),(R Z4780 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1940,(R Z5796 u114 114),Z1940,Z1940⟩,⟨(R u117 Z2745 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3733,(R (R Z7482 u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4001 u78 78),Z7635,(R u68 Z160 68)⟩,⟨Z1137,(R (R Z5132 u86 86) u114 114),Z1137,Z1137⟩,⟨Z2079,Z6082,Z2079,Z2079⟩,⟨(R u121 Z2941 121),(R Z6978 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4402,(R (R (R Z7786 u64 64) u95 95) u128 128),(R u68 Z366 68)⟩,⟨Z1450,Z5293,Z1450,Z1450⟩,⟨(R (R (R u45 (R Z2321 u41 41) 45) u47 47) u61 61),Z6358,(R (R (R u45 (R Z2321 u41 41) 45) u47 47) u61 61),(R (R (R u45 (R Z2321 u41 41) 45) u47 47) u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7123,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4682 u114 114),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1797,Z5658,Z1797,Z1797⟩,⟨Z2666,Z6630,Z2666,Z2666⟩,⟨Z3569,(R (R Z7319 u64 64) u128 128),Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),(R Z4842 u78 78),(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨Z1968,Z5812,Z1968,Z1968⟩,⟨(R u53 Z2762 53),Z6796,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3780,(R Z7509 u47 47),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4040 u78 78),(R (R Z7677 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R Z1179 u95 95),(R Z5162 u86 86),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2216,Z6146,Z2216,Z2216⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7015 u64 64) u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4497,Z7810,(R u65 Z424 65)⟩,⟨(R u26 Z1507 26),Z5312,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u79 Z2446 79),Z6425,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3339,Z7147,Z3339,Z3339⟩⟩,⟨⟨(R u79 Z733 79),Z4712,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u4 Z1831 4),(R Z5696 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2697,(R Z6678 u47 47),Z2697,Z2697⟩,⟨Z3639,(R (R Z7392 u46 46) u47 47),Z3639,Z3639⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4870 u78 78) u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2003 u47 47),Z5850,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2833 117),(R Z6835 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3809,(R (R Z7530 u64 64) u128 128),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R Z7574 u46 46),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),(R Z4897 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2033,Z5872,Z2033,Z2033⟩,⟨(R Z2884 u64 64),(R (R Z6883 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z254,(R Z4178 u86 86),(R Z7728 u46 46),Z254⟩,⟨(R u26 Z1299 26),(R Z5192 u86 86),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2240,(R (R Z6230 u64 64) u128 128),Z2240,Z2240⟩,⟨Z3094,(R (R Z7067 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z546,Z4546,(R (R Z7842 u64 64) u128 128),Z546⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5554,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R Z2503 u128 128),(R Z6498 u95 95),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3430,(R Z7198 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4763 u78 78) u86 86),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R Z5740 u114 114),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u53 Z2731 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3707,(R Z7450 u47 47),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3886,(R Z7603 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,(R Z5104 u86 86),Z1093,Z1093⟩,⟨Z2064,(R (R Z6025 u64 64) u128 128),Z2064,Z2064⟩,⟨(R (R (R u57 (R (R Z2929 u25 25) u41 41) 57) u58 58) u61 61),Z6953,(R (R (R u57 (R (R Z2929 u25 25) u41 41) 57) u58 58) u61 61),(R (R (R u57 (R (R Z2929 u25 25) u41 41) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u4 Z335 4),Z4248,(R Z7759 u46 46),(R u4 Z335 4)⟩,⟨(R u27 (R Z1367 u25 25) 27),Z5263,(R u27 (R Z1367 u25 25) 27),(R u27 (R Z1367 u25 25) 27)⟩,⟨Z2285,(R Z6314 u95 95),Z2285,Z2285⟩,⟨(R (R (R Z3183 u46 46) u58 58) u61 61),(R (R Z7094 u64 64) u128 128),(R (R (R Z3183 u46 46) u58 58) u61 61),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨(R u68 Z586 68),Z4658,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1739,Z5578,Z1739,Z1739⟩,⟨Z2613,(R (R Z6566 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3531,(R (R Z7282 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z845 65),(R Z4814 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1949 u46 46),Z5800,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2750 117),Z6764,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3739,(R (R Z7488 u64 64) u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4016 u78 78),(R Z7643 u95 95),(R u68 Z164 68)⟩,⟨Z1146,(R Z5137 u86 86),Z1146,Z1146⟩,⟨(R u121 Z2123 121),(R (R Z6100 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2945 121),(R Z6989 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4410,(R (R (R Z7790 u64 64) u95 95) u128 128),(R u68 Z373 68)⟩,⟨(R (R Z1472 u25 25) u61 61),Z5297,(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6372,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R Z3258 u128 128),(R Z7128 u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z653,(R Z4689 u114 114),Z653,Z653⟩,⟨Z1805,Z5662,Z1805,Z1805⟩,⟨Z2670,(R (R Z6650 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3577,(R (R Z7342 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨Z947,(R Z4846 u78 78),Z947,Z947⟩,⟨Z1972,Z5816,Z1972,Z1972⟩,⟨(R u117 Z2787 117),(R Z6803 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3786,Z7514,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),(R Z4046 u78 78),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u1 Z187 1)⟩,⟨Z1186,(R Z5173 u86 86),Z1186,Z1186⟩,⟨Z2221,Z6162,Z2221,Z2221⟩,⟨(R u121 Z3028 121),(R (R Z7026 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4505,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u26 Z1517 26),(R Z5526 u114 114),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2472,Z6442,Z2472,Z2472⟩,⟨Z3353,(R (R Z7151 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z740 79),Z4718,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u4 Z1837 4),Z5703,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2701,(R (R Z6688 u64 64) u128 128),Z2701,Z2701⟩,⟨Z3645,Z7398,Z3645,Z3645⟩⟩,⟨⟨(R u4 Z987 4),(R Z4874 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2009,(R Z5855 u114 114),Z2009,Z2009⟩,⟨(R u117 Z2843 117),(R Z6845 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3828,(R (R Z7536 u47 47) u95 95),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3837,(R (R Z7551 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),(R Z4886 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2020,(R Z5861 u114 114),Z2020,Z2020⟩,⟨(R u117 Z2848 117),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4141 u86 86),(R (R Z7696 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R Z1208 u32 32),(R (R Z5178 u86 86) u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2226,Z6174,Z2226,Z2226⟩,⟨Z3062,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z4511,(R Z7824 u47 47),(R u42 (R u26 Z459 26) 42)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z5531,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2481,(R Z6457 u95 95),Z2481,Z2481⟩,⟨Z3375,(R (R Z7162 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4727,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u68 Z1854 68),(R Z5719 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2715 u114 114),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3675,(R Z7419 u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,Z7583,(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R Z4902 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2047,Z5966,Z2047,Z2047⟩,⟨Z2897,(R (R Z6900 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z281,(R Z4188 u86 86),(R (R Z7737 u46 46) u95 95),Z281⟩,⟨(R (R u26 (R Z1311 u25 25) 26) u58 58),(R Z5229 u114 114),(R (R u26 (R Z1311 u25 25) 26) u58 58),(R (R u26 (R Z1311 u25 25) 26) u58 58)⟩,⟨(R u42 Z2245 42),Z6266,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3102,Z7076,Z3102,Z3102⟩⟩,⟨⟨(R u4 Z557 4),Z4604,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R u65 Z1689 65),(R Z5566 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6517 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3469,Z7220,Z3469,Z3469⟩⟩,⟨⟨(R u79 Z791 79),(R Z4770 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u117 Z1909 117),Z5745,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2738 117),Z6737,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3718,(R (R (R Z7460 u64 64) u95 95) u128 128),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z3979 u78 78) u86 86),(R (R Z7622 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,(R Z5111 u86 86),Z1101,Z1101⟩,⟨Z2070,Z6042,Z2070,Z2070⟩,⟨(R u121 Z2934 121),(R Z6962 u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z346 4),Z4375,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u26 Z1409 26),Z5278,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2292 u106 106),(R Z6334 u46 46),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3205 u128 128),(R (R Z7106 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z595,Z4672,Z595,Z595⟩,⟨Z1765,Z5583,Z1765,Z1765⟩,⟨Z2645,(R (R Z6589 u47 47) u95 95),Z2645,Z2645⟩,⟨Z3543,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R u26 Z879 26),(R Z4821 u78 78),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1959,(R Z5805 u114 114),Z1959,Z1959⟩,⟨(R u53 Z2755 53),Z6783,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3760,(R Z7498 u47 47),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4029 u78 78),(R Z7658 u95 95),(R u68 Z169 68)⟩,⟨Z1158,(R Z5145 u86 86),Z1158,Z1158⟩,⟨(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),Z6126,(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58)⟩,⟨(R u57 Z3001 57),(R (R Z7000 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4419,(R Z7799 u46 46),(R u1 Z389 1)⟩,⟨(R Z1496 u95 95),Z5305,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2433,Z6394,Z2433,Z2433⟩,⟨Z3319,(R (R Z7136 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z660,Z4698,Z660,Z660⟩,⟨Z1816,Z5678,Z1816,Z1816⟩,⟨Z2678,(R Z6662 u47 47),Z2678,Z2678⟩,⟨Z3594,(R Z7359 u47 47),Z3594,Z3594⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4853 u78 78) u114 114),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1977,Z5843,Z1977,Z1977⟩,⟨(R u53 Z2810 53),Z6818,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3795,(R (R Z7521 u64 64) u128 128),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R (R Z7561 u46 46) u47 47),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R (R Z4890 u78 78) u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2025,Z5865,Z2025,Z2025⟩,⟨Z2871,(R Z6870 u46 46),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z219 65),(R Z4164 u86 86),(R (R Z7702 u47 47) u95 95),(R u65 Z219 65)⟩,⟨(R u96 Z1217 96),(R (R Z5182 u86 86) u114 114),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2233,Z6206,Z2233,Z2233⟩,⟨(R (R Z3075 u58 58) u64 64),Z7048,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4526,(R (R Z7832 u64 64) u128 128),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u27 Z1571 27),Z5537,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2487,(R Z6482 u47 47),Z2487,Z2487⟩,⟨Z3386,(R Z7168 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R (R Z4751 u78 78) u86 86),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u68 Z1862 68),Z5723,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3684,(R (R Z7433 u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3879,(R Z7593 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1079,(R Z5064 u86 86),Z1079,Z1079⟩,⟨Z2056,Z5986,Z2056,Z2056⟩,⟨(R Z2906 u128 128),(R Z6928 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z310,Z4228,Z7746,Z310⟩,⟨(R u27 Z1346 27),Z5233,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2261,Z6286,Z2261,Z2261⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7081 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4610,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1700 65),Z5570,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6530 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3475,(R (R Z7247 u64 64) u128 128),Z3475,Z3475⟩⟩,⟨⟨(R u96 Z803 96),(R Z4777 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1928,Z5750,Z1928,Z1928⟩,⟨(R u117 Z2742 117),Z6742,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3725,(R Z7475 u46 46),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3993 u78 78),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1132,(R Z5127 u86 86),Z1132,Z1132⟩,⟨Z2076,Z6074,Z2076,Z2076⟩,⟨(R u121 Z2938 121),Z6969,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4398 u114 114),(R (R Z7778 u46 46) u95 95),(R u4 Z353 4)⟩,⟨(R (R Z1444 u90 90) u91 91),Z5283,(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61),(R (R Z6348 u64 64) u128 128),(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61),(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61)⟩,⟨Z3211,(R (R Z7117 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u45 Z609 45),(R Z4678 u114 114),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1789,Z5654,Z1789,Z1789⟩,⟨Z2661,Z6622,Z2661,Z2661⟩,⟨Z3563,(R Z7304 u47 47),Z3563,Z3563⟩⟩,⟨⟨(R (R Z913 u86 86) u114 114),(R Z4825 u78 78),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨Z1964,Z5809,Z1964,Z1964⟩,⟨(R u53 Z2759 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3775,Z7504,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4036 u78 78),(R (R Z7666 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R Z1176 u95 95),(R (R Z5159 u86 86) u114 114),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R Z2210 u41 41) u47 47),(R Z6134 u95 95),(R (R Z2210 u41 41) u47 47),(R (R Z2210 u41 41) u47 47)⟩,⟨(R u57 Z3011 57),Z7010,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4489 u114 114),(R Z7805 u47 47),(R u65 Z418 65)⟩,⟨Z1500,Z5309,Z1500,Z1500⟩,⟨(R u79 Z2437 79),Z6406,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3331,(R Z7143 u95 95),Z3331,Z3331⟩⟩,⟨⟨Z669,Z4706,Z669,Z669⟩,⟨(R u4 Z1825 4),Z5692,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2683,(R (R Z6672 u64 64) u128 128),Z2683,Z2683⟩,⟨Z3620,(R Z7384 u46 46),Z3620,Z3620⟩⟩,⟨⟨(R u4 Z973 4),(R Z4857 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2000,Z5847,Z2000,Z2000⟩,⟨(R u53 Z2820 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3805,(R Z7527 u46 46),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R (R Z7566 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1018,(R Z4894 u78 78),Z1018,Z1018⟩,⟨Z2029,Z5869,Z2029,Z2029⟩,⟨(R Z2881 u64 64),(R (R Z6878 u46 46) u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z248,(R Z4172 u86 86),(R (R Z7722 u64 64) u128 128),Z248⟩,⟨(R u121 Z1279 121),(R Z5187 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,(R Z6222 u47 47),Z2237,Z2237⟩,⟨Z3088,Z7058,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z526 79),Z4538,(R (R Z7837 u46 46) u47 47),(R u79 Z526 79)⟩,⟨(R u96 Z1649 96),Z5541,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2495,Z6493,Z2495,Z2495⟩,⟨Z3424,(R (R Z7172 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨Z773,(R (R Z4759 u78 78) u86 86),Z773,Z773⟩,⟨Z1871,Z5735,Z1871,Z1871⟩,⟨(R u53 Z2726 53),Z6719,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3692,(R (R Z7443 u64 64) u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3883,(R Z7598 u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,(R Z5071 u86 86),Z1088,Z1088⟩,⟨Z2060,(R Z6017 u47 47),Z2060,Z2060⟩,⟨(R Z2910 u128 128),(R (R Z6945 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u79 Z327 79),Z4242,(R Z7755 u46 46),(R u79 Z327 79)⟩,⟨(R u27 Z1358 27),Z5251,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2275,Z6302,Z2275,Z2275⟩,⟨(R (R (R Z3180 u58 58) u61 61) u64 64),Z7087,(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4620,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u42 Z1723 42),(R Z5575 u114 114),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2582 u58 58),(R Z6553 u46 46),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3505,(R (R (R Z7264 u64 64) u95 95) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R Z833 u25 25),(R Z4781 u78 78),(R Z833 u25 25),(R Z833 u25 25)⟩,⟨Z1943,Z5797,Z1943,Z1943⟩,⟨(R u117 Z2747 117),Z6748,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3735,(R (R Z7483 u46 46) u47 47),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4002 u78 78),(R Z7640 u47 47),(R u68 Z161 68)⟩,⟨Z1140,(R Z5133 u86 86),Z1140,Z1140⟩,⟨Z2080,(R Z6086 u46 46),Z2080,Z2080⟩,⟨(R u121 Z2942 121),(R Z6979 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4404,(R (R Z7787 u46 46) u95 95),(R u68 Z367 68)⟩,⟨(R (R Z1469 u25 25) u61 61),Z5294,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨Z2388,Z6362,Z2388,Z2388⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7124 u46 46),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4683 u114 114),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1799,Z5659,Z1799,Z1799⟩,⟨Z2667,Z6634,Z2667,Z2667⟩,⟨Z3570,(R Z7328 u46 46),Z3570,Z3570⟩⟩,⟨⟨Z917,(R (R Z4843 u78 78) u114 114),Z917,Z917⟩,⟨Z1969,Z5813,Z1969,Z1969⟩,⟨(R u53 Z2763 53),Z6798,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3782,Z7510,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4042 u78 78),(R (R Z7681 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R Z1180 u95 95),(R Z5163 u86 86),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2217,Z6150,Z2217,Z2217⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7018 u46 46),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4498,(R (R Z7811 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1508,Z5521,Z1508,Z1508⟩,⟨(R u79 Z2447 79),Z6426,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3341,(R Z7148 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z735 79),Z4713,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u4 Z1833 4),(R Z5697 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2698,Z6682,Z2698,Z2698⟩,⟨Z3641,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3641,Z3641⟩⟩,⟨⟨(R u4 Z982 4),(R Z4871 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2004,Z5851,Z2004,Z2004⟩,⟨(R u117 Z2834 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3823,(R Z7531 u95 95),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R Z7575 u47 47),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R Z4898 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2036,Z5954,Z2036,Z2036⟩,⟨(R Z2885 u64 64),Z6895,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4182 u86 86),(R (R (R Z7729 u46 46) u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨(R u26 Z1300 26),Z5223,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2241,(R (R Z6232 u64 64) u128 128),Z2241,Z2241⟩,⟨Z3098,Z7071,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z548 4),Z4550,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5555,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R Z2504 u128 128),Z6502,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3441,(R (R Z7201 u64 64) u128 128),Z3441,Z3441⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z4764 u78 78) u86 86),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u53 (R u45 Z1891 45) 53),(R Z5741 u114 114),(R u53 (R u45 Z1891 45) 53),(R u53 (R u45 Z1891 45) 53)⟩,⟨(R u53 Z2732 53),Z6732,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3708,(R (R Z7452 u64 64) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3966,(R (R (R Z7604 u64 64) u95 95) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1097,(R Z5106 u86 86),Z1097,Z1097⟩,⟨Z2065,(R (R Z6026 u64 64) u128 128),Z2065,Z2065⟩,⟨(R u121 Z2930 121),(R Z6955 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4250,(R (R Z7762 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1394,Z5264,Z1394,Z1394⟩,⟨Z2287,Z6318,Z2287,Z2287⟩,⟨Z3201,Z7095,Z3201,Z3201⟩⟩,⟨⟨(R u68 Z587 68),Z4662,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1760 u106 106),Z5579,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2623,(R (R Z6568 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3533,(R Z7283 u46 46),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z849 65),(R Z4815 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1952,Z5801,Z1952,Z1952⟩,⟨(R u117 Z2751 117),Z6769,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3741,Z7490,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4022 u78 78),(R Z7649 u47 47),(R u68 Z165 68)⟩,⟨Z1151,(R Z5139 u86 86),Z1151,Z1151⟩,⟨(R u121 Z2125 121),Z6106,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2973 121),Z6990,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4414,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u68 Z377 68)⟩,⟨(R (R Z1473 u25 25) u61 61),(R Z5300 u114 114),(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6377,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R (R Z3259 u95 95) u128 128),Z7129,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z654,(R Z4690 u114 114),Z654,Z654⟩,⟨Z1808,Z5673,Z1808,Z1808⟩,⟨Z2671,(R (R Z6652 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3579,(R Z7349 u46 46),Z3579,Z3579⟩⟩,⟨⟨Z950,(R Z4847 u78 78),Z950,Z950⟩,⟨Z1973,(R Z5838 u114 114),Z1973,Z1973⟩,⟨Z2806,(R (R Z6805 u64 64) u128 128),Z2806,Z2806⟩,⟨Z3787,Z7517,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4048 u78 78),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1195,(R Z5174 u86 86),Z1195,Z1195⟩,⟨Z2222,(R (R Z6165 u64 64) u128 128),Z2222,Z2222⟩,⟨(R u121 Z3036 121),(R Z7028 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z436,Z4506,(R (R Z7817 u64 64) u128 128),Z436⟩,⟨(R u26 Z1518 26),Z5527,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6446 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3355,(R Z7155 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z742 79),Z4721,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1838 4),Z5704,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2709,(R (R Z6689 u46 46) u47 47),Z2709,Z2709⟩,⟨Z3647,(R Z7402 u95 95),Z3647,Z3647⟩⟩,⟨⟨(R u4 Z989 4),(R Z4875 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2010,(R Z5856 u114 114),Z2010,Z2010⟩,⟨(R u117 Z2844 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3829,(R Z7537 u95 95),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3839,(R (R Z7556 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),(R Z4887 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2021,(R Z5862 u114 114),Z2021,Z2021⟩,⟨Z2857,Z6861,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z213 65),(R Z4142 u86 86),(R Z7697 u95 95),(R u65 Z213 65)⟩,⟨(R u96 Z1213 96),(R (R Z5179 u86 86) u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2228,Z6178,Z2228,Z2228⟩,⟨Z3072,(R (R Z7036 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4512,(R (R Z7826 u64 64) u128 128),(R (R Z487 u78 78) u90 90)⟩,⟨(R u27 Z1564 27),Z5533,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2482,Z6469,Z2482,Z2482⟩,⟨Z3382,Z7165,Z3382,Z3382⟩⟩,⟨⟨(R u79 Z753 79),Z4729,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u68 Z1857 68),Z5720,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2716 u114 114),(R (R (R Z6705 u47 47) u64 64) u128 128),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3677,(R (R Z7422 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,Z7586,(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R Z4903 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2052,Z5970,Z2052,Z2052⟩,⟨Z2898,Z6903,Z2898,Z2898⟩⟩,⟨⟨(R Z302 u15 15),Z4206,(R (R Z7738 u47 47) u95 95),(R Z302 u15 15)⟩,⟨(R (R u26 (R Z1312 u25 25) 26) u58 58),Z5230,(R (R u26 (R Z1312 u25 25) 26) u58 58),(R (R u26 (R Z1312 u25 25) 26) u58 58)⟩,⟨Z2248,Z6270,Z2248,Z2248⟩,⟨(R Z3103 u128 128),Z7077,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4606,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u65 Z1692 65),Z5567,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6518 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3470,(R Z7223 u46 46),Z3470,Z3470⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4772 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u117 Z1913 117),Z5747,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2739 117),Z6738,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3719,(R (R Z7467 u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z3980 u78 78) u86 86),(R (R Z7626 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1102,(R Z5112 u86 86),Z1102,Z1102⟩,⟨Z2071,Z6050,Z2071,Z2071⟩,⟨(R u121 Z2935 121),Z6965,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4378,(R (R Z7768 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u26 Z1410 26),Z5280,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2293,Z6342,Z2293,Z2293⟩,⟨(R Z3206 u128 128),Z7112,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z599,(R Z4673 u114 114),Z599,Z599⟩,⟨Z1782,Z5584,Z1782,Z1782⟩,⟨Z2649,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2649,Z2649⟩,⟨Z3545,(R (R Z7292 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨(R u26 Z882 26),(R Z4822 u78 78),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1961,(R Z5806 u114 114),Z1961,Z1961⟩,⟨(R u53 Z2756 53),(R Z6784 u95 95),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3761,(R (R Z7500 u64 64) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4030 u78 78),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u68 Z170 68)⟩,⟨Z1161,(R Z5146 u86 86),Z1161,Z1161⟩,⟨Z2189,Z6129,Z2189,Z2189⟩,⟨(R u57 Z3002 57),(R (R Z7005 u46 46) u95 95),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4420,(R Z7800 u47 47),(R u1 Z392 1)⟩,⟨(R Z1497 u95 95),Z5306,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u79 Z2434 79),(R (R Z6397 u64 64) u128 128),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3321,(R Z7137 u95 95),Z3321,Z3321⟩⟩,⟨⟨Z663,Z4701,Z663,Z663⟩,⟨Z1817,Z5679,Z1817,Z1817⟩,⟨Z2679,Z6666,Z2679,Z2679⟩,⟨Z3595,(R (R Z7361 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨(R Z968 u91 91),(R Z4854 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1984,Z5844,Z1984,Z1984⟩,⟨(R u53 Z2817 53),Z6821,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3799,(R Z7522 u95 95),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R Z7562 u46 46),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R (R Z4891 u78 78) u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2026,Z5866,Z2026,Z2026⟩,⟨Z2875,(R Z6871 u47 47),Z2875,Z2875⟩⟩,⟨⟨Z225,(R (R Z4166 u86 86) u114 114),(R Z7703 u95 95),Z225⟩,⟨(R u96 Z1226 96),(R Z5183 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2234,Z6210,Z2234,Z2234⟩,⟨(R Z3076 u58 58),(R Z7049 u46 46),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨Z493,Z4527,(R Z7834 u47 47),Z493⟩,⟨(R u96 Z1643 96),Z5538,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2489,(R (R Z6489 u64 64) u128 128),Z2489,Z2489⟩,⟨Z3388,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4754 u78 78) u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u68 Z1863 68),Z5724,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3686,Z7439,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,(R Z7594 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1082,(R Z5066 u86 86),Z1082,Z1082⟩,⟨Z2057,Z6002,Z2057,Z2057⟩,⟨(R Z2907 u128 128),Z6934,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4230 u114 114),(R (R Z7747 u64 64) u128 128),(R u79 Z315 79)⟩,⟨(R u27 Z1347 27),Z5234,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2267,(R (R Z6290 u64 64) u128 128),Z2267,Z2267⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7082,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4611,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1706,Z5571,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6532 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3477,(R Z7253 u46 46),Z3477,Z3477⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4778 u78 78) u114 114),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1931,Z5751,Z1931,Z1931⟩,⟨(R u117 Z2743 117),(R Z6744 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3727,(R Z7476 u47 47),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3994 u78 78),(R (R Z7632 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1134,(R Z5129 u86 86),Z1134,Z1134⟩,⟨Z2077,Z6077,Z2077,Z2077⟩,⟨(R u121 Z2939 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4399 u114 114),(R (R (R Z7781 u64 64) u95 95) u128 128),(R u68 Z361 68)⟩,⟨Z1447,Z5284,Z1447,Z1447⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z6350,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3229,Z7118,Z3229,Z3229⟩⟩,⟨⟨(R u45 Z618 45),(R Z4680 u114 114),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨Z1794,Z5656,Z1794,Z1794⟩,⟨Z2663,(R (R Z6626 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3566,(R (R Z7306 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z4838 u78 78),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1965,Z5810,Z1965,Z1965⟩,⟨(R u53 Z2760 53),Z6793,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3776,Z7506,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4038 u78 78),(R (R Z7672 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R Z1177 u95 95),(R Z5160 u86 86),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R Z2212 u41 41) u47 47),Z6140,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7013 u47 47),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4490 u114 114),Z7806,(R u65 Z421 65)⟩,⟨(R u26 Z1505 26),Z5310,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2444,Z6418,Z2444,Z2444⟩,⟨Z3333,(R (R (R Z7144 u64 64) u95 95) u128 128),Z3333,Z3333⟩⟩,⟨⟨(R Z677 u46 46),Z4708,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u4 Z1827 4),(R Z5694 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2684,(R Z6673 u46 46),Z2684,Z2684⟩,⟨Z3632,(R (R Z7387 u64 64) u128 128),Z3632,Z3632⟩⟩,⟨⟨(R u4 Z976 4),(R Z4858 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2001 u47 47),Z5848,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2821 53),Z6831,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3806,(R Z7528 u47 47),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,Z7567,(R u65 Z26 65)⟩,⟨Z1023,(R Z4895 u78 78),Z1023,Z1023⟩,⟨Z2030,Z5870,Z2030,Z2030⟩,⟨Z2882,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z249,(R Z4174 u86 86),(R (R Z7726 u64 64) u128 128),Z249⟩,⟨(R u121 Z1280 121),(R Z5189 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,(R Z6224 u47 47),Z2238,Z2238⟩,⟨Z3092,(R Z7064 u46 46),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z532 79),Z4542,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u79 Z532 79)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5552,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2498,Z6494,Z2498,Z2498⟩,⟨Z3425,Z7191,Z3425,Z3425⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4761 u78 78) u86 86),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u53 Z1874 53),Z5736,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2728 53),Z6725,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3694,(R Z7444 u95 95),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3884,(R Z7600 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1090,(R Z5072 u86 86),Z1090,Z1090⟩,⟨Z2061,(R Z6018 u47 47),Z2061,Z2061⟩,⟨(R Z2911 u128 128),Z6946,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z330,Z4245,(R Z7756 u47 47),Z330⟩,⟨(R u27 Z1359 27),Z5256,(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨Z2276,Z6306,Z2276,Z2276⟩,⟨(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z7090,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4652 u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u42 Z1729 42),(R Z5576 u114 114),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2583,(R Z6554 u46 46),Z2583,Z2583⟩,⟨Z3527,Z7273,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z840 65),(R Z4782 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1945 u46 46),Z5798,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2748 117),(R Z6760 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3737,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4008 u78 78),Z7641,(R u68 Z162 68)⟩,⟨Z1141,(R Z5134 u86 86),Z1141,Z1141⟩,⟨Z2081,Z6094,Z2081,Z2081⟩,⟨(R u121 Z2943 121),Z6980,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4406,(R (R Z7788 u47 47) u95 95),(R u68 Z371 68)⟩,⟨(R (R Z1470 u25 25) u61 61),Z5295,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨(R (R Z2395 u106 106) u109 109),Z6364,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7125 u47 47),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4686 u114 114),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1802,Z5660,Z1802,Z1802⟩,⟨Z2668,(R Z6642 u47 47),Z2668,Z2668⟩,⟨Z3574,(R (R Z7331 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨(R u27 Z935 27),(R Z4844 u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1970,Z5814,Z1970,Z1970⟩,⟨(R u117 Z2781 117),Z6800,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3783,(R (R Z7511 u64 64) u128 128),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4044 u78 78),(R (R Z7682 u46 46) u47 47),(R u1 Z182 1)⟩,⟨(R Z1181 u95 95),(R Z5164 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2219,(R Z6153 u46 46),Z2219,Z2219⟩,⟨(R u121 Z3026 121),(R (R Z7021 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4501,(R (R Z7812 u46 46) u47 47),(R u65 Z428 65)⟩,⟨Z1509,Z5523,Z1509,Z1509⟩,⟨(R Z2448 u109 109),Z6430,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3351,(R Z7149 u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z736 79),Z4714,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u4 Z1834 4),Z5701,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2699,(R (R Z6685 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3642,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨(R u4 Z984 4),(R Z4872 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2005,Z5852,Z2005,Z2005⟩,⟨(R u117 Z2835 117),(R Z6839 u95 95),(R u117 Z2835 117),(R u117 Z2835 117)⟩,⟨Z3826,(R Z7533 u95 95),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3868,Z7576,(R u65 Z30 65)⟩,⟨(R u53 Z1043 53),(R Z4899 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2038,Z5957,Z2038,Z2038⟩,⟨Z2891,(R Z6897 u46 46),Z2891,Z2891⟩⟩,⟨⟨(R Z277 u86 86),(R Z4185 u86 86),(R Z7730 u47 47),(R Z277 u86 86)⟩,⟨(R u26 Z1302 26),Z5224,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2242,Z6234,Z2242,Z2242⟩,⟨(R Z3099 u128 128),Z7072,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4552,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5556,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2505 u128 128),Z6506,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3446,Z7202,Z3446,Z3446⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4765 u78 78) u86 86),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u117 Z1900 117),(R Z5742 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),Z6733,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3710,(R Z7453 u95 95),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3967,Z7610,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,(R Z5108 u86 86),Z1098,Z1098⟩,⟨Z2066,(R (R Z6028 u64 64) u128 128),Z2066,Z2066⟩,⟨(R u121 Z2931 121),(R Z6956 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4252,(R (R Z7763 u46 46) u47 47),(R u4 Z340 4)⟩,⟨(R u27 (R u26 Z1396 26) 27),Z5265,(R u27 (R u26 Z1396 26) 27),(R u27 (R u26 Z1396 26) 27)⟩,⟨(R Z2289 u106 106),Z6322,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3202,(R Z7098 u95 95),Z3202,Z3202⟩⟩,⟨⟨(R u68 Z589 68),Z4663,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5580,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2634,(R Z6569 u95 95),Z2634,Z2634⟩,⟨Z3534,(R (R Z7286 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z851 65),(R Z4817 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,(R Z5802 u114 114),Z1954,Z1954⟩,⟨(R u117 Z2752 117),(R Z6775 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3756,Z7491,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4024 u78 78),(R (R Z7651 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1152,(R Z5141 u86 86),Z1152,Z1152⟩,⟨(R u42 Z2151 42),Z6110,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R (R Z2998 u90 90) u106 106) u114 114),(R (R Z6991 u64 64) u128 128),(R (R (R Z2998 u90 90) u106 106) u114 114),(R (R (R Z2998 u90 90) u106 106) u114 114)⟩⟩,⟨⟨(R u68 Z378 68),Z4416,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u68 Z378 68)⟩,⟨Z1479,(R Z5301 u114 114),Z1479,Z1479⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6378,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3260 u95 95) u128 128),Z7132,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z655,(R Z4692 u114 114),Z655,Z655⟩,⟨Z1813,Z5675,Z1813,Z1813⟩,⟨Z2672,Z6654,Z2672,Z2672⟩,⟨Z3589,(R (R Z7352 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z956,(R Z4848 u78 78),Z956,Z956⟩,⟨Z1974,(R Z5839 u114 114),Z1974,Z1974⟩,⟨(R u53 Z2807 53),(R Z6809 u95 95),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3789,(R Z7518 u46 46),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4122 u86 86),(R (R Z7687 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1198,(R Z5175 u86 86),Z1198,Z1198⟩,⟨Z2223,(R (R Z6166 u64 64) u128 128),Z2223,Z2223⟩,⟨(R u121 Z3037 121),(R (R Z7030 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u26 Z446 26),Z4507,Z7821,(R u26 Z446 26)⟩,⟨(R u26 Z1519 26),Z5528,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6448 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3357,(R (R Z7157 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z744 79),Z4722,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u68 Z1848 68),Z5706,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2710,(R Z6694 u46 46),Z2710,Z2710⟩,⟨Z3651,(R Z7408 u47 47),Z3651,Z3651⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4883 u78 78) u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2011,(R Z5857 u114 114),Z2011,Z2011⟩,⟨(R u117 Z2845 117),(R Z6848 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3830,(R (R (R Z7538 u64 64) u95 95) u128 128),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3840,(R Z7558 u47 47),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R Z4888 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2022,Z5863,Z2022,Z2022⟩,⟨Z2859,(R (R Z6862 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z214 65),(R Z4146 u86 86),(R Z7700 u95 95),(R u65 Z214 65)⟩,⟨Z1215,(R (R Z5180 u86 86) u114 114),Z1215,Z1215⟩,⟨Z2230,Z6182,Z2230,Z2230⟩,⟨(R (R Z3073 u58 58) u64 64),Z7038,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4520,(R (R (R Z7829 u46 46) u64 64) u128 128),(R (R Z490 u90 90) u106 106)⟩,⟨(R u27 Z1566 27),Z5535,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2484,Z6470,Z2484,Z2484⟩,⟨Z3384,(R (R Z7166 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4730,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u68 Z1859 68),Z5721,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2717,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2717,Z2717⟩,⟨Z3682,Z7428,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z35,Z3877,(R (R Z7587 u64 64) u128 128),Z35⟩,⟨(R u117 Z1069 117),(R Z5059 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2053,Z5974,Z2053,Z2053⟩,⟨Z2901,Z6910,Z2901,Z2901⟩⟩,⟨⟨(R Z303 u15 15),Z4210,(R Z7739 u95 95),(R Z303 u15 15)⟩,⟨(R (R u26 (R Z1313 u25 25) 26) u58 58),Z5231,(R (R u26 (R Z1313 u25 25) 26) u58 58),(R (R u26 (R Z1313 u25 25) 26) u58 58)⟩,⟨Z2249,Z6274,Z2249,Z2249⟩,⟨(R Z3104 u128 128),(R Z7078 u46 46),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4608,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u65 Z1694 65),Z5568,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6524 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3471,(R (R Z7226 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u79 Z793 79),(R Z4773 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1919 u109 109),Z5748,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2740 117),(R Z6739 u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3721,Z7468,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3982 u78 78),(R (R Z7627 u46 46) u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,(R Z5113 u86 86),Z1129,Z1129⟩,⟨Z2072,Z6054,Z2072,Z2072⟩,⟨(R u121 Z2936 121),(R Z6967 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4386,(R Z7771 u95 95),(R u4 Z351 4)⟩,⟨(R u96 Z1438 96),Z5281,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2294 u106 106),(R (R Z6345 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3207 u128 128),(R Z7114 u46 46),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u45 Z606 45),(R Z4674 u114 114),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1787,Z5585,Z1787,Z1787⟩,⟨Z2659,Z6606,Z2659,Z2659⟩,⟨Z3548,Z7297,Z3548,Z3548⟩⟩,⟨⟨Z887,(R Z4823 u78 78),Z887,Z887⟩,⟨Z1962,Z5807,Z1962,Z1962⟩,⟨(R u53 Z2757 53),Z6787,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3762,Z7501,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4032 u78 78),Z7661,(R u68 Z171 68)⟩,⟨Z1165,(R Z5147 u86 86),Z1165,Z1165⟩,⟨Z2198,Z6130,Z2198,Z2198⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7007 u95 95),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4470,Z7801,(R u1 Z398 1)⟩,⟨Z1498,Z5307,Z1498,Z1498⟩,⟨Z2435,(R (R Z6398 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3323,(R (R Z7141 u46 46) u95 95),Z3323,Z3323⟩⟩,⟨⟨Z664,Z4702,Z664,Z664⟩,⟨Z1818,(R Z5687 u114 114),Z1818,Z1818⟩,⟨Z2680,(R (R Z6669 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3596,(R (R Z7366 u46 46) u95 95),Z3596,Z3596⟩⟩,⟨⟨(R Z969 u91 91),(R Z4855 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1990,Z5845,Z1990,Z1990⟩,⟨(R u53 Z2818 53),Z6823,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3801,Z7523,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R (R Z4892 u78 78) u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2027,Z5867,Z2027,Z2027⟩,⟨Z2878,(R (R Z6873 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z236,(R Z4169 u86 86),(R (R (R Z7704 u64 64) u95 95) u128 128),Z236⟩,⟨(R u96 Z1228 96),(R Z5185 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2235,Z6214,Z2235,Z2235⟩,⟨Z3086,(R (R Z7052 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R Z515 u15 15),Z4528,Z7835,(R Z515 u15 15)⟩,⟨(R u96 Z1644 96),Z5539,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2491,(R (R Z6490 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3390,(R Z7170 u47 47),Z3390,Z3390⟩⟩,⟨⟨Z758,(R (R Z4756 u78 78) u86 86),Z758,Z758⟩,⟨(R u68 Z1864 68),(R Z5732 u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z6714,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3689,(R Z7440 u46 46),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,(R (R Z7596 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1084,(R (R Z5067 u86 86) u114 114),Z1084,Z1084⟩,⟨Z2058,Z6006,Z2058,Z2058⟩,⟨Z2908,Z6940,Z2908,Z2908⟩⟩,⟨⟨(R u79 Z316 79),Z4234,(R Z7750 u46 46),(R u79 Z316 79)⟩,⟨(R u27 Z1348 27),Z5247,(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨Z2273,Z6294,Z2273,Z2273⟩,⟨Z3158,Z7085,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z574 68),Z4613,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1712,(R Z5572 u114 114),Z1712,Z1712⟩,⟨Z2576,(R Z6533 u95 95),Z2576,Z2576⟩,⟨Z3495,(R (R Z7256 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z811,(R Z4779 u78 78),Z811,Z811⟩,⟨Z1937,Z5752,Z1937,Z1937⟩,⟨(R u117 Z2744 117),(R Z6745 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3729,(R (R Z7478 u64 64) u128 128),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z3996 u78 78),Z7633,(R u68 Z159 68)⟩,⟨Z1135,(R Z5131 u86 86),Z1135,Z1135⟩,⟨Z2078,Z6078,Z2078,Z2078⟩,⟨(R u121 Z2940 121),Z6976,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4400 u114 114),(R (R Z7783 u46 46) u95 95),(R u68 Z365 68)⟩,⟨Z1449,(R Z5292 u114 114),Z1449,Z1449⟩,⟨(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61),Z6354,(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61),(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7120,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u45 Z619 45),(R Z4681 u114 114),(R u45 Z619 45),(R u45 Z619 45)⟩,⟨Z1796,(R Z5657 u114 114),Z1796,Z1796⟩,⟨Z2665,(R (R Z6628 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3568,Z7307,Z3568,Z3568⟩⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z4840 u78 78),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1966,Z5811,Z1966,Z1966⟩,⟨(R u53 Z2761 53),Z6795,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3778,(R Z7508 u46 46),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z175,(R Z4039 u78 78),(R Z7674 u46 46),Z175⟩,⟨Z1178,(R Z5161 u86 86),Z1178,Z1178⟩,⟨(R (R Z2215 u41 41) u47 47),Z6142,(R (R Z2215 u41 41) u47 47),(R (R Z2215 u41 41) u47 47)⟩,⟨(R u57 Z3013 57),Z7014,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4494,(R (R Z7807 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u26 Z1506 26),Z5311,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u79 Z2445 79),Z6422,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3337,Z7145,Z3337,Z3337⟩⟩,⟨⟨(R u79 Z732 79),Z4710,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u4 Z1828 4),(R Z5695 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2692,(R Z6674 u46 46),Z2692,Z2692⟩,⟨Z3633,(R (R Z7391 u64 64) u128 128),Z3633,Z3633⟩⟩,⟨⟨(R u4 Z978 4),(R Z4869 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2002 u47 47),Z5849,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2822 53),Z6833,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3808,Z7529,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R Z7569 u95 95),(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),(R Z4896 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2032,Z5871,Z2032,Z2032⟩,⟨(R Z2883 u64 64),(R (R (R Z6882 u47 47) u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z250,(R Z4177 u86 86),(R (R Z7727 u46 46) u47 47),Z250⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5191 u86 86),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2239,Z6226,Z2239,Z2239⟩,⟨Z3093,(R Z7065 u47 47),Z3093,Z3093⟩⟩,⟨⟨(R Z543 u91 91),Z4545,(R (R (R Z7841 u47 47) u64 64) u128 128),(R Z543 u91 91)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5553 u114 114),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2502,(R Z6497 u95 95),Z2502,Z2502⟩,⟨Z3427,Z7197,Z3427,Z3427⟩⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4762 u78 78) u86 86) u114 114),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z5737,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u53 Z2729 53),(R Z6727 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3696,(R Z7449 u46 46),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3885,(R (R Z7601 u46 46) u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1092,(R Z5103 u86 86),Z1092,Z1092⟩,⟨Z2062,Z6022,Z2062,Z2062⟩,⟨(R u57 Z2920 57),(R Z6950 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z334,Z4246,(R (R Z7758 u64 64) u128 128),Z334⟩,⟨(R u27 (R Z1363 u25 25) 27),Z5259,(R u27 (R Z1363 u25 25) 27),(R u27 (R Z1363 u25 25) 27)⟩,⟨Z2278,Z6310,Z2278,Z2278⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7091 u46 46),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4656,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1735,Z5577,Z1735,Z1735⟩,⟨(R Z2585 u58 58),(R (R Z6565 u64 64) u128 128),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3530,(R Z7274 u46 46),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z843 65),(R Z4783 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1948 u46 46),Z5799,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2749 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3738,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4014 u78 78),(R (R Z7642 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1143,(R Z5135 u86 86),Z1143,Z1143⟩,⟨Z2082,(R (R Z6098 u64 64) u128 128),Z2082,Z2082⟩,⟨(R u121 Z2944 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4409,(R Z7789 u95 95),(R u68 Z372 68)⟩,⟨(R Z1471 u61 61),Z5296,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z6366 u95 95),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7127 u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4688 u114 114),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1803,Z5661,Z1803,Z1803⟩,⟨Z2669,Z6646,Z2669,Z2669⟩,⟨Z3575,(R Z7339 u46 46),Z3575,Z3575⟩⟩,⟨⟨Z940,(R Z4845 u78 78),Z940,Z940⟩,⟨Z1971,Z5815,Z1971,Z1971⟩,⟨(R u117 Z2782 117),(R Z6802 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3784,Z7512,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4045 u78 78),(R Z7683 u46 46),(R u1 Z186 1)⟩,⟨Z1182,(R (R Z5172 u86 86) u114 114),Z1182,Z1182⟩,⟨Z2220,(R Z6158 u47 47),Z2220,Z2220⟩,⟨(R u121 Z3027 121),(R Z7023 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4502,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1510,Z5525,Z1510,Z1510⟩,⟨Z2454,(R Z6440 u47 47),Z2454,Z2454⟩,⟨Z3352,Z7150,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z738 79),Z4716,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u4 Z1836 4),Z5702,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2700,(R (R Z6686 u64 64) u128 128),Z2700,Z2700⟩,⟨Z3644,(R (R Z7397 u64 64) u128 128),Z3644,Z3644⟩⟩,⟨⟨(R u4 Z986 4),(R Z4873 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2008,(R Z5854 u114 114),Z2008,Z2008⟩,⟨(R u117 Z2836 117),(R Z6844 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3827,(R (R Z7535 u46 46) u95 95),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R (R Z7577 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),(R Z4900 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2040,Z5958,Z2040,Z2040⟩,⟨Z2892,(R Z6898 u47 47),Z2892,Z2892⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4186 u86 86),(R (R (R Z7731 u47 47) u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨(R u26 Z1305 26),Z5226,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u42 Z2243 42),Z6250,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R Z3100 u128 128),(R Z7073 u95 95),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4596,(R (R Z7848 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1659,Z5557,Z1659,Z1659⟩,⟨(R Z2506 u128 128),Z6510,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3451,Z7205,Z3451,Z3451⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4766 u78 78) u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u117 Z1903 117),Z5743,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6734,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3712,(R (R Z7457 u46 46) u95 95),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z3977 u78 78) u86 86),Z7613,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1099,(R (R Z5109 u86 86) u114 114),Z1099,Z1099⟩,⟨Z2067,Z6030,Z2067,Z2067⟩,⟨(R u121 Z2932 121),Z6957,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4373,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R u27 (R u26 Z1397 26) 27),Z5266,(R u27 (R u26 Z1397 26) 27),(R u27 (R u26 Z1397 26) 27)⟩,⟨(R Z2290 u106 106),Z6326,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3203,Z7099,Z3203,Z3203⟩⟩,⟨⟨(R u68 Z590 68),Z4665,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5581,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2635,(R Z6578 u95 95),Z2635,Z2635⟩,⟨Z3539,(R (R Z7287 u46 46) u47 47),Z3539,Z3539⟩⟩,⟨⟨Z859,(R Z4819 u78 78),Z859,Z859⟩,⟨Z1955,(R Z5803 u114 114),Z1955,Z1955⟩,⟨Z2753,(R (R Z6778 u64 64) u128 128),Z2753,Z2753⟩,⟨Z3758,(R Z7492 u95 95),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4026 u78 78) u114 114),(R Z7652 u95 95),(R u68 Z167 68)⟩,⟨Z1153,(R (R Z5142 u86 86) u114 114),Z1153,Z1153⟩,⟨(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58),Z6114,(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58)⟩,⟨Z2999,(R Z6997 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z379 68),Z4417,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u68 Z379 68)⟩,⟨Z1481,(R Z5302 u114 114),Z1481,Z1481⟩,⟨(R (R Z2400 u78 78) u106 106),Z6382,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7133 u46 46),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z657,Z4694,Z657,Z657⟩,⟨Z1814,Z5676,Z1814,Z1814⟩,⟨Z2673,(R Z6657 u46 46),Z2673,Z2673⟩,⟨Z3591,(R Z7353 u95 95),Z3591,Z3591⟩⟩,⟨⟨(R Z964 u91 91),(R Z4850 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1975,(R Z5840 u114 114),Z1975,Z1975⟩,⟨(R u53 Z2808 53),Z6812,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3791,(R Z7519 u47 47),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4133 u86 86),Z7689,(R u65 Z207 65)⟩,⟨(R Z1203 u32 32),(R Z5176 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2224,(R (R Z6168 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u121 Z3039 121),(R (R Z7031 u46 46) u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u42 Z453 42),Z4509,(R (R Z7822 u64 64) u128 128),(R u42 Z453 42)⟩,⟨Z1520,Z5529,Z1520,Z1520⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6450,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3359,(R Z7159 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z746 79),Z4725,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u68 Z1851 68),Z5707,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2713 u114 114),(R (R (R Z6697 u46 46) u64 64) u128 128),(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3671,(R (R Z7410 u64 64) u128 128),Z3671,Z3671⟩⟩,⟨⟨(R u68 Z999 68),(R Z4884 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2012,(R Z5859 u114 114),Z2012,Z2012⟩,⟨(R u117 Z2846 117),(R (R Z6852 u46 46) u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3833,(R Z7542 u46 46),Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35231 ok35231)
