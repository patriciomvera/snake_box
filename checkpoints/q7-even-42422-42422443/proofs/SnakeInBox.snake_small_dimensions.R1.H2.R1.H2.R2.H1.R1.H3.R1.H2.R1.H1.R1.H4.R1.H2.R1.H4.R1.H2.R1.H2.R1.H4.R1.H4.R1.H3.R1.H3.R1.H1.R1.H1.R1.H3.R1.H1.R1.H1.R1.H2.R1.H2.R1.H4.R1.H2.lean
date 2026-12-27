import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s30165 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 90117) (lf 90117)) (node (lf 7046832169) (lf 10603987034) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 140752723689542) (lf 13758980235) (lf 13758980235)) (node (lf 16040911055) (lf 1153049062452035672) (lf 16040911055) (lf 16040911055))) (node (node (lf 1646761) (lf 125354929856612) (lf 1646761) (lf 1646761)) (node (lf 401425) (lf 7600977391653600460852) (lf 401425) (lf 401425)) (node (lf 14430134467) (lf 1153049057351761932) (lf 14430134467) (lf 14430134467)) (lf 2089211)) (node (node (lf 1812111379) (lf 1035953267681312868) (lf 1812111379) (lf 1812111379)) (node (lf 105015911211163) (lf 1144039658134208602) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825607806998102042) (lf 1153049058022850582) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162391)) (node (node (lf 837756402512576650) (lf 1135009369000722460) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 46734412161093) (lf 1022435873004388378) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274537) (lf 7969930285327948841008) (lf 7047274537) (lf 7047274537)) (lf 3457357))) (node (node (node (lf 1138823) (lf 3473791) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 1144009971319816236) (lf 3959808043) (lf 3959808043)) (node (lf 13758931085) (lf 140754334580840) (lf 13758931085) (lf 13758931085)) (lf 811059)) (node (node (lf 13624369291) (lf 837765197128482862) (lf 13624369291) (lf 13624369291)) (node (lf 837768498751226002) (lf 963872580879171642) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 134704738771141) (lf 1153030365788028942) (lf 134704738771141) (lf 134704738771141)) (lf 2089087)) (node (node (lf 46732801187861) (lf 125354929586204) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 846753702403866636) (lf 8389107765) (lf 8389107765)) (node (lf 69825364418639) (lf 8560226083593100328986) (lf 69825364418639) (lf 69825364418639)) (lf 3309861)) (node (node (lf 104464276209806) (lf 116554273030172) (lf 104464276209806) (lf 104464276209806)) (node (lf 56630687948871) (lf 1044959919260631078) (lf 56630687948871) (lf 56630687948871)) (node (lf 892971) (lf 972881985465417790) (lf 892971) (lf 892971)) (lf 3227993))) (node (node (node (lf 1351813) (lf 102258473926663) (lf 1351813) (lf 1351813)) (node (lf 1433647) (lf 117654187327532) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 6493947545257412608012) (lf 131405532684431) (lf 131405532684431)) (lf 1728691)) (node (node (lf 81605370723237347941498886) (lf 112159112249420) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702591025301) (lf 8486529206778466173004) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 1153018271562596372) (lf 119311441748167) (lf 119311441748167)) (lf 2105598)) (node (node (lf 118208171532435) (lf 139646432804892) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228341807) (lf 1022424877082640398) (lf 4228341807) (lf 4228341807)) (node (lf 57731139018789) (lf 6936768496512700645414) (lf 57731139018789) (lf 57731139018789)) (lf 3522869)) (node (node (lf 8338730055520019054755) (lf 125351037239324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 124807187726396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958059) (lf 1153029269363392572) (lf 1958059) (lf 1958059)) (lf 3490145))) (node (node (node (lf 598041) (lf 126452897726492) (lf 598041) (lf 598041)) (node (lf 96218744414351) (lf 7600977388355065577518) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858316945) (lf 1044936278015803404) (lf 114912858316945) (lf 114912858316945)) (lf 16443547829)) (node (node (lf 5435957263) (lf 117656670437462) (lf 5435957263) (lf 5435957263)) (node (lf 12416614552) (lf 1026937269984690260) (lf 12416614552) (lf 12416614552)) (node (lf 6510288981) (lf 1153006177068728342) (lf 6510288981) (lf 6510288981)) (lf 3178765)) (node (node (lf 12416393365) (lf 954862082686615580) (lf 12416393365) (lf 12416393365)) (node (lf 4228358193) (lf 124806919012374) (lf 4228358193) (lf 4228358193)) (node (lf 13208364209916567371814) (lf 7231970450385677025328) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3522881)) (node (node (lf 6912548903) (lf 102265185370170) (lf 6912548903) (lf 6912548903)) (node (lf 14027399365) (lf 1022435875286089788) (lf 14027399365) (lf 14027399365)) (node (lf 7315497005) (lf 1153030369411907652) (lf 7315497005) (lf 7315497005)) (lf 3408241)))) (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (node (lf 15637749927) (lf 138549069316192) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 1044959922079203408) (lf 42336231399437) (lf 42336231399437)) (lf 16040714415)) (node (node (lf 1812045835) (lf 139648581017726) (lf 1812045835) (lf 1812045835)) (node (lf 97318457376912) (lf 963869282344288308) (lf 97318457376912) (lf 97318457376912)) (node (lf 46734814781461) (lf 8559982882616152113166) (lf 46734814781461) (lf 46734814781461)) (lf 14020088513050675347516)) (node (node (lf 10134659219) (lf 1135033558861054054) (lf 10134659219) (lf 10134659219)) (node (lf 9224218816401005428890) (lf 1135033558256894048) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2064588) (lf 792718203121172506) (lf 2064588) (lf 2064588)) (lf 3326231)) (node (node (lf 15944730714125) (lf 963882476215304220) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115941660810297348) (lf 1022413883442593828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 860233) (lf 8560262124484747264048) (lf 860233) (lf 860233)) (lf 3178833))) (node (node (node (lf 1335435) (lf 126452897726469) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 98962489376812) (lf 12550791339) (lf 12550791339)) (node (lf 52232238784583) (lf 5682263784414951669772) (lf 52232238784583) (lf 52232238784583)) (lf 2007267)) (node (node (lf 42334217805837) (lf 1035923580733145134) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716799950764785700) (lf 1035930175722487866) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 134704470204565) (lf 1153049057485979662) (lf 134704470204565) (lf 134704470204565)) (lf 14093884496544365527102)) (node (node (lf 83418980840616371656237060) (lf 95660598984732) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33538661785629) (lf 1022425976460066828) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510338129) (lf 828759099465662500) (lf 6510338129) (lf 6510338129)) (lf 3309863)) (node (node (lf 794653) (lf 1144030862041055260) (lf 794653) (lf 794653)) (node (lf 98531217821735768226848774) (lf 1022420481317765168) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811083) (lf 140750643200068) (lf 811083) (lf 811083)) (lf 3359067))) (node (node (node (lf 188423) (lf 117653515763717) (lf 188423) (lf 188423)) (node (lf 34637770711055) (lf 138546787336236) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071971074416656526) (lf 7969687071156861091852) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 958565)) (node (node (lf 113811198713999) (lf 1144026464464650316) (lf 113811198713999) (lf 113811198713999)) (node (lf 9002857885867424759956) (lf 8486466157483194499150) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 140749837598740) (lf 135804250415255) (lf 135804250415255)) (lf 3260675)) (node (node (lf 963857191877664902) (lf 927837185984806940) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8523341871) (lf 124806918995988) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132901) (lf 8560226090190170095654) (lf 130307766132901) (lf 130307766132901)) (lf 3473719)) (node (node (lf 55528894341157) (lf 1035953265466703900) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 118759604641880) (lf 5973286983) (lf 5973286983)) (node (lf 1663147) (lf 1153035866433257532) (lf 1663147) (lf 1663147)) (lf 3424613))) (node (node (node (lf 1253511) (lf 139647037456412) (lf 1253511) (lf 1253511)) (node (lf 7010555477762724118670) (lf 927837187193028654) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912791167120) (lf 7969840193544191967244) (lf 114912791167120) (lf 114912791167120)) (lf 16577781975)) (node (node (lf 401425) (lf 8926265434) (lf 401425) (lf 401425)) (node (lf 1531963) (lf 117654187360342) (lf 1531963) (lf 1531963)) (node (lf 119311441764553) (lf 828759098526138390) (lf 119311441764553) (lf 119311441764553)) (lf 3162383)) (node (node (lf 50031738724379) (lf 1026919677798285340) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926021685296) (lf 1022431474689376278) (lf 175926021685296) (lf 175926021685296)) (node (lf 128108608413863) (lf 846773493277622320) (lf 128108608413863) (lf 128108608413863)) (lf 3195205)) (node (node (lf 127005338427555) (lf 1035940075085283404) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077641) (lf 140754334220348) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 140750642462788) (lf 1957999) (lf 1957999)) (lf 3539313)))) (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 1144052854421438588) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082829) (lf 124809066037336) (lf 114912724082829) (lf 114912724082829)) (lf 1657385143260479536)) (node (node (lf 9597722763) (lf 98964972404780) (lf 9597722763) (lf 9597722763)) (node (lf 3959857203) (lf 1144013269855060020) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623764) (lf 1153012773601722382) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17249050869)) (node (node (lf 10403111059) (lf 98966650126364) (lf 10403111059) (lf 10403111059)) (node (lf 4094124077) (lf 1022395190134030348) (lf 4094124077) (lf 4094124077)) (node (lf 53332690034767) (lf 140749837647898) (lf 53332690034767) (lf 53332690034767)) (lf 3178785)) (node (node (lf 4093878285) (lf 954876376337989660) (lf 4093878285) (lf 4093878285)) (node (lf 125908377247941) (lf 1022424878559035428) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108541542568) (lf 855787295641944124) (lf 128108541542568) (lf 128108541542568)) (lf 3342673))) (node (node (node (lf 1597603) (lf 8925839388) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 1135009369000722476) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 7010429357724455305228) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2023651)) (node (node (lf 81000834017453136398098436) (lf 1135006071070359604) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 101716973740197) (lf 9371873843126332932172) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587159) (lf 6936669407425293664276) (lf 48934106587159) (lf 48934106587159)) (lf 9445881521099734106302)) (node (node (lf 7822230218758660702340) (lf 113254932512796) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 139100906021045) (lf 1044959917515800588) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 846777896021753892) (lf 843875) (lf 843875)) (lf 3457325)) (node (node (lf 1335331) (lf 1035945568885194780) (lf 1335331) (lf 1335331)) (node (lf 118211393151171) (lf 1022431476434206768) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958125) (lf 118759604600920) (lf 1958125) (lf 1958125)) (lf 3490139))) (node (node (node (lf 1237127) (lf 8926265372) (lf 1237127) (lf 1237127)) (node (lf 91277957943850287122137102) (lf 138546787385388) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412365) (lf 828759097855049740) (lf 53331750412365) (lf 53331750412365)) (lf 8389566549)) (node (node (lf 113811198828687) (lf 1026933971449659397) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228276263) (lf 1144027563506221134) (lf 4228276263) (lf 4228276263)) (node (lf 972895731106496662) (lf 8560136008302017871892) (lf 972895731106496662) (lf 972895731106496662)) (lf 3547567)) (node (node (lf 204823) (lf 95663954444316) (lf 204823) (lf 204823)) (node (lf 105015911243935) (lf 1130511268542185492) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003074085041039229124) (lf 855785096081817648) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473723)) (node (node (lf 125906229436579) (lf 1144052852273938460) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 17181728952) (lf 7047028805) (lf 7047028805)) (node (lf 1024109) (lf 1153049060572987452) (lf 1024109) (lf 1024109)) (lf 3424615))) (node (node (node (lf 1253509) (lf 102265185689658) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715618958) (lf 963865984212058158) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107603027) (lf 1153025967607234572) (lf 6107603027) (lf 6107603027)) (lf 25233883224)) (node (node (lf 11879456911) (lf 125353251864672) (lf 11879456911) (lf 11879456911)) (node (lf 94905178115550791936065562) (lf 1035945568885276758) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311374647448) (lf 140749837615126) (lf 119311374647448) (lf 119311374647448)) (lf 3293455)) (node (node (lf 10404368996933625331722) (lf 918836583665713180) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 13356277955) (lf 140754333909014) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 7969849220534656024624) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342661)) (node (node (lf 1035923583082487942) (lf 1144027565653999694) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5302231115) (lf 1022435875822960708) (lf 5302231115) (lf 5302231115)) (node (lf 909359) (lf 1153040265150922822) (lf 909359) (lf 909359)) (lf 3473779)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 963865983540641836) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 17180680286) (lf 114912724033677) (lf 114912724033677)) (lf 958563)) (node (node (lf 10403045515) (lf 9060483116) (lf 10403045515) (lf 10403045515)) (node (lf 12148170915) (lf 8486529193584326639668) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 846777894545358862) (lf 117112149942421) (lf 117112149942421)) (lf 17249050813)) (node (node (lf 14161240211) (lf 116558836432924) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860077) (lf 1022407284762116108) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701903) (lf 1153025968546758682) (lf 69825498701903) (lf 69825498701903)) (lf 3326241)) (node (node (lf 105014031999119) (lf 1035941170838618140) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670172895966150788) (lf 846767996055027750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108407095464) (lf 103366441812028) (lf 128108407095464) (lf 128108407095464)) (lf 3424599))) (node (node (node (lf 303109) (lf 98964972404764) (lf 303109) (lf 303109)) (node (lf 33538124849165) (lf 1035941170838618156) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405666967751) (lf 8559955859918876213260) (lf 131405666967751) (lf 131405666967751)) (lf 2056403)) (node (node (lf 112159850864772) (lf 1026922978548154426) (lf 112159850864772) (lf 112159850864772)) (node (lf 103916265447589) (lf 1026932871938179148) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 1153011674492731412) (lf 52232641372183) (lf 52232641372183)) (lf 17249059068)) (node (node (lf 10256777027746147745798) (lf 6442811420) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16912982202) (lf 1022401787338113038) (lf 16912982202) (lf 16912982202)) (node (lf 1892579) (lf 1153024869706203172) (lf 1892579) (lf 1892579)) (lf 3457327)) (node (node (lf 12013838499) (lf 125351037190172) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 140752723509296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941675) (lf 17181376606) (lf 1941675) (lf 1941675)) (lf 3318163))) (node (node (node (lf 204817) (lf 125353251864604) (lf 204817) (lf 204817)) (node (lf 97318524477583) (lf 7822257252446690033710) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510223437) (lf 1153018271025725452) (lf 6510223437) (lf 6510223437)) (lf 16980549861)) (node (node (lf 7600842271574581174406) (lf 1026937272199315540) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 170428463464486) (lf 1144027563506270286) (lf 170428463464486) (lf 170428463464486)) (node (lf 1777753) (lf 1153035863748902932) (lf 1777753) (lf 1777753)) (lf 3227913)) (node (node (lf 729113) (lf 1144009971319816220) (lf 729113) (lf 729113)) (node (lf 105015844126878) (lf 124804502634516) (lf 105015844126878) (lf 105015844126878)) (node (lf 9003074083391570215076) (lf 972878686393663536) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375425)) (node (node (lf 1026919682161262724) (lf 138549069316140) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512069) (lf 891816086956720188) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 1153040264614051902) (lf 7315693645) (lf 7315693645)) (lf 3457387))) (node (node (node (lf 1384593) (lf 10604290138) (lf 1384593) (lf 1384593)) (node (lf 3288719405) (lf 1135002771931267118) (lf 3288719405) (lf 3288719405)) (node (lf 6107586579) (lf 8560226075896518934540) (lf 6107586579) (lf 6107586579)) (lf 1040507)) (node (node (lf 14027202705) (lf 138547391594592) (lf 14027202705) (lf 14027202705)) (node (lf 105016045559963) (lf 125351037239386) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696389844703002698) (lf 1153030366324899862) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227925)) (node (node (lf 86871821664394) (lf 102260621656092) (lf 86871821664394) (lf 86871821664394)) (node (lf 14161600707) (lf 1022420479841370138) (lf 14161600707) (lf 14161600707)) (node (lf 7047274597) (lf 1153029268558086192) (lf 7047274597) (lf 7047274597)) (lf 3260743)) (node (node (lf 3288670247) (lf 117658348109910) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 140754334285892) (lf 6107521091) (lf 6107521091)) (node (lf 8523735119) (lf 1153040265822011472) (lf 8523735119) (lf 8523735119)) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 11342766245) (lf 138549069316186) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 1022435876628267088) (lf 13893198019) (lf 13893198019)) (node (lf 16040911023) (lf 140753058463838) (lf 16040911023) (lf 16040911023))) (node (node (lf 7379454317793767374980) (lf 126454441500774) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318457376912) (lf 918833286473154612) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134419) (lf 1153002877996924942) (lf 14430134419) (lf 14430134419)) (lf 2056379)) (node (node (lf 1812127763) (lf 1135032459349426276) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150620029098) (lf 1035953265466703968) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980287693) (lf 8560036932408750424090) (lf 16980287693) (lf 16980287693)) (lf 3211543)) (node (node (lf 1946378261) (lf 1144016568389681180) (lf 1946378261) (lf 1946378261)) (node (lf 55531042086981) (lf 1044959918455324698) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274537) (lf 936845485825196080) (lf 7047274537) (lf 7047274537)) (lf 3490125))) (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 3154468875) (lf 837768490630152236) (lf 3154468875) (lf 3154468875)) (node (lf 15906480269) (lf 6493893502061884063756) (lf 15906480269) (lf 15906480269)) (lf 13651140117477859147826)) (node (node (lf 7453250302387237781643) (lf 95666437832750) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 963872581281824826) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 1153035863346249742) (lf 119311307415701) (lf 119311307415701)) (lf 1720444884832075870)) (node (node (lf 83417800140907063963435012) (lf 126454441230364) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094009373) (lf 1022420478901846028) (lf 4094009373) (lf 4094009373)) (node (lf 12913288357932668993614) (lf 1153035864151556122) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3162407)) (node (node (lf 104464276177038) (lf 116554675683356) (lf 104464276177038) (lf 104464276177038)) (node (lf 98530627489893313900199942) (lf 101166881726512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909411) (lf 104465953439806) (lf 909411) (lf 909411)) (lf 3277145))) (node (node (node (lf 1613957) (lf 102263641554972) (lf 1613957) (lf 1613957)) (node (lf 34637904994343) (lf 1144031961552699436) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071971074416656582) (lf 828747003226963980) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 9224480056518695862450)) (node (node (lf 9961593105863934074886) (lf 112159112298572) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 103915996881045) (lf 954876377143345230) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 846777894948012052) (lf 119311441748119) (lf 119311441748119)) (lf 2105596)) (node (node (lf 711652314142883974) (lf 810743593928343580) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8523341883) (lf 1022425976594284558) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 1153018272770555942) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359031)) (node (node (lf 1351717) (lf 126450683084828) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 124807724597316) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 1153030368875036732) (lf 1859787) (lf 1859787)) (lf 3514795))) (node (node (node (lf 598057) (lf 138547525812252) (lf 598057) (lf 598057)) (node (lf 105015105904783) (lf 918829987938271278) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912791199944) (lf 140749837533196) (lf 114912791199944) (lf 114912791199944)) (lf 16443416757)) (node (node (lf 139277) (lf 117656804655190) (lf 139277) (lf 139277)) (node (lf 101716906541208) (lf 1035944469373648980) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510288969) (lf 1153011674626949142) (lf 6510288969) (lf 6510288969)) (lf 3195149)) (node (node (lf 14563877013) (lf 963869282075574300) (lf 14563877013) (lf 14563877013)) (node (lf 516157) (lf 846759199962005526) (lf 516157) (lf 516157)) (node (lf 131407277777095) (lf 7305757426680649449520) (lf 131407277777095) (lf 131407277777095)) (lf 3547567)) (node (node (lf 3154436131) (lf 1144016570537721914) (lf 3154436131) (lf 3154436131)) (node (lf 14564270277) (lf 103360737558588) (lf 14564270277) (lf 14564270277)) (node (lf 16980484325) (lf 8560226106682844512324) (lf 16980484325) (lf 16980484325)) (lf 3441009)))) (node (node (node (node (lf 548871) (lf 3375485) (lf 548871) (lf 548871)) (node (lf 11879653541) (lf 139648580960352) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 140751447810128) (lf 44535388872717) (lf 44535388872717)) (lf 1144045712428351662)) (node (node (lf 5033271307) (lf 139648581034110) (lf 5033271307) (lf 5033271307)) (node (lf 11879645328) (lf 963869282746941492) (lf 11879645328) (lf 11879645328)) (node (lf 48933972254741) (lf 1153006176531857422) (lf 48933972254741) (lf 48933972254741)) (lf 1711436586065756220)) (node (node (lf 10403094675) (lf 1144052852743716988) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 1144052852273938528) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16913170636) (lf 1153018271965249562) (lf 16913170636) (lf 16913170636)) (lf 3162395)) (node (node (lf 33537051025429) (lf 112156226453532) (lf 33537051025429) (lf 33537051025429)) (node (lf 97926681115943860034904068) (lf 124806919127076) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 860201) (lf 1153040263674527792) (lf 860201) (lf 860201)) (lf 3211601))) (node (node (node (lf 1597579) (lf 10604290076) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 1135006070465789996) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 6493920523659648335884) (lf 44535523106831) (lf 44535523106831)) (lf 2007251)) (node (node (lf 80999653353768227677749252) (lf 1135002772535476270) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11363716799950764785684) (lf 1135009369001033786) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9002984002601856041108) (lf 828744804740546580) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141304358953151)) (node (node (lf 117110136283283) (lf 98959536521244) (lf 117110136283283) (lf 117110136283283)) (node (lf 68723570810925) (lf 1022431474018287628) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510288977) (lf 6936768495413189017636) (lf 6510288977) (lf 6510288977)) (lf 3326247)) (node (node (lf 794649) (lf 117653784674332) (lf 794649) (lf 794649)) (node (lf 98531217821735768159698950) (lf 846773495223779376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811051) (lf 972891881070067792) (lf 811051) (lf 811051)) (lf 3391835))) (node (node (node (lf 319495) (lf 117653515763719) (lf 319495) (lf 319495)) (node (lf 91277957943850287122169894) (lf 139646433181740) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071971074416623758) (lf 8559982881516640485388) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 958549)) (node (node (lf 96217938911371) (lf 963883578881130574) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002839869819446395028) (lf 9371909873022863589454) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 7010609506107596963860) (lf 118211661586583) (lf 118211661586583)) (lf 3326211)) (node (node (lf 963857191810515078) (lf 954858784151683100) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341883) (lf 846758100450377748) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644037) (lf 1153040263003439142) (lf 134705812644037) (lf 134705812644037)) (lf 3359035)) (node (node (lf 88253503491431971867082756) (lf 1144039658134208540) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 124809066774616) (lf 7047028807) (lf 7047028807)) (node (lf 9224444023323630321834) (lf 972880879913992252) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457381))) (node (node (node (lf 1384583) (lf 10604306476) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651750) (lf 7896161322331974303790) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912656949392) (lf 846753702068322316) (lf 114912656949392) (lf 114912656949392)) (lf 7852597337)) (node (node (lf 663569) (lf 125353251864666) (lf 663569) (lf 663569)) (node (lf 94905178124558541550665770) (lf 1026938369496268886) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441764505) (lf 6936768487716607623190) (lf 119311441764505) (lf 119311441764505)) (lf 3211535)) (node (node (lf 50031738707987) (lf 1035926877187244060) (lf 50031738707987) (lf 50031738707987)) (node (lf 1597507) (lf 1022435872735952918) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 8560136023695180660784) (lf 131407143297191) (lf 131407143297191)) (lf 3227973)) (node (node (lf 783718705347707014) (lf 963883580558852174) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638143177) (lf 1022424880303865918) (lf 15638143177) (lf 15638143177)) (node (lf 909415) (lf 1153049061109858372) (lf 909415) (lf 909415)) (lf 3359091)))) (node (node (node (node (lf 548883) (lf 3473789) (lf 548883) (lf 548883)) (node (lf 15637815465) (lf 918829986595848236) (lf 15637815465) (lf 15637815465)) (node (lf 13758980293) (lf 1044959922616074328) (lf 13758980293) (lf 13758980293)) (lf 1657385143260282928)) (node (node (lf 10403029131) (lf 102263507337260) (lf 10403029131) (lf 10403029131)) (node (lf 3557187619) (lf 1026919677798645812) (lf 3557187619) (lf 3557187619)) (node (lf 12544308434414017740820) (lf 6936768483318561112078) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 141304224719037)) (node (node (lf 12013723795) (lf 102265185058844) (lf 12013723795) (lf 12013723795)) (node (lf 4094124061) (lf 1022398488668962828) (lf 4094124061) (lf 4094124061)) (node (lf 69825498701915) (lf 7674692296060883664922) (lf 69825498701915) (lf 69825498701915)) (lf 3211553)) (node (node (lf 87421577519247) (lf 963883575726948380) (lf 87421577519247) (lf 87421577519247)) (node (lf 7822338331541218279556) (lf 1044959919126413348) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1049465172316979368) (lf 882808893406216252) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391829))) (node (node (node (lf 7158066364012550996100) (lf 9060057116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 1144016568389681196) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465358) (lf 7231790286609372577804) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2023635)) (node (node (lf 79174300680324) (lf 1144013270325116980) (lf 79174300680324) (lf 79174300680324)) (node (lf 101716973740181) (lf 954875277631717452) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721031) (lf 7674539170375017906196) (lf 52232775721031) (lf 52232775721031)) (lf 1153061709118619838)) (node (node (lf 954862087049461892) (lf 116553870049308) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685099188) (lf 140752723214348) (lf 12685099188) (lf 12685099188)) (node (lf 811075) (lf 855785095276511268) (lf 811075) (lf 811075)) (lf 3522861)) (node (node (lf 2617548835) (lf 1135024762163740700) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 96763667791920) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941731) (lf 1044953873154637912) (lf 1941731) (lf 1941731)) (lf 3539291))) (node (node (node (lf 1368199) (lf 6442680327) (lf 1368199) (lf 1368199)) (node (lf 105015240155307) (lf 139646433230892) (lf 105015240155307) (lf 105015240155307)) (node (lf 5436465229) (lf 6936768482219049484300) (lf 5436465229) (lf 5436465229)) (lf 8389566517)) (node (node (lf 6420178585566483398790) (lf 1026933973664432206) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4228276247) (lf 1026933971449806926) (lf 4228276247) (lf 4228276247)) (node (lf 1108004270019068054) (lf 1153024868632461332) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3383707)) (node (node (lf 5972893719) (lf 1026916379263352860) (lf 5972893719) (lf 5972893719)) (node (lf 140200551866543) (lf 1022425976996937748) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074085041039229092) (lf 882806693846089776) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3506491)) (node (node (lf 810740302977712260) (lf 95668115193900) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5973352521) (lf 855787289937690684) (lf 5973352521) (lf 5973352521)) (node (lf 893005) (lf 7969930293024530235454) (lf 893005) (lf 893005)) (lf 3457383))) (node (node (node (lf 1384581) (lf 113260301951054) (lf 1384581) (lf 1384581)) (node (lf 8781505959233624260750) (lf 8486466139891008454702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107619411) (lf 1153029266142167052) (lf 6107619411) (lf 6107619411)) (lf 25233784920)) (node (node (lf 14026940559) (lf 126450683084805) (lf 14026940559) (lf 14026940559)) (node (lf 94905178124557991190806554) (lf 1135024762163822678) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 977398781112287384) (lf 7969840199041750106134) (lf 977398781112287384) (lf 977398781112287384)) (lf 3326223)) (node (node (lf 102815008776339) (lf 927843783054671900) (lf 102815008776339) (lf 102815008776339)) (node (lf 13624713411) (lf 1022413882771505178) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 855780692532379696) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162439)) (node (node (lf 1035923583015338118) (lf 116558836531284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167996995) (lf 124807723860036) (lf 5167996995) (lf 5167996995)) (node (lf 8523735143) (lf 140750776680518) (lf 8523735143) (lf 8523735143)) (lf 3506547)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 95663551791148) (lf 3154485291) (lf 3154485291)) (node (lf 15906513101) (lf 17181728862) (lf 15906513101) (lf 15906513101)) (lf 958547)) (node (node (lf 11476787339) (lf 125353251864620) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 918836585008037946) (lf 12148170899) (lf 12148170899)) (node (lf 14564368581) (lf 140749837549582) (lf 14564368581) (lf 14564368581)) (lf 16980549821)) (node (node (lf 7748434236364146507923) (lf 117658348077084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860061) (lf 1022408384273760268) (lf 68723570860061) (lf 68723570860061)) (node (lf 52232909938767) (lf 8560181047596826542106) (lf 52232909938767) (lf 52232909938767)) (lf 3178789)) (node (node (lf 855771350710796430) (lf 1135020364117164060) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630279) (lf 1022424878693253158) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 1044938479991849020) (lf 909421) (lf 909421)) (lf 3490135))) (node (node (node (lf 565253) (lf 98965106622492) (lf 565253) (lf 565253)) (node (lf 59926403915789) (lf 116554273030188) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858267791) (lf 1153002877862707212) (lf 114912858267791) (lf 114912858267791)) (lf 2056371)) (node (node (lf 1171471) (lf 1135009369605242938) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 1035940071327137868) (lf 103916265447573) (lf 103916265447573)) (node (lf 12617996333166656897094) (lf 1153012774004375572) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 17249059068)) (node (node (lf 87421443301523) (lf 125351036813340) (lf 87421443301523) (lf 87421443301523)) (node (lf 16912982196) (lf 1022413881966198798) (lf 16912982196) (lf 16912982196)) (node (lf 1859779) (lf 1153035864822644772) (lf 1859779) (lf 1859779)) (lf 3375413)) (node (node (lf 11476983971) (lf 126450683035676) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 140749300523056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958115) (lf 140753059119208) (lf 1958115) (lf 1958115)) (lf 3375457))) (node (node (node (lf 335889) (lf 125351036682247) (lf 335889) (lf 335889)) (node (lf 105015240155279) (lf 837765194645454894) (lf 105015240155279) (lf 105015240155279)) (node (lf 6510223433) (lf 846777894411141132) (lf 6510223433) (lf 6510223433)) (lf 16980549845)) (node (node (lf 1187857) (lf 1135023663256404052) (lf 1187857) (lf 1187857)) (node (lf 170428463464470) (lf 963886874932985940) (lf 170428463464470) (lf 170428463464470)) (node (lf 53332287348821) (lf 1153040261795479572) (lf 53332287348821) (lf 53332287348821)) (lf 3260681)) (node (node (lf 10268893333) (lf 837768490630152220) (lf 10268893333) (lf 10268893333)) (node (lf 139650796044462) (lf 1044959918052671508) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892455) (lf 101166881685552) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 1026919682362613892) (lf 927837191353778222) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14027399367) (lf 936852083230507068) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 140750239809598) (lf 7315693613) (lf 7315693613)) (lf 3506539))) (node (node (node (lf 1646737) (lf 10604306522) (lf 1646737) (lf 1646737)) (node (lf 401455) (lf 1144009971320225838) (lf 401455) (lf 401455)) (node (lf 14430150867) (lf 1153035863212032012) (lf 14430150867) (lf 14430150867)) (lf 1007707)) (node (node (lf 936845489248256140) (lf 139646903238752) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 103916399648923) (lf 126450683084890) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696389844703002650) (lf 1153035863883120662) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3277077)) (node (node (lf 102265185853586) (lf 102261024309276) (lf 102265185853586) (lf 102265185853586)) (node (lf 14161633475) (lf 1022424877887946778) (lf 14161633475) (lf 14161633475)) (node (lf 7047274597) (lf 7674737344151785357360) (lf 7047274597) (lf 7047274597)) (lf 3342663)) (node (node (lf 7046766631) (lf 117658348159062) (lf 7046766631) (lf 7046766631)) (node (lf 6107521035) (lf 1022431477910601798) (lf 6107521035) (lf 6107521035)) (node (lf 8523735087) (lf 140751447769168) (lf 8523735087) (lf 8523735087)) (lf 3408249))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 286725) (lf 286725)) (node (lf 11879653543) (lf 139648580960346) (lf 11879653543) (lf 11879653543)) (node (lf 13893197963) (lf 114355853836368) (lf 13893197963) (lf 13893197963)) (lf 17114718415)) (node (node (lf 1138699) (lf 138549069389948) (lf 1138699) (lf 1138699)) (node (lf 11879694504) (lf 927840485727911988) (lf 11879694504) (lf 11879694504)) (node (lf 1744981) (lf 6124994650483552600078) (lf 1744981) (lf 1744981)) (lf 2072701)) (node (node (lf 3422740499) (lf 1144039658604183652) (lf 3422740499) (lf 3422740499)) (node (lf 9224227824150620029082) (lf 1135032458745249888) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1736908) (lf 828759098794573850) (lf 1736908) (lf 1736908)) (lf 3227927)) (node (node (lf 1946378253) (lf 927853678659469340) (lf 1946378253) (lf 1946378253)) (node (lf 97926090784102505085681668) (lf 140752723329050) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 860261) (lf 1153035865627951152) (lf 860261) (lf 860261)) (lf 3440975))) (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 3959775267) (lf 918833285130780716) (lf 3959775267) (lf 3959775267)) (node (lf 8707800064226900869260) (lf 7674485122781442850828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023669)) (node (node (lf 1155085) (lf 95666437881902) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 102261024571450) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771093) (lf 1153040261392826382) (lf 134704738771093) (lf 134704738771093)) (lf 1720444884832075838)) (node (node (lf 83418980732527781374738436) (lf 138549069316124) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8389107757) (lf 1022421578413490188) (lf 8389107757) (lf 8389107757)) (node (lf 53332690018385) (lf 140747823890458) (lf 53332690018385) (lf 53332690018385)) (lf 3211559)) (node (node (lf 855771350710796430) (lf 1026937269984591900) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98531217785703672605851654) (lf 124806919225392) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909387) (lf 1044939579503476798) (lf 909387) (lf 909387)) (lf 3293529))) (node (node (node (lf 1105927) (lf 113258757996572) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 6443188268) (lf 26941189316623) (lf 26941189316623)) (node (lf 936862535504150670) (lf 6936669403027247153164) (lf 936862535504150670) (lf 936862535504150670)) (lf 2007157)) (node (node (lf 96217938927759) (lf 1026932874152804428) (lf 96217938927759) (lf 96217938927759)) (node (lf 6936804533563976614036) (lf 963883575995449422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 855785094202769428) (lf 135804250415303) (lf 135804250415303)) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 837765192095219740) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516143) (lf 1022431474152505358) (lf 516143) (lf 516143)) (node (lf 107598678076773038304280612) (lf 1044936279760633894) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408183)) (node (node (lf 55528357437477) (lf 138546787385372) (lf 55528357437477) (lf 55528357437477)) (node (lf 4899528773) (lf 124807858815046) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 7969930291925018607676) (lf 1859755) (lf 1859755)) (lf 3375461))) (node (node (node (lf 79791760605869320014184452) (lf 139646432673797) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015105872015) (lf 7896134300734210031662) (lf 105015105872015) (lf 105015105872015)) (node (lf 941365585509941392) (lf 7010609501709550452748) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114783975)) (node (node (lf 3288473613) (lf 1026938371710943318) (lf 3288473613) (lf 3288473613)) (node (lf 12416516248) (lf 1135023662652194900) (lf 12416516248) (lf 12416516248)) (node (lf 6510288921) (lf 7305658333195195957270) (lf 6510288921) (lf 6510288921)) (lf 3244301)) (node (node (lf 14564139161) (lf 98962086723612) (lf 14564139161) (lf 14564139161)) (node (lf 516145) (lf 1022424877619511318) (lf 516145) (lf 516145)) (node (lf 135805324288199) (lf 7674692308155511570480) (lf 135805324288199) (lf 135805324288199)) (lf 3424579)) (node (node (lf 6912598055) (lf 927853684028194892) (lf 6912598055) (lf 6912598055)) (node (lf 15638012101) (lf 1044938474623098940) (lf 15638012101) (lf 15638012101)) (node (lf 15906676941) (lf 1153035866970128452) (lf 15906676941) (lf 15906676941)) (lf 3457393)))) (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 12416524453) (lf 1035953269224816740) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386436) (lf 140752723771472) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7047094321)) (node (node (lf 1812062219) (lf 95666437472300) (lf 1812062219) (lf 1812062219)) (node (lf 1466419) (lf 9371909858729212428340) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 7305658328797149446158) (lf 64327403610133) (lf 64327403610133)) (lf 1711436586065690684)) (node (node (lf 12013707411) (lf 10603560988) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 9371981942711529554020) (lf 1548349) (lf 1548349)) (node (lf 16913170636) (lf 846777895350665242) (lf 16913170636) (lf 16913170636)) (lf 3244315)) (node (node (lf 1946329101) (lf 112156629106716) (lf 1946329101) (lf 1946329101)) (node (lf 125907840311491) (lf 846766896543399972) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608659625) (lf 140749300285488) (lf 128108608659625) (lf 128108608659625)) (lf 3244369))) (node (node (node (lf 1335443) (lf 10604306460) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 927843783054671916) (lf 12550758539) (lf 12550758539)) (node (lf 52232238784527) (lf 828743704692031500) (lf 52232238784527) (lf 52232238784527)) (lf 2007219)) (node (node (lf 81000833945388945089052676) (lf 1144009971790233646) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11363716796102272647188) (lf 1144016568389992506) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1761367) (lf 1153003977911222292) (lf 1761367) (lf 1761367)) (lf 141304358887615)) (node (node (lf 810731505810817156) (lf 102258474057756) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723570810909) (lf 1022435872064864268) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585320401457315920) (lf 8560081973902582349860) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375405)) (node (node (lf 794641) (lf 117654187327516) (lf 794641) (lf 794641)) (node (lf 113812943986883) (lf 1130506872374657072) (lf 113812943986883) (lf 113812943986883)) (node (lf 614443) (lf 114361558089808) (lf 614443) (lf 614443)) (lf 3440987))) (node (node (node (lf 581639) (lf 8926216220) (lf 581639) (lf 581639)) (node (lf 91277957880799342247591950) (lf 125351037239340) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071970524325265550) (lf 1153006176397639692) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 958517)) (node (node (lf 113810124955787) (lf 113258623877198) (lf 113810124955787) (lf 113810124955787)) (node (lf 9002857884217955877012) (lf 113256140849230) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 7674692292762348781588) (lf 135804116066455) (lf 135804116066455)) (lf 3416479)) (node (node (lf 1253401) (lf 963865983540641820) (lf 1253401) (lf 1253401)) (node (lf 69823216705583) (lf 1022420479438716948) (lf 69823216705583) (lf 69823216705583)) (node (lf 134705812644005) (lf 140748629196838) (lf 134705812644005) (lf 134705812644005)) (lf 3391803)) (node (node (lf 88255274378863047984037892) (lf 1135033558256893980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 127558584041576) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 1153040264479834172) (lf 1941613) (lf 1941613)) (lf 3359079))) (node (node (node (lf 1646727) (lf 95668115922990) (lf 1646727) (lf 1646727)) (node (lf 8781442908838841073806) (lf 954858784957300782) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 8560136003903971360780) (lf 1728595) (lf 1728595)) (lf 206715971502168)) (node (node (lf 5436219409) (lf 138547391594586) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550665754) (lf 1144031961552732246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311374647496) (lf 7231916392896497319958) (lf 119311374647496) (lf 119311374647496)) (lf 3244303)) (node (node (lf 50031738707979) (lf 1135006070465789980) (lf 50031738707979) (lf 50031738707979)) (node (lf 4765294659) (lf 1044959918186889238) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 1153024870511509552) (lf 135805189808295) (lf 135805189808295)) (lf 3260741)) (node (node (lf 8486285992611741450374) (lf 113260301598798) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8560262142083443769540) (lf 1022425980218163268) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1040495) (lf 8560226107782356140102) (lf 1040495) (lf 1040495)) (lf 3391859)))) (node (node (node (node (lf 548899) (lf 3506557) (lf 548899) (lf 548899)) (node (lf 15637881001) (lf 927837185984806956) (lf 15637881001) (lf 15637881001)) (node (lf 14027432133) (lf 140752723837016) (lf 14027432133) (lf 14027432133)) (lf 1657385142991847472)) (node (node (lf 11476770955) (lf 112159112134700) (lf 11476770955) (lf 11476770955)) (node (lf 483379) (lf 1135006070466150452) (lf 483379) (lf 483379)) (node (lf 14564368595) (lf 7674638246268285353998) (lf 14564368595) (lf 14564368595)) (lf 17249050861)) (node (node (lf 14161207443) (lf 112160789856284) (lf 14161207443) (lf 14161207443)) (node (lf 8389107771) (lf 1022399588180606988) (lf 8389107771) (lf 8389107771)) (node (lf 53332690001999) (lf 7969840201240773361690) (lf 53332690001999) (lf 53332690001999)) (lf 3244321)) (node (node (lf 105014032031895) (lf 113255738097692) (lf 105014032031895) (lf 105014032031895)) (node (lf 8412634141899923931268) (lf 140752723410980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1049465172316979368) (lf 936852088934760508) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424597))) (node (node (node (lf 106501) (lf 95666437472284) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 112156629106732) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300615) (lf 7674512144379207122956) (lf 114912858300615) (lf 114912858300615)) (lf 2023603)) (node (node (lf 918813498284261508) (lf 954865384510095418) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996995749) (lf 963882476886474828) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775720983) (lf 1153006176934510612) (lf 52232775720983) (lf 52232775720983)) (lf 1153061709118554302)) (node (node (lf 954862087250813060) (lf 117653515894812) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 138551150198964) (lf 140754333827084) (lf 138551150198964) (lf 138551150198964)) (node (lf 811043) (lf 1044936279626416164) (lf 811043) (lf 811043)) (lf 3359023)) (node (node (lf 11208532131) (lf 1144031961552699420) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 1044959919931719728) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056429) (lf 140751985377368) (lf 2056429) (lf 2056429)) (lf 3162463))) (node (node (node (lf 1630343) (lf 9060483100) (lf 1630343) (lf 1630343)) (node (lf 97318524510351) (lf 810743596881182766) (lf 97318524510351) (lf 97318524510351)) (node (lf 6510223439) (lf 7674638245168773726220) (lf 6510223439) (lf 6510223439)) (lf 7852564533)) (node (node (lf 7600770206283894702214) (lf 1135020364721520718) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3422871575) (lf 1035941170838765646) (lf 3422871575) (lf 3422871575)) (node (lf 1108004270018969750) (lf 1153029266679037972) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3178761)) (node (node (lf 204821) (lf 1035923578652311580) (lf 204821) (lf 204821)) (node (lf 140200551866527) (lf 1022431474555158548) (lf 140200551866527) (lf 140200551866527)) (node (lf 8707908163813707907236) (lf 891813893100847152) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3522875)) (node (node (lf 1026913085091496068) (lf 116558836432940) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047094345) (lf 882808887701962812) (lf 7047094345) (lf 7047094345)) (node (lf 892973) (lf 936853182406590526) (lf 892973) (lf 892973)) (lf 3359083))) (node (node (node (lf 1646725) (lf 113260301967438) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 95663954804782) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 1153030365653811212) (lf 5839151171) (lf 5839151171)) (lf 206715971502168)) (node (node (lf 11879456909) (lf 126452763508832) (lf 11879456909) (lf 11879456909)) (node (lf 105016045559987) (lf 1144031961552781398) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311374549144) (lf 1153024868766679062) (lf 119311374549144) (lf 119311374549144)) (lf 3178773)) (node (node (lf 102815008776331) (lf 954865381221548060) (lf 102815008776331) (lf 102815008776331)) (node (lf 14161584323) (lf 124806919045146) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 1153025970023153712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211591)) (node (node (lf 1384489) (lf 1026937273877037140) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 1044959921273897028) (lf 6107537483) (lf 6107537483)) (node (lf 7449927759) (lf 1153049061244076102) (lf 7449927759) (lf 7449927759)) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 3408255) (lf 1335429) (lf 1335429)) (node (lf 3959791659) (lf 95663954444332) (lf 3959791659) (lf 3959791659)) (node (lf 14027432077) (lf 17181925470) (lf 14027432077) (lf 14027432077)) (lf 958515)) (node (node (lf 13624270987) (lf 138547391594540) (lf 13624270987) (lf 13624270987)) (node (lf 12550824099) (lf 927843784262795322) (lf 12550824099) (lf 12550824099)) (node (lf 16443449557) (lf 1153024868229808142) (lf 16443449557) (lf 16443449557)) (lf 16980484285)) (node (node (lf 1220629) (lf 10603937820) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 1022413881831981068) (lf 4094074925) (lf 4094074925)) (node (lf 69825364451415) (lf 1153030366593335322) (lf 69825364451415) (lf 69825364451415)) (lf 3195173)) (node (node (lf 87421510402190) (lf 1144027563506122780) (lf 87421510402190) (lf 87421510402190)) (node (lf 47834058006599) (lf 1022425978204897318) (lf 47834058006599) (lf 47834058006599)) (node (lf 893027) (lf 140750106329148) (lf 893027) (lf 893027)) (lf 3178841))) (node (node (node (lf 1155205) (lf 102258473926661) (lf 1155205) (lf 1155205)) (node (lf 90673421238059478307651620) (lf 116554675683372) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131405666967695) (lf 6493929530858903093260) (lf 131405666967695) (lf 131405666967695)) (lf 1859795)) (node (node (lf 9961448974183116652550) (lf 1144016568860000314) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973625493) (lf 1135019264605683788) (lf 101716973625493) (lf 101716973625493)) (node (lf 12617996333166656897046) (lf 828759098391920660) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 17249059068)) (node (node (lf 118207768879251) (lf 126450682658844) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 846754801915494414) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 140748494979108) (lf 1859747) (lf 1859747)) (lf 3424565)) (node (node (lf 12013854883) (lf 138546787336220) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 140754334122032) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056431) (lf 7969849227131725791292) (lf 2056431) (lf 2056431)) (lf 3408225))) (node (node (node (lf 598033) (lf 126450682527749) (lf 598033) (lf 598033)) (node (lf 131404458762415) (lf 8412553062806469427246) (lf 131404458762415) (lf 131404458762415)) (node (lf 101553310987325458780586000) (lf 855785093665898508) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16980549813)) (node (node (lf 1140973581) (lf 1144030862511161428) (lf 1140973581) (lf 1140973581)) (node (lf 101716906541208) (lf 8412679184486756958292) (lf 101716906541208) (lf 101716906541208)) (node (lf 5973401685) (lf 140747421237268) (lf 5973401685) (lf 5973401685)) (lf 3293449)) (node (node (lf 12416393367) (lf 918833285130780700) (lf 12416393367) (lf 12416393367)) (node (lf 139650796044446) (lf 140752723279892) (lf 139650796044446) (lf 139650796044446)) (node (lf 57731273252903) (lf 1044936280431722544) (lf 57731273252903) (lf 57731273252903)) (lf 3440961)) (node (node (lf 1368103) (lf 95668115603502) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 1022431477239513148) (lf 14564270279) (lf 14564270279)) (node (lf 8389501005) (lf 7674737355146901635140) (lf 8389501005) (lf 8389501005)) (lf 3285391))) (node (node (node (lf 1384601) (lf 10604290144) (lf 1384601) (lf 1384601)) (node (lf 401453) (lf 8486529190285791756334) (lf 401453) (lf 401453)) (node (lf 14295916739) (lf 1153040261258608652) (lf 14295916739) (lf 14295916739)) (lf 1007675)) (node (node (lf 1204243) (lf 139647037456480) (lf 1204243) (lf 1204243)) (node (lf 103916399583387) (lf 138546787385434) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696389844702937114) (lf 1153040261929697302) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3293461)) (node (node (lf 102265185853578) (lf 1026922976333217820) (lf 102265185853578) (lf 102265185853578)) (node (lf 8338874188302428700867) (lf 1022425977399590938) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 860263) (lf 8560181059691454447664) (lf 860263) (lf 860263)) (lf 3391821)) (node (node (lf 3288670245) (lf 1035945572643422294) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 1022435875957178438) (lf 13893214411) (lf 13893214411)) (node (lf 7449731119) (lf 1153049061915164752) (lf 7449731119) (lf 7449731119)) (lf 3424633))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 12416524455) (lf 126454441230432) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 124808529166416) (lf 1679437) (lf 1679437)) (lf 17114718383)) (node (node (lf 1006739467) (lf 138549069406332) (lf 1006739467) (lf 1006739467)) (node (lf 11879694480) (lf 954862083492184116) (lf 11879694480) (lf 11879694480)) (node (lf 48933972369429) (lf 1153003977508569102) (lf 48933972369429) (lf 48933972369429)) (lf 1711436586065756268)) (node (node (lf 5570224147) (lf 1144039658738401380) (lf 5570224147) (lf 5570224147)) (node (lf 9224227824150619963546) (lf 1144039658134208608) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2064596) (lf 6936768489915630878746) (lf 2064596) (lf 2064596)) (lf 3277079)) (node (node (lf 4093878299) (lf 954875276826345500) (lf 4093878299) (lf 4093878299)) (node (lf 97926681079912863791333380) (lf 1022408385884373028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258153) (lf 972874282844225584) (lf 7047258153) (lf 7047258153)) (lf 3457359))) (node (node (node (lf 1204363) (lf 125353386082309) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 927840484519739436) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 1152999579327774732) (lf 1695823) (lf 1695823)) (lf 2056437)) (node (node (lf 24740957921293) (lf 1026916381478387758) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538661720085) (lf 1026922976333529146) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295802005) (lf 140747018584078) (lf 14295802005) (lf 14295802005)) (lf 1720444884831944766)) (node (node (lf 83418980840614172431630340) (lf 139648580960284) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8389107741) (lf 1022424876948422668) (lf 8389107741) (lf 8389107741)) (node (lf 6510338137) (lf 1153049058291286042) (lf 6510338137) (lf 6510338137)) (lf 3227943)) (node (node (lf 237593) (lf 1035944469373550620) (lf 237593) (lf 237593)) (node (lf 98531217821732469624815622) (lf 846773493613166640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909355) (lf 140750240546878) (lf 909355) (lf 909355)) (lf 3342681))) (node (node (node (lf 122887) (lf 116553869918215) (lf 122887) (lf 122887)) (node (lf 34637904994319) (lf 126450683035692) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781587041621250719886) (lf 7674539165976971395084) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1024117)) (node (node (lf 113810124972175) (lf 1135019265209892940) (lf 113810124972175) (lf 113810124972175)) (node (lf 9002857885867424759972) (lf 963883576398102606) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 1044936278552674324) (lf 119311441649815) (lf 119311441649815)) (lf 3195139)) (node (node (lf 963853893275631750) (lf 918829986595848220) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1040447) (lf 1022401787740766228) (lf 1040447) (lf 1040447)) (node (lf 130307766132933) (lf 7969840207837843128358) (lf 130307766132933) (lf 130307766132933)) (lf 3424567)) (node (node (lf 55528894308389) (lf 139646433230876) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416071) (lf 124808529903696) (lf 5436416071) (lf 5436416071)) (node (lf 2056395) (lf 936852082894962748) (lf 2056395) (lf 2056395)) (lf 3391845))) (node (node (node (lf 1187975) (lf 139646903238684) (lf 1187975) (lf 1187975)) (node (lf 131404458745999) (lf 927837186790375470) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912791199888) (lf 7674692288364302270476) (lf 114912791199888) (lf 114912791199888)) (lf 17114783959)) (node (node (lf 5435957261) (lf 1135024762768031830) (lf 5435957261) (lf 5435957261)) (node (lf 101716906541208) (lf 1144030862041153620) (lf 101716906541208) (lf 101716906541208)) (node (lf 103971162662587912732344344) (lf 8560036930209727168534) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3260685)) (node (node (lf 1269787) (lf 98962489376796) (lf 1269787) (lf 1269787)) (node (lf 499761) (lf 1022425977131155478) (lf 499761) (lf 499761)) (node (lf 135805324288167) (lf 7969840213335401267248) (lf 135805324288167) (lf 135805324288167)) (lf 3178821)) (node (node (lf 88859811084653856798556166) (lf 112160790020172) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564335817) (lf 1044959920737026108) (lf 14564335817) (lf 14564335817)) (node (lf 16980484301) (lf 1153040265016705092) (lf 16980484301) (lf 16980484301)) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 3416479) (lf 548875) (lf 548875)) (node (lf 15637749925) (lf 1144040759793533030) (lf 15637749925) (lf 15637749925)) (node (lf 14027432139) (lf 140754334384208) (lf 14027432139) (lf 14027432139)) (lf 1657385143260479568)) (node (node (lf 2885902347) (lf 95666571690028) (lf 2885902347) (lf 2885902347)) (node (lf 434227) (lf 98962489688116) (lf 434227) (lf 434227)) (node (lf 12544308436063486623812) (lf 8560036925811680657422) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 14020088513050675347516)) (node (node (lf 14161191059) (lf 95668115193884) (lf 14161191059) (lf 14161191059)) (node (lf 4094124085) (lf 138001326563388) (lf 4094124085) (lf 4094124085)) (node (lf 53332690034775) (lf 855785094605422618) (lf 53332690034775) (lf 53332690034775)) (lf 3277083)) (node (node (lf 4093878293) (lf 1144026463994478620) (lf 4093878293) (lf 4093878293)) (node (lf 125908377182403) (lf 1022420480512458788) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108541542600) (lf 1153049059767681072) (lf 128108541542600) (lf 128108541542600)) (lf 3260753))) (node (node (node (lf 1597587) (lf 2953019397) (lf 1597587) (lf 1597587)) (node (lf 837765199679471754) (lf 102261024309292) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 52232104501263) (lf 6936642381429482881036) (lf 52232104501263) (lf 52232104501263)) (lf 2056439)) (node (node (lf 81000834017446539126980612) (lf 1026919680013271092) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916265447603) (lf 8412643151291691417676) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232775721043) (lf 6493947549655459119124) (lf 52232775721043) (lf 52232775721043)) (lf 1153061709118619886)) (node (node (lf 954846693886673028) (lf 112155286667292) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 68723570745373) (lf 124803965763596) (lf 68723570745373) (lf 68723570745373)) (node (lf 827491) (lf 1153018272636338212) (lf 827491) (lf 827491)) (lf 3440941)) (node (node (lf 1297089471120080912) (lf 1026938369496236060) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 118211393167559) (lf 1022424879364341808) (lf 118211393167559) (lf 118211393167559)) (node (lf 109412288176133264657432618) (lf 140751448506448) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473755))) (node (node (node (lf 1171591) (lf 9060433948) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122169870) (lf 126450683084844) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 1153011673955860492) (lf 1712209) (lf 1712209)) (lf 8389566565)) (node (node (lf 113811198697611) (lf 113258623926350) (lf 113811198697611) (lf 113811198697611)) (node (lf 9002857885867424645268) (lf 1035941170838716494) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270019068102) (lf 846758100114833428) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3514795)) (node (node (lf 1677910037) (lf 95663551791132) (lf 1677910037) (lf 1677910037)) (node (lf 8523341871) (lf 1022424877485293588) (lf 8523341871) (lf 8523341871)) (node (lf 128108474179749) (lf 846777896827060272) (lf 128108474179749) (lf 128108474179749)) (lf 3440955)) (node (node (lf 88255274414891845003001860) (lf 1144040757645852700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 17181376611) (lf 5973286981) (lf 5973286981)) (node (lf 893029) (lf 140750105591868) (lf 893029) (lf 893029)) (lf 3408231))) (node (node (node (lf 1187973) (lf 102265185673274) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651726) (lf 963865983809404974) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 1153024868095590412) (lf 5839167571) (lf 5839167571)) (lf 25233883240)) (node (node (lf 9731956877) (lf 125351037239301) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550600218) (lf 1026938369496318038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 977398781112287384) (lf 1153018271696814102) (lf 977398781112287384) (lf 977398781112287384)) (lf 3260687)) (node (node (lf 10404224881745549475850) (lf 1144013269854748700) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 97322144410151951708749891) (lf 140752723296278) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9076870068535266394310) (lf 7674701315354766327856) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293509)) (node (node (lf 1035920284480454790) (lf 113260301647950) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 1022431477776384068) (lf 1663051) (lf 1663051)) (node (lf 909391) (lf 1153035867104346182) (lf 909391) (lf 909391)) (lf 3424627)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8560118009301034123428) (lf 954858784151683116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306155323589) (lf 127558583386206) (lf 130306155323589) (lf 130306155323589)) (lf 1657384043480219696)) (node (node (lf 13624254603) (lf 8926265388) (lf 13624254603) (lf 13624254603)) (node (lf 12550840499) (lf 1144013269855109172) (lf 12550840499) (lf 12550840499)) (node (lf 14295916693) (lf 1153018271159943182) (lf 14295916693) (lf 14295916693)) (lf 141304224653501)) (node (node (lf 12013756563) (lf 113260301500444) (lf 12013756563) (lf 12013756563)) (node (lf 33539064504365) (lf 1022401787203895308) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701911) (lf 1153024869035114522) (lf 69825498701911) (lf 69825498701911)) (lf 3277089)) (node (node (lf 105014032031887) (lf 113256140750876) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670170696942895236) (lf 124806919143462) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108541313192) (lf 972880885953790012) (lf 128108541313192) (lf 128108541313192)) (lf 3490133))) (node (node (node (lf 172037) (lf 95666571690012) (lf 172037) (lf 172037)) (node (lf 33538393350157) (lf 113256140750892) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858300559) (lf 666609716973174796) (lf 114912858300559) (lf 114912858300559)) (lf 2056419)) (node (node (lf 112159649513604) (lf 102263507648570) (lf 112159649513604) (lf 112159649513604)) (node (lf 99517816152213) (lf 112156629221452) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 828752501322055700) (lf 48934106488855) (lf 48934106488855)) (lf 1148555360443678910)) (node (node (lf 1237015) (lf 6040158236) (lf 1237015) (lf 1237015)) (node (lf 138551150198964) (lf 1022398488803180558) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876195) (lf 140749837729828) (lf 1876195) (lf 1876195)) (lf 3440943)) (node (node (lf 11476967587) (lf 6443188252) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 140749300326448) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941707) (lf 127555697705054) (lf 1941707) (lf 1941707)) (lf 3244383))) (node (node (node (lf 139271) (lf 125351036682245) (lf 139271) (lf 139271)) (node (lf 105015240155303) (lf 7600896323561772761134) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436448841) (lf 8560081960708442816524) (lf 5436448841) (lf 5436448841)) (lf 7852433461)) (node (node (lf 7600842263877932630150) (lf 116557293027412) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4228177943) (lf 1135020364117311566) (lf 4228177943) (lf 4228177943)) (node (lf 1108003719927611542) (lf 1153030366190682132) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211529)) (node (node (lf 5972893717) (lf 1135002771930857500) (lf 5972893717) (lf 5972893717)) (node (lf 140200551768223) (lf 1022435872601735188) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003056068993060733092) (lf 936849889374634032) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3350935)) (node (node (lf 8412526037914533249156) (lf 10603986988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047159881) (lf 1022424880169648188) (lf 7047159881) (lf 7047159881)) (node (lf 8389501029) (lf 1153035866567475262) (lf 8389501029) (lf 8389501029)) (lf 3391851))) (node (node (node (lf 1253521) (lf 116558836834388) (lf 1253521) (lf 1253521)) (node (lf 3288719405) (lf 1035923578652721198) (lf 3288719405) (lf 3288719405)) (node (lf 6107586627) (lf 936825694615896076) (lf 6107586627) (lf 6107586627)) (lf 1024123)) (node (node (lf 14026940557) (lf 126452897726560) (lf 14026940557) (lf 14026940557)) (node (lf 105016045559979) (lf 9371972927815693402198) (lf 105016045559979) (lf 105016045559979)) (node (lf 119311240331416) (lf 1153029266813255702) (lf 119311240331416) (lf 119311240331416)) (lf 3195157)) (node (node (lf 837756402512576650) (lf 963872580610506780) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13624729795) (lf 846761398985261082) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 8560172052492199690288) (lf 1908841) (lf 1908841)) (lf 3227975)) (node (node (lf 2751782949) (lf 1035944473131794516) (lf 2751782949) (lf 2751782949)) (node (lf 6107553867) (lf 140752723673156) (lf 6107553867) (lf 6107553867)) (node (lf 7449927727) (lf 972891875030270032) (lf 7449927727) (lf 7449927727)) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 3154468899) (lf 1135002771930857516) (lf 3154468899) (lf 3154468899)) (node (lf 130306155323533) (lf 140753059471464) (lf 130306155323533) (lf 130306155323533)) (lf 811091)) (node (node (lf 11476885643) (lf 810743599364210734) (lf 11476885643) (lf 11476885643)) (node (lf 12550824083) (lf 954865382027067450) (lf 12550824083) (lf 12550824083)) (node (lf 14564368533) (lf 1153029266276384782) (lf 14564368533) (lf 14564368533)) (lf 9445872513900345131196)) (node (node (lf 46731190542357) (lf 10603986972) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074909) (lf 124806918930444) (lf 4094074909) (lf 4094074909)) (node (lf 69825364451407) (lf 936833391197290522) (lf 69825364451407) (lf 69825364451407)) (lf 3227941)) (node (node (lf 104464276209814) (lf 963886874261880860) (lf 104464276209814) (lf 104464276209814)) (node (lf 56630151012419) (lf 1022431475763118118) (lf 56630151012419) (lf 56630151012419)) (node (lf 893003) (lf 936853188446388286) (lf 893003) (lf 893003)) (lf 3211609))) (node (node (node (lf 1220741) (lf 102263507337244) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 117653784674348) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 113813078204559) (lf 1153003977374351372) (lf 113813078204559) (lf 113813078204559)) (lf 1859763)) (node (node (lf 9961593089371192508422) (lf 927853682350473292) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702591025317) (lf 1144026463994642508) (lf 134702591025317) (lf 134702591025317)) (node (lf 12617969311018801217558) (lf 6936768486617095995412) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 17249059068)) (node (node (lf 118208171548823) (lf 138546786959388) (lf 118208171548823) (lf 118208171548823)) (node (lf 516155) (lf 1022420479036063758) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 828759099599880230) (lf 1876069) (lf 1876069)) (lf 3473717)) (node (node (lf 12013887651) (lf 139646433181724) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489772093574) (lf 103366441852988) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958091) (lf 1153025970828460092) (lf 1958091) (lf 1958091)) (lf 3473761))) (node (node (node (lf 335897) (lf 126452763508764) (lf 335897) (lf 335897)) (node (lf 131403519221903) (lf 9371783754641110941742) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858317001) (lf 891813890684928012) (lf 114912858317001) (lf 114912858317001)) (lf 16443547861)) (node (node (lf 139279) (lf 117654187327493) (lf 139279) (lf 139279)) (node (lf 12416614568) (lf 116554675732564) (lf 12416614568) (lf 12416614568)) (node (lf 6510288983) (lf 1153049057888632852) (lf 6510288983) (lf 6510288983)) (lf 3326217)) (node (node (lf 14563877015) (lf 927840484519739420) (lf 14563877015) (lf 14563877015)) (node (lf 139650795946142) (lf 140754333892628) (lf 139650795946142) (lf 139650795946142)) (node (lf 13208364209916567371846) (lf 140749837828144) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3473729)) (node (node (lf 3154452519) (lf 98966650486836) (lf 3154452519) (lf 3154452519)) (node (lf 15638012103) (lf 972880880249536572) (lf 15638012103) (lf 15638012103)) (node (lf 8389500973) (lf 8560181070686570725444) (lf 8389500973) (lf 8389500973)) (lf 3375473))) (node (node (node (lf 1646745) (lf 10603986951) (lf 1646745) (lf 1646745)) (node (lf 401449) (lf 837768493180338228) (lf 401449) (lf 401449)) (node (lf 14295916691) (lf 140746884366348) (lf 14295916691) (lf 14295916691)) (lf 2072827)) (node (node (lf 1543675923) (lf 1035953267547095140) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276699) (lf 139646433230938) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696388194831515674) (lf 140747555454998) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326229)) (node (node (lf 102264984453258) (lf 1035930175722176540) (lf 102264984453258) (lf 102264984453258)) (node (lf 1613893) (lf 1022431474957811738) (lf 1613893) (lf 1613893)) (node (lf 7047274569) (lf 1153030368069730352) (lf 7047274569) (lf 7047274569)) (lf 3440973)) (node (node (lf 7046766629) (lf 1144031963700510806) (lf 7046766629) (lf 7046766629)) (node (lf 13758980291) (lf 1044959921408114758) (lf 13758980291) (lf 13758980291)) (node (lf 17114718439) (lf 140751984640088) (lf 17114718439) (lf 17114718439)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p30165 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17dc79d480d9dae203279dc1e50ac1206633b88188e6f1cdc12546898cee1a223a3c74f0ffe1d1c16d4f398e7e1cc63f387309e6f0fdc7064f3584423b82345c6770d1538661108e189ce711cc28e84fa90331a2473988188f0f1f9c3c34c458a3a1a8a3a5c183031a3112347c68f0e953cce40b86d106d13ad633b8eb50d11130626086428f9707243e54f319cf63cb23e5c5db0a5e195418e828f0a8a0aa43e587e70e7d3cbe10e83111dc13cb614782d88ec31d8431187630fe91cd640d8734974307dc5d04f1b80ca3c6c0584f2b9a6e15046d44f299c621d623d4c7a910361eec29647d18fa21ffc3c246e98fce1f2a05fc047100e1ba405f4f27808e02fa792c5f30abd1b663fb86d900c91c663c881af0eae1c623e4c7c90ffe2042791c15d01053c8626381a29e3f1e74380c8070e013c763e987ae8fdb203c3f686229e1306bc78487048def202437b4f1b9e0a1b5a576c0ff02712b2e576850f0a22144c5654aed95da2b6428d8af495db147428f8ac68a432b342908ae895a32bb428a8ad0958b145c28c8ac49e33057c0a14f17961639ae57e851d15e51b8e73586e29e2b0b6c40f8f138ffe1d1a515c31f064628aa3f7c7ff0fde188a3d0c7f70f413c463888f0f900e1ba2786c1af1e171e84784c7f70e293c1e3e987509e0b20243714f038dc620243814f0180921c0c09c4aeb8a262baa77fc065039a1c7436b46db80ca1b6c3d14efd8f421fdc3c64efb809e09ca38fc7f70e3d241e482890701053be607980829c1338241b4417d82ca020a0bdc17d004e05ea77bce0d0ca2167c3434ef585de1d542804ef383fa072a778c07f08d13bbe2ef83250d193bb614f829d07fd3abe34086071d5d1d563aa87630f653bae34086650bfe1ac2353c67d06961a9a716ce2d0f511e663ff87989dd303e40414ee78ec61d5273dc7490fa71f9c3e945af8b5e39ec3a84e778cfa0d2c73b4ee5868e3a4240cc8191d1d3b8e718880a9dc319f419f8e769dbf11cc28784f89dbb03e42358edb81020a2a76cc5d51d193b5e40787bc9dab03c406a4ed38742157a768c21105cd3b3e1f280828e17201c3854ecd8db60192765c20f0b2d3b2634183530d693b1e2b485948da71b4c35147d98fb216ba73cc6670d5d1b36366880c8f57114c30946d38cf6206440e86d30d9a202c3d58e790b3e1a32762c2290b953b0e14e829f07fe172a760c68304520d4c30386b70c6a0c2a75fc0d108913af6341822906a6181c18186350d6d3aee40d87a89d73169435146a98cf21aa23adc80d101e1d6a3e0c6771032207436986cd10161eac75c46cf8d9e1f0275cc4fd09f6167c30d8686829704440a544f18bda1a8a276c4db097911fe276807f09e111f623e847f00650a1e34183550d6d0a1614380790509135605d844889a3135431984d08d4b17ec33c834f0d493ade202840300653ad67428eb38cf217cc3524eb18a7218041db86690ae93abe1a986b09d5b082410185529d5714e429e81ec8fab1b4c3ea85ae8f631b3c3d84ea98bba3a9e28f86791d4e1a1c40586d310323892753c51f07ee17e433c861b0d46119c27c4ea5901e1eaa1ffc40107fe00ca233c4670f553a8e01781789d43190c1bdc0a106f604640194e9f84ae0a2274ec27d0c213a6e29d853d00651e063f387809d33184474bc80d101e1f8274ace070fbd3a4e2ea8e810c221cd440d87de9d2317b4747c6790d493a3613e86129d1714dc32c85e30aa53a2633c83470d493a1e068822906a209ba742ce7310311cde39b8e838ffe1f42740c21b04f2092a170c2e10b5d39fe07a82889cfb16bc3d78e7b8fce1f6273cc67b09f2186c3454e77852a0baa351c6790d4539d63d48e739036202a39cc7e70e7139c60f5860303dd1b6e3ee86da9cdf0dc41dd42cf8082080c0da81d6858b0b1431682ce9cdb1bdc735c8090e2539a6087810d0c85399e14b83029ccb18d432084ce9cc700fc0b080828ad714e42b585ca9cc319841644e5f836a075272ec2c9058a198410785949cb70b24331854b072d396629b853b0729395e0b283eb1ca5395630083fd0b95392e0298e4a9ca7014c10380829ca3042c0964e4f86b2181c1ae4e4d821605840964e4b83de00c41de4e4980aa0f7c0414e47807a390a722c5390d0219943214e4382160af40964e4185f205da059c03d01651c76404871c9c7b014c71e4e3f8406014c0da81ee9c7b07bc00e80829c77003c004800100ca0e8c36a8773900e1dca347c6d310161a3a71cc67f0bc6196434f4e3787d2020a2cec59d0d1e202c369874b0fd60bac2d586228b3b16742d0862305d61fbc3ff874e8fb7042409947838f0616bc36787da9c6b11bc26d84ba9c6718242264e3190361d2a717ce230a5938b640d87ba88cf1b3440e446388c601ec2334e2b876200ca714c2970599389e0cf825b0339154629b85509c4b19e42fc86a28da31b443b04e239c0e1eea710c38d0065387e29b83910ab10cae32985df06561a2270ec6790d4d386e40e874d901e1d3270cc29105d5385e228852c9c2b0f942cb4e138cf21ea43d586d30d9a202c40e86870b361a8a3ebc4e10ce10b8640787d685bf0b8403e82de9c23137c707c64d0ce1383633d847109f1382e13b85fb06920da43528e098eb2381e40d88189c0b14541f883a10861164603b807d0515163e2c780810b21) (ReplayFast.packedGroup 6 0x3fd632385dc85db0a541764ff382be05227f8c7410c453fbe10381f09fdb17041814feb80f60e527f4c27706d13f9e03b846a9fcb0a5c1644fe385f205ea7f0c07709ed3f7e188821d05dd3f7630485ca9fb70a5c3214fd984520d7a7ebc6850d853f563d88fd3904638727e8c81d0d9a1a1a7e7c5d70c9e1a1a7e6c22b045a11f27e5c0950165206e238881a9f930edc2214fc78cca17fc3574fc58c8e384a7e1c5df064a1a22709ce1309f2167c2d286871d0a1a8a75cc6570fdd206e328881b1c2613e440e8eb89f830a347224fbf8ec61e327dece071d7213e27ddc02905413ee62bb839b0add3ede3d884fa9f6b15bc2b985b10c063ebe7568faf03d53ece74286889f6306e40e94faf836a154a7d6c37107713eae343880b1d7613e27d4c5ff0cca0f741f5856e9f4f08240f54fa582c20b727d1c2b302593e8675284f8865b0cb43444f9f870a3e763ab80649f373b4c3368f998f1e1fe27cbc22904e51d963d887649ee7178c7b94f958132034a7c9c6cd0ff53e46088815d02853e3e0b284f49f1b059427b4f8b842a164a7c4c6490af619ba7c3c2150b2d3e163ca87ac9f07191c270881b0ff619c27c0c26f04e2089c0f74f7f84520c0a7bece750d113dee2ef868890373a94366881a9ef31b1c3754f778e021b2a7bac65f0aa13dce32c85509dab026476a4f71813203527b7c3f50fe13db63038e789ed7181c35a45dd8bba1a1a7b4c5e50cbe0e442a8480788a2201a7b3c6470bba3bdc73a86869ecb3b8c1774f638f0e1eba7b0c5e70d3d3c963028e789e3713842964ef788e63bd61fa84f89de7140c1cb4eef87ee13e276fc11102853a4e32584e10cd93a0610985969ce7181435747858f0a1e6425d40d981e2036272dc21b0fb111162df84449c87352c2ae8df09c830dc41de4e1989ba19b2705c0351e35381633e8ef495db010c72d409d809e027240dc6771ded203e13c8e92901319e470548078bea38122f9c5310be51ffe0c7874a8ffb19f470c47f780922bb23fac5311e491fce33c8e728fe319ec76f47eb80723bca3f3c6771ddd1f962f88e808fbb058472147cd812639023e3c0f505150bbe33e82ee8a8714bc2a14123806e048a2afc5310abd073601c81cc839f00e40e741cb8072072a1c3c03b070d0e1601d8384871300ec1c440af806a02ba055c035015502b601a80ac816300d40584139809204e2093c037024d02f602380bc8183011c06040c3808e030a0f3c04b03cd04a601b8128871700ec1c54125806e04921d2c04d07490e9e02683a6874701341d143ab809a0eaa1d4c04d0751158629885608efb203c3be4793901e1e4a3e1c80f0f8d1b7640d86dc8f1f206c3e6474390361d0a364c7dd0d911db63ee876c8dcf1f7437346ef8fba1bba3bcc7dd0f1d1dde3ee87788ed71fdc3b547278fee1c9a382c7f70e091be63fb86f88ec71fdc3bb47418ec61d02399c7630e651e6e3e1879a8f2f1f0c3cb47d98fce1f623dcc7e70fc90dbe3ff836e8f2b1ffc3fe473d8ffe1cf23b8c7ff0f291d5e3ab87708f4f1d5c3d347918eae1e423bdc7570ef51ca63dc87288e431ee439046c790121b1a3b4c8090ed11b1640386c48f6b201c3da4723900e1c8a311c7f50c451d963f986228dbf1fc431146dd8fd6188a1b7c76506dd019636f80648daf1b7403246d58dae0192365c6d500c9005e36580168d931b2400b46c78d8e005a175c67d05d50bce33e82f285db19f417642f18cfa0bc2343c6770d0d1a3633b868c89fb19ec27e45018cf6140227cc67b09f113ee33d84fa89ff19ec27f45458a5e15121bbc05506ed3c660288f189dab013c76a4ec98c0e3b2273cc6811cf139c60298e709ebf03d40594ead8a6e3ab2737c0551cdd3a1e3048e86829701440a54e678d06399a72fc2031cbd393601f8e4c9ca300fc7284e4782c2391a7aec093016507ae02981ea83db014c0f641ef80a607ba0f9c05303e50ef602a83bc878301541e043bb80aa0eea1dcc05507710efe02a83be8d671a0435946b18d021ac235ac6810d691abe34086ae8d6f1a0435b41f180a607c20eac04103a90c2e341830a816f00f405b41c18a7a07021bec53b06f904ce01f8132825f00fc097412d807e04b206bc04f01ad15d629c85748fb700fc3ed414580a205120a3c051028d0526028814881b3013c06c40d3809e034a06ac04f01a902d601e80b4817300f405c4131807e04c20a1c051028504d601f81348aa714dc2a945578a6e155a2b9c5390ae515c629c85708adf14e42b741d38082074a0edc04103b5075e02081d683b301040ec439580860e521c9c04307250e660218398872f010c1cb43038d060c0a182c68306090c1e341830686131a0c184432b8cee0caa2aac5370aa9156629b85588d3f19fc34f4f4f809e3d3a755c0531d5539660218e58989f165c6c74237846e08cc62746c58d8a005a04ec0d3013602742e54f5b8afa36ea50fc27b04fa287a7acc3bd0a760de43214f578b8a08b41158f558c863d4e240848300653d462e285c301463a6a2f9c5f30ac13d3e07984371e9d0dde21a837707753d3e04e80d49e9b013c029826c9e97176c0e4823c940728242898a029e9301542684f479a16061462c4f459992060c6884f4388f612aa7a0c16505b93cfe1fe84489e7b008401181789e7728240d489248d1f19dc3474ed78a62)) (q (ReplayFast.packedGroup 6 0x435c03e8077051636320d6c25718361a040d68d8d194a03e4234860507fa1ad420d85cb04a60a120d6c257035a06ac0f68fc704f609fc13e8db906ce3e1c6e78e0305be0a8c15c8d3d007215fc6a682071c9607bc6f981b1009a0f2c83287ea8aff012c0d987eb0afe42c438d4281a1c6165a12bc1ed04ae27ac294852713fa06a40d5827d050209fc13d8fc713d23d6c48649fda19a3e3c6fc49e993d211ac537807d09ea43047f78f8713f929be0f8859713fa13d40b28a730a1e253a4fec4071c02352c025841d082a31f46f383d11c1527a603c807709ea27a24f5c07f01024344040807f07ce27a617290c084af07b47e382570a2a11544f4807f010227ac7ad82e513fa15f46d783e91b7527a612b842703da3f1c1df89e908d203e40798d7f085e325a4f4c25708aa36146f7842f21ba328a12bc1ed13d2101c22c825713d629bc6c285271bf240d427a4a6f994a29ba4f5c07b01020a246c2852707ce362a12bc9e908b207b47ad90db00fe05244f583e707d20f6c12b85271b15095e30386b51eb63f1c12b85271c0233f46f88e4321c127ae29389eb1bf1436e12089e908b2101c0f68a6f21b6329465181ab035206b429380c31bf21bb423f84f5093e1be4242815f19b2049407f8cfa994b03e42354a6f9b0a149c23590851b1527a60f6868114de14a429390e90c0e1abc35a863113d2329427a80770b2243b2652cd8b1bf203d41298ca493d3181c35786310d6a3d6c7e3868113d6362c6fc825704a642ec1f483db13d2390c70049eb9eb601fc0a4860707ce0f746c28def19f6436c25c844b13d543a687490ef00f602041f382891b0943be27a807d00ee0a24876cd8521d7107423550e9850a362a873c0f708d1439604090e380fa13d2870c4b913f9329685d846a94df06b46528a6ea06b01f481a50df842216441724ca5a1ba07b40d485290a4e43848478ca321be3292870cc7b18fa437e1f3859109e9437614290db8c0e096c35a4a6f83da31640d581a90a52149c6c28d8b07ce423c64b80f308d211ac21d841508fe13d46bf8d79090a127c0af836d078a33046778a6f01fe43640924f3f8c0a3cfa7adc60706ae1ad2539cf5b14e543663ab86fe94df0e14242847f09c2362a533ca6f0a1e14545334a6f94de144453250d79bf63bfe3068e028aff00e42bf85791dfd43561f58596a1a7059417250d185ca4332867c7010fed43366d785291b71431e040807908d107b60f681a904fa09ec7b68928a183149c6da4c4f8af20e1a0f6cf6d1e4a3f1c86384632182101c6c685271b160f9c234807901b603cc07b8c9718b206a404380ad0dc23c3c79380bd085e35fc1dd803103da313a05fc08d017d432e0888f18a18f3db486350c9893e13da74cc5d11d31431e14290c59b1a14a46c250c387961b62627c27b08c6101c8608d430096077c2938d8b07ce11a403c80db01e603dc64b8c59035606a40438035015a1b9420a86d91af20f4462750c181f211a485fc081051142f62e8865306421a2285dc411083e172a85cc215204942be0a780ff024a42bc79350b7822e024c17d817ea16b1f4c36f50b385360b8a858c72303cd42be37c86eca15b153c1cb50ab822e190a854c0ff0249429e0dc81d6a14b15340eb50a3898a13ca850c20303d5427e091800d015542762638146a13715942ca5099895a13ba84bc10b025d425608081890249424e04980b48a97152c2cc5091813e05e2847c0871e4e02b4846cf050dd5422e091904b027142261db85968183021c0605087893e04ba842c07709e9420e081817102721c1438644a18a9612841cb5081812203bc06a507f9c0e3a3a310c62120fb3a3c83dce1b05d541e607b80b49c573d4c82d84cf028238aa74cce990d0d412675b9048a0ef08340ea5075851e0aa23e0c5130f8141ce0a8906d02061bb438281389d9f010c7674b51806e00ec5a84fc58f2a19ba6e5c51d1f8912ee26f850f097537166e585291b892be628b851d15f141c636e87f88f931f242a1506f82c20aec173506d811a3c9a835c3d3181141a60b082cca0cf096c1af50658e421b5a831c07f01020b92830c57b09ba2b8282cc07920b1417e03c807705cd41760ae82e4a0b73d4c269505980ee0b9282bc07f05c939061ec8e40a0ab1e5440f41cb8366072a829cb5b054e2e4a57bc30f063a0c7c4964aeb95ee2bac577505184b603c4141504f852e3f661848fd9060941360b181349d0b3a14346504b8dee1c0a824c6010b95411e07780b8a08b197419882970d3e16e418450438cae4106147903f82420aaa81ec1ff1d9940ee1a982291d5e18d418550398c8e1a2a7bdc6511ef540de37386faa06b01dc144503384520c2a818cf57060540be0888144a05b1704185502b8cc6190a814c077025d409e3008669076e15ba812c3eb0b31408e0e486550a89408632e869ea03f1684344501d83920aa280dc47109f5406630383530d6d405e14b8f571ccd405617d8642a0271a1c7428e1ca0233d5c1844fed8d661ad431a8fec9f930ff43008fc8a01f19842a8500d8b5213e2805c6470d0d0cb6329832ca013177c197823ca00f056c0a1500583ca092a73dc1e51dae39ec16c5003852e0c123e0c7c11c39396e2fe8e5aa00308b41834fff8aee15c27fec6530d153fee3ca86709ff31b744054ff78db21bb2276c46f09d9) (ReplayFast.packedGroup 6 0x2c8c0c68b4ca2ff063c8bf5149857a45228c3c161230b08441725183981214ac60951818122035a8bfc191162545f616682dea2f70d9c5f34c119822300c2938c06982314ac2948c10a2f305941ee84f6a2ef1c1c09c517583062dea8b9d171183d45be03f916ea2e314dc29c89c8a2df0204173516d82723c7c273516b821604ca4e4c57d0b0a27228b4c0dd1d9944f60ad913c8dc71b8c0d751498a6e14f48a451678a6e14e44e1857b13812c0e2be858516054596718873aa2c7009c05a516182a204e25b3c04d00922d9a8afc699183d4576318863d09a5456e0638448a2b314dc29c858ea2af143c23984fa9cb314dc29d83970a0639628aac5370a76126c1cb51538a6e14e47c58bd09e630d1476b81e51e6120e641c883b0105454620a83e10729453e0b08134a29b0f848a5c0f7083211aa875c0f721d5452610681d68a431a845658520a28f065c22642dd842a0b728a2c49f2099450e1f4914181f211a289fc51d0a262a8a550caa10a2e2a92763c3df1d8d32460248c91190d1b6e36d84e6854306f4150509d82be427289ec109025944de0af84c7226d3b1e1048ec6a2770dc41cb51398eda1e8a89bc3dd09e544d62b681ee8997132c26686429923012c648913520ba326a89ac207193544ce38986f7024544c610381eea25f04240ad8146a25706d40e95111840a084c2b944bb88e612ea7dac6350c5a15441b88fb4a21f0a741158302a1f715d47d3856ea1db1564107855094c3116422a8a60a1af058c728502b8c92435a0d2c051009e0692810c3471c3a3fec40f4ff182be13da7e0c5390cd23e6a7d9c42109553eae19890209f3711ec8154f1b8ff219c2769cfb30d4538b60e48ff092b311cc4a5490f8a623b4a349c94f121e1a4c87689590c0a2524288895092971a1c73a8eee906f1814143469392a243b44ac8693129a137c48788370c0a17fc4a48f9b12a91a4e4a8869308da43b44ac847b1296243c302894908aa3bbc4a9ce2d1e35243e349863321da44ac4ac4693906e253c887894d08e61a4c4ab85d112a6243a75acfc31d2e3a724a9c69312ae254c31286350c623ad44944e0d89be1a1c7c9866c92a743b44ac894f07ee2524302912a921f25442878faa8d271a4c4a7910f129a25442878473106e137c4878e3912a6173c2c2866d0ff63a9477a89470bce1a7c888865d1285243e349833121f624a2349d0ed12b2253c887894d12a2143c239867b106e137c48786930ce220043fd87310f723a9470685a30bd61fb47e08954921f2544887894d21da25644a7850f12520a1413e890f06aa35cc1b18d68a25b157c336839b09b2133a887d12d12aa15f42f58837221d44b687689590cce17fc895c287121d44a61db90272246135c2ba8f19041200b40f54f9b8bde14c42be8f9aa24f3e4c338512590261ee430750eda1da2542891c3b70cd2133a890c5850cd944062c2866e9c1b0c341988929128609f42ea8e9d0c2615dc22c89470bce440411e85ad0a06253c706894aa1db17b487686a3103e1e5441087b9106e24a413e85d50c2614ac3384e558a72395288fcee7104a3a3a70fc65f1c3d44763e185449d6b0c942ef8837223a25641a38fc31d6a202c4aa8e071c62387479789450d06190c334894d0a3a253a88ec3250bbe20dc72289550d12446e40891198f2a445e2be866ea22b1f0c33651138c0a110a888c52f12a220dc281894b129e138433d84710cea20043fd87f90dd21e4c2a28491054a1b72887c66f10021ee474e8928a21b3a3c2d382eaa2171cf43ca87ef0556121c33851099d3a441e33791058f2a1f8a881c27d04793a762ea8e9ca203070c0e4855312a51b7e3ec86dea1ff415474750fb850a09f416f8d5e9fe341d41478ff0a1eb0a3c36e483792a220dc87a50f19cea13ea41bc8370bc619244a950e9867e3cbc794cf2906d120de325894b0a06251c4a7864912a614dc326894321e22564340861d0c8a20d441b90fb0a22143c4a4890f129a1814333847b0d6e190c143833d05320a6c4a28eb70b96086487482eb1c621d6449490fd84fa0da287dc4590ba6186c77a87af1d761ee43dd89290a5a09f43358616a1f317b42e984590c1d43de10e82eaa1eb191c4ab50f3843a24a2878c61b0c8e192c4ab894b0a06253c4a3851307ea208e27c87b1104613c2877c4df0ce143b6289894ea1d30c4449450d1a1a22082871c2971c520b1c0b0812ea1c3153c25550dd9f8a207a805c5d12015436e2c285450f8619ba86bc5850a851f0e3e187faa1a31ee430850cd9d2a1a8a80bc683202d430674a860ea1631944343506588c611ac079844ca0b700b4013813d20b53fbe0a38f8f822a044c3214e4b812203bc05946f38ef61bca721c1e90c0609aa700c15f098e05126f8c48b1bcf03fc0934d4d8b6216fc212471981d61c6422e4d4b853a08ac1844d3d8aba079a67ec715035d29ce071803502aa04a437d86e71d9a0024056472b8aba079c1d4877b0e5529be01a80e70d95151e2a38417072927f62b284c5077927ae016802902fd27a60c680b08fd70634092471b8202060c09241c78ed21bdc031805f024a04a400981c7071115fe330855888971dec384444589160db41c24257888a112a0f6c5ff0d6d06c62958dfe835b06b4040807f04ae0b946dc41ad84ae07b47e381ad1bf614ac6ff828109ea))) (q (q (ReplayFast.packedGroup 6 0x495c0e981d50536398292bc0270046006c0168ba9175a48f47a982bf05c5495600d8e49a1c239226f8c02d1ace074c92a853f197e2eb45d492511ac6426c6b0848b029e012401b805b004e0a8c6f886fb0eda3b341c580db080e02d40718c52a4ab2eb45d492511ac6426c6b08cbf029e012401b805b005a075c1518df10df63b346a7802d03ae0f7c0178ba9175a165407580df0aca359464982bf0876120c1dc509b87be009c011801b005a00bc856854f08fa075c14d86632136190a928ccbf029e012401b805b01fa009c011801b005a00bc859921b1ace49446b083e5215a153c8f7848508fa075c1518663024e3ecc37d841518a63b34929c0e71ac949460a780fd005a0db4245924f1be20a8c0eb853f071248c43b3524f81fa1bd4918c701239948be8708082a4374384904c2e51a9d43860b28d4ea1670f241e28d670ada35827d2c4b91ad12bb622583a68adb0fac016802f215a153c0eb829b21662bb202fc14f0092016c01383e907ca35946b08a6f239e314a02dcd4f1f4a35ac0ff8d2b005a07d40e981f5005a3e946b581fb1a8207bc0ff8d2b0046006c013805b08fa1214031805f01fa2ea45d682a3053604ac15f8fc1197e15b40938d630dea1bec3b690e11ace059427a807b07c60f9c6b08d6506da0e14203921b245d4386380923119d6017c07e91cc9f4b008c00d802d004e016c23e81f5005e2ea45d68fa5197e48246b183df226a35040fb8d2b249e198c15f856513fa43842ca524f9e82075c85290e09f4b04ac7d25209a412490e15182dea413047402d8485246233ac02f81f501fa049c37a87012412358485991cd1acd42ce1f2802f175a059491e84a11e8242cc1668fc10a9e1652904c0fd00be016c24281270df61db49188ceb00c607d45d6836d24860e246b3853f02ca48f41f58f410b2a42cc7e0405ba46233ac0fa802f00b6358c16f82a3053649449048cbf24a60b348568d61249e490e1b6806300be490c6f8848b0a7e1bec3b68388a4a7482465f925105be0a8c02d8d63246233ac0fa802f0cc248fc6b09243249d482692882df053607d40168ba9175a043c16092090c8635042b381eea48712dc031805f1be2122c37a86fb0dfe1dcc3b687a72486139a928c58b1ad5493e8698d66a49b009c0595139a272139a923c3a723af475c1c452458842314a89ac56903dd016e02f805b03ea03f40168ba9175a49146b39247226a32fc16f82a305360b349268d6b03f635040f7856d0c8604649248d07030644ce89981aea49b48c4675805f01fa00bc8568d611be21bd43809161246233ac925c4b51ad144d60fa802d17522eb40b08e6905c6482489a8d40a493149c6b4524785be18ac3128ba9175a0afc3308d2b03ee07fc6a08ec71ad549160fa90d2a487018c0fa836d07460e9c1c2855b08a216541f48d64a4830624910523f87ca0e5a91ec16524770fac27a5239884202d291bc165246b0fac2795233896635a2918cd4f02ba07d4172522f816a314a916c115005a3e3c15f90a4a45707bc6a05229890a122c1c98d60a44f0dc41ec8392a44b1064232522387c613ba910c0890159482e33391d48f171e343c587631e0a482c90fc3c707453c260a88f090271487610a8082a437102c24d8d60a433021c90bc0dd1e4d48567258c92a42704440a35211884e10ec6b1836d241f12e41d1488b82124272444c88b1112020a906c6050d69482e00780aca41307dc6a782bd1a55481e0859086a187013486152058036008c04152038032008404152019cd204ba15fc2bf0562190a8ffc3c70852117284fcf05213d47f621091fb89360e4a8fcc04d06da3e7a8fbc3e908d547d615881d6826304c415982c10c8547ce30085708e37055438d51f18576393204ac095012e172a8f7c54f072947b62168f26a15b0f9485651eb849202f28f4c2032255479e2158f26a3cb01e404080b500560e4a8d1c0372345478e01b815707a6468a8f0c36d0aba0e928efc1971f2940be0af902ea3bb11ec26b4437886e10f42e551db87ce11aa8ecc3c506da0e8c1c291d78ed21dd28eac6050d6d1ff618783410ff941fe1a1907ea3a70d1c7048e8ea28f18148a386b4a3a310fc22085ca84bf095412f85caa39f0f0c03d8767088a101c05a51cd896e04e28e5c235015d3bc603b8ef09e1706bc78584e68a9b1534167508782c6421a8e4c1f70366073a8e3c215041a154a8e2c7771d9a001c1d151c38136095406b51c1835e39b40924e3781f238da8dfc03b079e3b328dec3e1082a46ee25383929853023405e47ff8ffe30a40c38c2ea373316c1b18c5c96db12dc5b649e981c627a28dbc0991d3546d68298be6a367037c83951b197ce061c5c151af867e278a8d6cb8b17820a9c5a451ab81be2d128d4c49f2339469e3b983a4a3270f9c6524a998a6e14e42be8a989743464c5fa83cd18112e1e5c38ba1172546960ac815516ad468e76686fb0249468686786caa33f038c04480aa974b2f041b38ba4a193058c8644ef39de60e528cec15b021204ba8cdc3570d6d46665ee852b17c1415e29c8537042a415c2ca519781e602448cac41d016941a616f906905c92e1e0ff81fb170d464e1ea83d117dd46468c8818f030e2d1a8c8cb4d03062de28c7d0551d65463607180eb1655427e37b909ea31705841725189894e10841cc517fa2fe) (ReplayFast.packedGroup 6 0x49486786f494df0f5c763924b009229bc5d54ec7809200dc02d80fd07c235940758ecd0df6048c151916f1a9d29be1eb803700b600bc91490b3080e10546298d6501c629bc86187730dca02b4007857d074d2eae1eb8049006e016c07e802f1ac60f648598c5301c63b346a786fb14e7490c091477f804e1b7a3b6c55b0aba48aa246c40701590fb6675804900be486c6b3811f197e12346b184b707d91b9e20a846a8dbf106405a456da472314a1f6cd6b1ace0f5c013818d070215b462983ed00f648e2246cceb00be35ac90d8d6707ae047c65f848d07b60f646b28d610916492c6b4852509ce433c3ce448d99d6012402f8d6b2436359c1eb811f197e1234256856d806e016c013802f030606341c08d0718a6359492890b30a561b6a246cceb091a00bc1dc804900be35ac90d8d6707ae047c65f803700b6009c3838ecd01b603ac6b2843b192603742b2d19518a5152e0708c92891b33ac90d8d67023e03f4243d24b027111d60758529009211167668717035d0fce2178d688703063490a8c5286df121484c411f82aa32fa045c3dd1be1017e65f8155011615b402f8cbf006e016c07e80230036047c6b383eb21c2020c27a80db01de03dc2568c931aca0dbc3fb8ceb0222131c6838d63011a0f1c7fb91e686df1c0c37b8125054b121427b411f811615b402f8cbf00b603f4017811f024a1bd437d87230eda0a941b78407084235841e791bf088a0e2c1c28d630a7e00541ef8ec70b2a35042ad81e70482037c0758c931aca10ec8c0436f997e017c2b6808b005e047c8b182a580b603f406d80f723c6359208fc485091635841f284210725022e65f805f0ada314c045811f054a359c0ab838101fa049437d805b01c60dba1c0c05b01fa0f0c1f4925323450dbe8df854b1ac10a9607e802f07d612846b082a519d6053c09286f50e02438492b42a587d615b402d80fd0046006c0af808301b605548d183c51be2358a08fccbf17522eb408f814f02ae33ac6b38d4f14e63e3a08fcc5301c6047a11dd05b0771047e629808b00be03f465f81250df61b9c37a87010ada0e04695803700b6009c011801b005a00bc5d38ba9175a468c1e1811f080e0a948f183cf079235946b08d63072611f42438f8f0c8633ac08b8d07226a02246a080ab036608ec36483f3081a1dfc1b784750271121e5d48bad0c6a15941de83bb0996109c21d8ceb1926021c85742a5997e017c629808b023e101c2b680fd00b6468c1e181250dea1c040178d67054a47ec6b042a5878603f40178ba9175a0f146b189fd1f1e33ac6a79161095a48f208fc56d01fa016c8d183c3024a1bec3738023003600bc5d48bad015a02240438d071926044408c811719d6190c08f8d6713fa358c1e38d6501e648ba08fc0fd00b6468c1e18125005e478c9278d651ac610ec2b283ba811715b402f83811a5632fc01b805b01fa00bc5d58ba7090a047c6b38157091612342438d6107ca0e4c20384151aca039c1e98ecd0daa1b6470586fb1e0a1e3411d8231024602b4152808b0a561b7c2f7845c823f121402f8cbf07d6047c7f88cea823f053c07e811f02460a8c6a78e6182ca0b7208fc3eb01fa1bd438090e124aa13ca02fccbf1cc2047c242803700b603f4013802f030606346838c5302224944675804900be42cc6b391fd1ac248546b283cd1d9a1c1c8b084ad08fd485607b80b2a167122c91484211ac1398665f80271cc242cc6758183031a341c6298119022e48546b3925124b60f4c1e78d651ac241e620a9078a4b7053c024803700b603f476686fb024e0a8c92cc2df1a9d494606d80eb212610746b25215829e012401b805b01fa009c01791fd1ac248546b183c524a202d403b80db1d9a1c1c92bc4f524ab12b48b05251878a101c20e91f9246303ac6b2521597522eb401789fd0c86127487084f6a16704447d9c1831a0d398603d83c307be0fa41f583e51ac635946b38d6102ae017c7308cea80bf0fac6b3815707be358c1e180fd2462017a730c03700b6009c0888d070312314c72580b51926101c07091f89cbb0fac27b4a73899248f22b6c02d24a10e06730838119d604446838115197e016c016802f030639746b083e5215a153c8f7856d090a075c20382a30cc629cc7d98c529cbb32fc1c08ceb0222341c0c181551cc2016c07e8023003600b48598e5d1aca0fa4041815f1ace122c92891a301c6037c90a8c52a4a301340258d63226a350272ec38119d604446838cbf01d648b46b3815f07d63972916c0eb0306055407e922ca16732fc1c08ceb0222341c0c181551cc203f403d807701b642cc6b28e5d1ace48b6245852b2381397665f838119d60444683818302aa398402d80fd1cba12148d184f5009a131c6b14e5d870233ac5d48bad1cc2044c65f803700b600b489b84f31ac612b4264804d1f1e48b46b486cb214a397421487730ab60ea2859c0db00ee01ec0888d070306055402d80fd01e6324c02391a3090a426e24584f71acd39861c08ceb17522eb41e190b31ac6426c6b083cf1ace39260af8df1898e13d21c0ccbf01fa006c5d48bad24a2358c84d8d611be20f3c6b38d691c920f346b2805d029e03cc07b8c9318a6063404383810e261bac38181af1e4e14548b04381831a017478286f7015a0e043f54df1a4a2358c1ef802d005e37c44fe925500ee)) (q (ReplayFast.packedGroup 6 0x561f9810f19d6013402c8109197e00dc02d808b002a0e8c3b980df0d95022e02f808b0752157408f408b821e33ac0888d07011a013402c8109197e00dc02f807900b603f401387750ee61b1c365836d01c203746b08d650dbe314a02cc10f19d6042465f81111a0e017c03e80790102016c013806100b2055c6b38d4f040e022c10682151a82358c6958d6b0aba06cc27a84ad028235a44fe8c93011a10bc79386f3075127f606a80d3084e0904395410f821e017c04084ad00fa27f4763c4f51acd387e1dc91f3077933f608c90aa93fb492c087477f8c4a45f21f6c08707d91db62c7854b8bca387a1f6c0dd01590e061b6921e84cf10a490f411f9ad6045e10a8d4e821f012402d802f02a2043c6838119022e042c65f8037023e359407583ed2341047e0878d07021632fc0a880fd004e0e048b087030dee04942428267023e3582133c48500be01f4040909a82770f44766411f80be020401784150725043e07e816722c21c0c38386f70eee04ec649810f1aca152c02e82670eda047c6b0426781c6314c09b805f00f22ea45d6802701ae03540cf826704c642ec05a476da42235a22a5c10f1aca01240a880fd22c21c1c09d8c930e061bdc02f805b023e358401d8ecd078a358c21d90c6823f017c040802f082a46f41c98cbf090a1c6a087c04902a203f48b08707021e1c0c782805f0102016c01780eb1e1214ac6b384871ac247f424d8c53023e0e4a243c03b079a3b32087c05f00f2016c013802f0306061465f8c53021a043c91c80b51ac2107401d8d6501d6121a09dc0fd22c21c1c0a8804900be01e402d8027005e037c09d8183030a32fc629810d021e48e405a8d61083a00ec6b2848787da3b3209dc0fd0a9635a202fc05f0216341c2438d650276359c3bf80f718a606140b189fd0eda324c0848ceb01fa35a42a584ad09e9152e04680df02a241cc84185111e1104ee4fe876d1926037c2438d6500be042467581510216341c024805b01fa00bc2a58d63237a358401d83cf237e1b2c3838f0f0275152e3b68c9301be017c0848ceb02a2012402d80fd239a1c1c8df854b1ac127f63b68c9301be121c6b2805f021233ac0a8804900b603f41ed83e707c2358c6b38d61239a46fc383476d890e3594079876d232e314a3b6c05f090e35943bf8d67021233ac0a8810b1a0e038c0c2876d249206ba3bfc0230036058c1f380828edb152c6b0803b00be042467581510092016c38a87170db246fc1e18d6702c648122a5c4871aca017c01791bc890f017c0848ceb0216341c087810d00b603f4013802f07da11d46298487007635842a580ef2471152e24380070a9635ac017805f021a043c1f680eb0216341c0168c930efe358c371842b0dda1d8c3b683a48eff121c01d8d6100be00bc1ec91bb090e00ec6b080fd00b6017c0858d07021233ac017810d021e0fb423a9244890f00bc02f810d021e0fb4075810919d605440858d070092016c07e86cb1e1e1c0409c84ad0efe358c2438c9320da109c1dc807f2411121e02f810919d60544024802f021a043c1f680eb00b61b2c3bf8d6301fa042c683847518a6008c00d80ef090e359c0b1884787ba020a243c0fd00b6017c0848ceb005e043408783ed02a2012407586cb0e02121a3bfc05f021233ac07e81510e023e9409c46e3811a479a2a5c02f00be043408783ed01d6042467581510092016c07e86e30d961c042a581391ac612b48e68d6702c648ea371c05f005a00bc01d80391ac234ac856854f0256075a2a5c3df01fa016c02f810b1a0e0424675802f021a043c1f6847518a603ac0a880231e1e1c0409c84ad0772353c2138e6320da03bc64943ed87860f541e38d6b07da358a23ac185011200d4075815100921b2c36a84750e021c2c782813902e205bc8cf80ad08e6123679787551de90fb65d48bad079a0f4c6b08d67094227f4321413ba0da04e421384ad0771047e203922080bf152c1f681111a0e017c6b5921b1ace047c65f813b1aca12349168d60891b14ac0888d07030603f48e0852b0222341c0c1803700b612341ec8d63218633f2246c52b0222341c0c1802f245242cc2038c53011208ee37180ac827b1c4c0d7413b997e0fb40888d070306152c02f8d6b2436359c1eb811f006e016c07e802f0276314c044823b07c204f436a91a31e0a1234914413d8046006c017804d008e358c649843b01e60ee409e80828477152c1f6811500be35ac90d8d6707ae047c65f805b01fa008c00d802f1ac2122c8d1804d008e211c6b18c9309560f6c21d80f30c4a08ec041413b997e0fb40888d070306152c02f8d6b2436359c1eb811f00b603f40138023003603dc3bf8d610916468c02680471ac6324c1ed843b010604ec06a477f81ee1dfa2a5c0db07da008c00d8ec72462152c6b1805f1ad6486c6b383d7197e009c01683e11ac20db40718c53239e1dcc857876d074d42be90d8d670a962eae9198d628a97036c1f68027175604f40a0920507b60ebc6b280d50a953fde242848b1ac20f6491390b3082a494c6294bab81b60fb4011801b175635841ec8ec7810605746a74bab87da0444683921b1ace32fc017922d01be35946498a6f87b610ec1dc43eda436359c08f8cbf01fa33ac1f68a6f1ac2122c9258baa94df0fb4675805f1ad6486c6b3811f197e03f49258a6f1757) (ReplayFast.packedGroup 6 0x498e04084f29da340d476852098baa086c2be92088f1f1e3c3ef47cb8af61f2a586c57d1619498667e8178a4bf11c427f525d80a2013c0d1525587be492a7a6c797100619c2750c0f90515163629b86030b963d342c6828b00de019c062827324aa07a4750458d8b1a082c2a94f4d8a6e180c2e58f4d04d647a492a81e90ab2190c021837aa4b7175410d9208a4af09ec5105255a3d2159c2a952539cca3c6426b5251853a470c185524f80a63bea925d0ed0b2e15426b3c3631acd49262f5857d0ac23e64337523d8baa08fa919c67b08e21fb2918c57d220d4416882866ca45f0b94165522d81e20a2a915c5eb0afa4422710c1d11c4148a62ac90ed03a53afe3048ebea43708a41a8830a9f433114239851d1f422072908c093016d482674e91fd8faa1f7a8fdc311062624ca8fcc29723f2042c7149077059147e614b90e303aa01f4106812f05911d2616c824b0e721d228fac1dd049505160ae8144a3e715dc30847378452399a2fbc5f704f61cda868c27b21a1031e0638256a3df04240a251ed8b0a12822d3ce071c623a3c2d38ee0894317c425051e7808201cc01f807105ca0b12856d069058d0de601883792159352e8e18d4aa3c7161487bd0dd1d211cde0f2873721ed43462f685cf1d22161486851e18bda0c7413e91d2a39f0c7413b821b1e95473618f831d1265472e19f8d90a38b0c54344880b1c620d0c77085a71031470e014802d02f1441e88386108f87176c32a85850cde1f0c81147338e66205a87bc5791dad0c5e148831721ed412629c9048a0231a0c80850318d0640c27e8c5d11fa147062e888188f170f3c3c551bf82aa470202dc0e700b546be1e291f882630584098513f809a471286ac347235d42261ef9088a0c3137c8304f578d063d5a7acc0551eb1421618790848aab17442aa44a18ba21282784c1031e1111d60818474954344fc550505b80e2416a803c109200d188610a90d485030fac14045a38b461882407c5f1101d42be14a90aea15b17fc856500f82be403a371c0e10dc546f607291caa37703848f3519f81c247b28cac3d123c146060a991cc8fd705543f5508f81ba423a69ec1fb1a79428e1f590a2a0e7057c83941d7841e075a2a3c3e90a8d324e1ef8c92a14b083c852517d841a47d28b2c3e523dd44d61049134a2c70f8c8fe41cb83ee072a815c5cf205545560c2919e921f17d448740c181ba030289dc20b03a91fde0a787f68fbb00fc3ee513984221f1a4a2c6931289447e07891c29923011c64850e987b244ea870c0ef2301433e1f1915483db19940f64fad87b23eb21bbc3db06ed39be1ec8e6e9cbf010472f50bb8c12034413950b38696447c73b50af843a0d2c17550ad8cca43ea855c30f04f642127e8cfd11d1d2eb614d8baca153175451e50a1831a330a84dc6a10d8142161a08f290ff9420e2cd85a120f905f6108817ca0e713240a3500f8986051a160c161026a0b049004ff981ee02e27fbc65f0aad12a61f384f285570c3c1554499893212a43214fdb83263dc22b9c6690ae53e960e9900f03a93b4e040807b05153b1e2db8448870b084481a82e483af153c0eb400b80761dac36c800b070938de07a8f5c9be317042e4844c9acb03dc20e9092837f06fc1174d63842638da6a0c0a1013e172a695c4150936489a649c56308720eea5d6c29900652eae109859895bb06d485049f786e246f24fac0f308c90aae14887fd22ca0aaa3c5d13907091dfe3418fda8e573e4c7c446e7862243a236fc29905363ada2b6c25f01e202722b2c3f10819155613e8fc31d2e184a250c27b0c210fce196828f1ff10dce29d85390c7a18c4267827187b60eea134c6810c0e1abc31885ca849f037c37683490185085e03d9084823f09c42e08268822f17c412741138a7614dc1cb410f8c8e3b4a045c3cd06da10a4907405f829e42a202dd1ff08521e2a02cc393244e0dcc221401580be020403e8015095a3b1c00a8bab00be1b7c08b805f0116017c040802f002a12b40878ceb0212044c10b877f1c3d005602f811f0aaa35842508d67002a358c2b28059021e33ac0848cbf006e0444683805f0102016c017856d1fee48a4203842118a6490437286d900960fca2b6c5551ac215b42508d67002a358c2b28059021e33ac0848cbf00be01e404080fd024a1bfc3d384e71ad214943738d648adb043c6758109197e0444683805f00f2009c0c4856c8aab155402f86df841a353a2aac05f011615dc02f82171a56150400a8d63021e33ac36f84cd175a044c5d481410942359c0848cbf09160dfc2aa8f9b05bd15562bb89f50aaa16c42b8857d13ed1b7e2508d67021e33ac0848cbf09160dfc2bb80151ac6045402f8081005e1b7c70f86250956353c1068d2b0aae150456e46df8116017a250c0150942358a2b2c10f19d6017c03e8081022e35ac1eb8df11acd045e08b805e8943043c675805f00fa02046f84015821e33ac02f807d010200bc5d48bad002a0f241e283cb1ace35846b584a109ea13247c7401580be00541f9cd410117081c6a740159a9e0054649802700be01e4026808b01a6090406a842700b6083410a8d2b1ad606cc395408b80b2043c6758109197e00dc0888d0700be01f4040805b01fa05046b4818301163b348d18717090a06bc29384ef1acd022e02f8079004e03ac07185651ac9)))) (q (q (q (ReplayFast.packedGroup 6 0x1a6416f8bc10ec249cc11484130b95214681f8ffa8ec30b7c238867b14fe4bdc18f8bbe82db25ec4d6866712ce215442885e70d020b7c147893904fa0c7495289c10a6e19643b0860706a608a497885cb24a205b23b0c93912a20a147f48ba30ec105b62008eed1ea9047608e86c30bce3d3434c860705be40fc238867b0d0212145e48d97177e2f042c892f709ee05b4114806d00ea3b0a81fc323063e28a27a6c6c3050a3d347fdc69917930b7c238867b177e353c13e903e823b11c433d864b090a24e413e910513860b7c97c8bc917463ea42c884f6817f4bd408e80bf1ff644260d4928f126d3fee05f84e10c9606a4361897906620a5c0b68693126e44144dd85ff0cca3ebe33883452532200205fc16b0352254c27086c30c9602fc0d58973125a44144bf86651ac3244c2a2c35723a906ae19892e4817f1b0c4a285e70a8a086c2ea85f104f6254c23884e10c960d14338910910021fec2c4858b0e721ee4752879304a2045c88a849301be14a40d586cb017e406a2a2c9450be209ec4a9847109c21974325892d12620cc414b92490c0a151433a893d127615dc3328fae823b04746a3d07119e711c4325889985a21cbe18981690cfa0cfc14a929086f7350495542d1a51e24e208ec6c30cba4bd4242811d136e2a94198829702da29d4522828504f61754191821b002a438c0e1823d0e5e0b447fd411d8d864bd42f3837b0d32047426e88991546199c32589e125e2296c1a29249155217fc5178323254e3fa244cc6c30d32197414b816d050a0b4614b84dd090a479c168827d0646353c00a90e3057a32fc245818d248a3582168c8991482275c33383552061047632e864b023a3fec3ae867110021fec3e982d519e649a41b48aa90bd615f494b82d10ac133ce13e8a2e85ab0c8c517411d852e05b47a6829708e219ec32586710ff63a943c98491023a060c1668fe509fe083456e82e50b5205940ae87ed1a8e0b546794f4d88e2192c0c78f4d09214b1613e827b143949a63258671100a1b44962836886f71974340864b10a221544bd8331052e05b44a8926909ba26b4333903120223d5c3568355238649244e185391c8a0dec2e55269852e05b44a8864b0ce20d149248801138617fc3329299127140ae32589b7151e0c4c855902b14ea1d04402926915d24bc4500503f8c9640fc51452f985e6259a97bc64b14fe25ec81fd0f5051e0c7c39d903ea5eb121428252a7a5321d7a179c2f30ce141c69478a4492a7115428889531e6d3c0672e83eb254d0bce87a87f882db0d4c7bf416b89c211c4325833f052a41c47fd85ab0b521d3c3d682f30fe205ac0b68f00a0e319f414a90710ce14bce2ff856e8f0709ec71046758cea20043fd87b91d4a184430a859f0a5213e22a2c64b0b0a173c33a88010ff61ba43c985450922070c08e82cc8acb1e0c2b24f0188e2192c19f82950ce21fec3fc879324661d0c24984910a6614d416c82db00961b1c0a78f00a5e3199c8cd51058bd615f488252ef8cb24bb62f18558a22b09ec976438389c2192c1c1858522294bb62f88612a5d7010c0208558a5cb0d4c39b52938cce133a79bc5111e6d466e303919a9ff7192c7fd4f8da2de3e32899c46f252538660c19132891f137470c92e5091d3fa61a28fe8a50b086c13b92848b3b0c5433b833f052a1672183c30b060e0a5c19d52e9868a2512973c5e508494b962bb837f0aa14b8e1ea845ca5c308a41a8830684a3012c02382509dc73b8c7e152df843a09f47ef923d830a48f296ec16925694b6e02980550ae949fe2f5927ea5b3070c0e052d7851e442a3f2c3450fc91986330877e8fcb07943f252d582ce086418552d38bd615f42b052c79f861d6c96350b18ba242c2968cf11035d08ee04480e3030a08ea967c66520314b362f28550a59704040915133820205548994e6d9cda06ba249c0370076124a964c35503d9289e2298a26a58f0c9487e52c5867a07b2961c16906264ae2960c78f0c214afe7348132a57b114c2b242ef82d20d0411082eea57741440ce52b9867e0bb270cc64b1c3144168828e9ca56f164409a52b589fe16b417752698c9649a294bc64b252d4a862f792a0a0570a4481f4383870640aa959c09302fd4ac6013812ea55f1e348ff52ad8c12110a955ccfd02fd4aa603f92a780fa1662952c1c921b54a8e2e785850c1d4a86229860e9e530c447948316a5230bb4948874f09fe16a43f7529f82d228128e5c30f23954a762ff8665253317c439c87b90fca4a6474e529b8e721ee41258611253307747ff42eb844209ec79482eaa52f14c491952958bfe19942b8529389ba1242948c67d0f5a1ecc3f78ee70b560bca885c64b22154a3e13e86e6a51b07742b8528b86260c4449f5289805600bc0c0528799fa0602942c0a90bc208fa941c161212d3cc62be8f30a5030fdc28047ab8bde1eaa924c1e5249149fe2be861093b30c8c4ec4faf9f5e15c22a9c6610aa549f618e8d4ea0670d4c819527b889e1ee43095279853e04cc16f8cc2a1b7173c86d5277831e064461c527587ea13fa939ccc31b2e122c6c952719b220d9c6a8526f81ea02e2710c5f10c21154e2f285511c42154a751c02b1d4549b61a887369a0f314c0c28d06a4d7154c2ab83d906e217941c9526989ba19c2933c5770386154a92bc27d24ad499602a83b50065) (ReplayFast.packedGroup 6 0x2aba2d3c459150107360d981cc8963137c296446f87ae1b62002c00505d20ce2112c647210500161a580050c361c84112846f0a0606a44978e91103a3a94176c9370a263bd2112c34b061a169c3ac836901d20a547fd8f1305b6054416c87951d0641f4748881d0e9a0bb473b8103044a12c40d7816920e11cbe2be890e896307e438887010e46079c2be87f5230219ca237c721061a0d2c23789331d2220743a684b105d91c86186821d0bda42ca353c16905d912c60b48a3a895f0a8c1994005861a0d2c14a872f1ff61e54789907d08de12bc2d386710cde0b6c16c875907ae07ec02481070962054c1b480e9000a06a409c882f1eed001627386db0f4a0014394911703cd12be18690af1dce2094353830d06960a547fd87950e421a9c186834b052a1cbc7fd87951e2611bc338866f05b60f5c2578151020e45b2390c5270ce10736394872103ce3e240e64a478c3e13fa237c64b061a0d2c14a85a70e5e41f47fd87f908e211bc789866f05b215dc0ee928f143628fc88b9285148d4a9e27080be9c2f146470b52a5876e135a524c34b05da42bc0b48a48a1070a541a59082a53b316c0c28d0ca50b19a43018570a24f3d4c1ff91270065123e325848e86530ca4942480f8afa0794407528d8bfe199494651338c9644ca848c5c50b821a0c426866719fa424294bc2111cc54a4614b82cd0216438a943c3b106f9403610e90b29f730fc43078fb90861031603c80c51f011fbe408880b0fde3aec8064fd18bda3f428fac22123e949e61988e670b723eaa939c1e525a51fce2be855e88cf1fcc2338c44a02f19741989016a4d335040bf52658a72163c60f448f88de123a83ec34d0bf6088483e52518baa174c51a524581a2182475f85c904dd1f1671887c4a3eb17f41f887d4a3df03440d151c5a1c20682893d265071a0df2882c51d13f53d967b2868aa0831b0c775502b81260602802c5d10d0d3bb6541845315092a4e333864294ff0ad4321475b843609dc802458d8eb6163244cc15b23dd104e815841290131d747f445a38cd24042209ca51064e24e205fc0bf25e90bde1938313155502fe8828413017e192c17b830d0b460d1c404831f0d8238e48f189c0901302fc209910505ee168c1a3830d0c961b0471c91e3152517a644c8a7e8b472a5c18f89c685ef44142f3867f08260b7c05f85a3208219e41a39127101247145e88bcf1b4e4b5c17b881f1c3a3a3c2f485cb07fa3b441a88eeca38b02fc360480993be20241a891c18d32369a893c41305be02fc8935041817e2bfc238867b017e104c54b910505be192c8e089c720821cec87a8699179d470605f8413152e0b7c3258bbf21ea1cec82089c6a24f1b046ce502b864a0c8c4e24413817e44142f384131c371b047d5459d9c364ae2209c4130b3a19742f380bf0b460c34360869e8b47168c2098347206628ba2d1c4130b461672397c67920551676325859d155625ec19391268b3b192c8e084710b3a1cba8e0c295068626dc57e83132107420c8e251278d1644364058e071dc9104e05f8aad138e104c57f459d8c961672885c51d1faa1fca882c4850a0d40fe2fd8e8e9ddb17ec7764a558bda4702404c9671452295481f8808a17f0c74404503384fa382474845a386860c3c7488821103a20943988ea50e9a1b442d18a8f08e2259c44c92dc8b471d3475280bf0d82179c32e869f061a168c23892b502d243f449c45a3936e4b7c522430f868619e4148830f0b46442c7fdc74f1ff540ae2d186230fde3b9c7fdc81f2219168e2d585a29f5f1d542804f558692296a087c5ed021d3d360d1819f0132035a776c5f914d1215642a8a95063a2942768ca0b1402147c4f74ec587c613da761c4d309a212041dd4d47a1c20672679c34114f51ac634086071d8919d66a0928689bb01ec85f40bf817e137433a86b10cf611c416f8bcf25ee3b241428bc9a58a357a358c0bf090a2a3c4db8121148a09f416f8cc9256e357a33ac4dd19e640aa26ec0bf0c9612146a385070bce3eac32e869f061a28bc4f084dd14b619d41a292490ebe4a7455444dd8c0e0d5c32586b11dd6199c5548aa309ba4412397c72f1389250e1aa86b291330c3c189896690ab0c9c190896690a30bf42e5459d88e21672426c667050d19d67f48a5a8b1b0c947f4416d87fa109208ed1270d1502fe97a80bf023a06a427086c30bce192c0b68965126e4a944dc86590cea24dc88289bb0bfe259495289b90a6e21344278681251e25e41a982290b963bb448e858d206519d649b9105137619942ff8faf129d05b636185e702da19d4238867b09c2192c16f876115ee0ccc5df82f28ec31a6475e467588e219ec270864b050a1d84855892904fa19d23b0c4710cf61384325894504f619d616f8ba305e505b64a9847109c21a04325895f125609f4882896b1caa05b411486e712b505b6495910512d614e4340895f128649241a286710c0a0ff413d85f10cea25ac40085cb0aee19942b88739043247d208ec0bf0d86121408e89b7151e40ac090831f154a1d8424286c3151e26dc090831f148a09f4142816c8ec30d4c114869924f20c0a0b6c69902d90476238864b11320472209c64b08e21cba08ec0bf023a4bd20b6cd4f229e3b4465f411d890a192c361867b08e2047426e816d09b2179c340903f10a20a142c88607026a)) (q (ReplayFast.packedGroup 6 0x1b5290bc3c327120f2c9be8bec9eb32d0459387dd81223d7a0e5c155024502965a080a5270e1f740ca8b6517e603fc5a78f590dda072c9c68b9a9eb3021c29c853b233e485c5f78427085e09c45f641cb8e3e072c5e14f519eb22fb23eec0fd16f604040818b4f16ca00fc0288f50839747c45eb87dd1c9a2e44151823903954e368988bc2a70f2fac31885bb0d6e0d1c5864b3b81be03a459d53758a7214f410281ee9df74dd402985bb0b8a0d4477d93758c7e4e1a94fc03f0a7a14ec04c810b0065415e17c83369cb34a7c4934b0d961a45649ba8bcc961b418c5868e5920ad4e2e96e8982a0af415c35e9375183d41ae83583d707aa300a835d06b1825454629b853b22a12e7e604855d173d4e261e883d717e144c629c853d22614e1e3e2921a961b14f429b90771619453e1088ea0961b1b045864b958576453a586d057183e2fdc5ca854116191f160b981751d35176e2ed87c5062d4e161f59383842641ea9c0c5370a7208549c04bdd96462f5c2058bdca7030f942ca428380e601bc141537f86fe12aa9bec5390a76131c1de537b819a11228d8c30d031e46c49038b5aa6f32fec5f6840b16513ad62f58eb4a3eb14e429d91f4a6ef08141454b018a1e2c029bac585161b14dc29c8b0ca6e718345dc53718a6e14f489d536f801a1faa8dbc111236d4db629b853900f2164a9b5cfe126d30f9c2345367939615ec4e75365817e2b9a77cc3e71df14d8e2e88ea6a6c3361469d823518f53b1e2d88ec6a6bf2ccc0c68b5c80b30f9402c4f1b8a26192c9538fbd1e353f463238fd0a6bb328c2178deea6b737ec6f9842b194d4d66302935787fa1132857c51108a242bc75286cd1dea186c2ee53558a0613da9a9c5ff0cca4b6a87bcebf267e42ca1b0c6470ba217b49a990f706c2441a87bc64721ed4d4e2e886471f8a1a329a8c3dd213a131c01783b8a69f0d1c796503f864a177c1a48e85207d4d36028805509ad4b660ee92d8a4a718d49294f799ef23c9a9a5c6990d854d261b383651b7d211e02a8846a68f065486553458a2613c240cc5fb10314d0e2ef832f0d1131960c68c64a68311cc940533f87b60ef299ec275023d3ae62388eb8854314e433483b70c020bb432185751f1e0a82347c405019a1132178c68f05e141ee29c85370b293a3e1a1881990323a3c30e907aa67705a495c5339853a08ac18553378c0a1b0c35a4e1388e61474709533586aa1b02999c6c126631a7c32d8504a65f024c019532d833e02640d1515b88c2456a568cacb15a148be32e8073008200fc038922e8583197416382c1059907460e893199cbe15d498c857093a709f44e9532b88b2174c88a526b8cca17fc951926b0ae1422e18a901e9d2f3a5c84553298d8606b28fac3df07751f2633e91f48cc7175c3e48fce8cbb19743318506a64f35e42a08d2ea64b15ec3fa518f868e463c337450b880e142a7e2cfc510214c8e0889268a643001454f531f81da039c11f50dd8b0a43728f1c34723c53ef675d8fbca0ab13c482a87a4a63b172421f82729f7f18ac31284d687030e047df91fea6370d1c7e850fb8bae252a1d9c3b321f516362c68fc2a6330f7c1078598a62f1b0c7e351298c0244a286ed0dd09e14c560b58978a6270f741de531184f61eaa987d03700bd48761f4921ca61b0fd47d0530b84fa1eaa406c4550ba214b44068686a61311cc28d894a9b9711cc6e5530787ee17e47d0530587ce095a981c6cd0d192aa624d8d4c92ff25fc55453018a263f567ea84fc92ff06a44bf52ff810e02f2933cd8b1982122c6bc50758c9a1cf43ca907524ce20ba919c3651b4d2f3e16f92ff26022f3c05f4e2d863a38b25e7c7d70ff60a3c32589bf24661b045e7530192de4bfe0d480bea267143c3fd8ea50f26406c0c19132a5fb02dc908822d06114bee013807702594be6364870f02dd3f761148fdca5ef11cc28d8eeea5e71efc29652dda5ba06a4002928f14a54b9625a84b70a0216942af52dd800a4a3c4a046a786261a9a96bc0ff23454a2e2bb882e9dc30c547704ee39dc63cba80fc6470ce21fec770c74d0d9a407c77052658a6e4992868c3152515416e1a490d0a04701a482d46618a6e1982807c6670d65176e2ed9022822b0454807517d837245f21f9c65307e527f60fd89fca5a701e423552b780f2166295ac15523453c1e79a8f0724e54a9611085af1e6911961f38464a1e7088487952a38cca4bca931c16524c60b8a935cadd24d51dc60c6908e897f013402484be891f1dc43ca848ea2db178c97551218b0a422a884c07708c93f8603d8fe0a1670344719456587e21592857c7bd0a59422e2f784550c1d420e2f5860e9ccb1a04333864309ae399483ec15f20273e3c0a14ffb86fe15dc7b94f8981fe422a3d5c5d30f5505ae0b59109017d3dde2f78455254505ae0b580be8d4f0c444a042ed8cd24a92002c34b1d22207c3ca8005044b1f5c05f4005903a1d3479782251d4a0d2c002861b05da1a9c0d48a4485db24cc49c850305da24ba002c81d0e9a3cbc112881f0f2a00141a586a10d8238e47bb86a7035241c27bbd101127529263608e38844b292418a8224949320743a68f2f2516292449f46a786261a9a73bc37107291f5e32587d6955f187c77a4a8188aa184a51dc5132025243e0a9916c905f193433747a58c924482390c45508b2) (ReplayFast.packedGroup 6 0x10845aa8b530856411c59b4b43814a45448358b1f11c62c9c0228159006e1b540328f050dee1e443f58b2b084215f45f64b2b814a45445958b2923fe2cba3f5cb1f014a0634056800d0fd6048c24282a322de044a003c04502b202948a880430a6e14ec003848502260e64036807f084246342c386d500ca3c143c8845d17f62cac477890116fe063405683ed1c762d1425b91b716d123be0c292208b0f00dc01c80350b0e2c4a022d1311739001e0ac80a522a2010c29b8b4916da2e0c22e878d0f221be4022800711de129c5a980370e3601945be804716ce46dc5a148ef8a6e14e48308ae2800f1d8c8618007074a15ec4774b83814a45445fd84b3180d2dd60c18f8896db02948a88b6181b62fc48c6809124712d260ac84e70f3a1dcc5a480eb01d22fc45fd8bb107522e6c5cf4b4989ce1e8c755913f17f52c9e05291510a6e14e429d8e6f07b239048748427072a12b424284a7080e1084414918d02b2139c75587a716562d5401a818d10a60192471c159014a454429b85390a7630248c180eb11c639bc1ec8e4121d2109c1ca84ad090a101c75548e3814a454460480eb230605648358bff009a2c9c598803511c61112593cbff009a02948a88c0901d6460c0ac906b0a6e14ec8c4842116b60e6401b84850db61b545b686f7164e1c6c5c14b1f814a2e2c7678bf522a241ac29b853b1dfa12142538bcb178e2c7c5a4852b01d6108401b839507b22f1402686db0daa12dc37b8b610e362c9c5ba4f898202468a77ec0a51d9e14dc29d839908422c7a5c5c5370a7a07d45e681ff03aa2e2a767cecf1799238e052818d030a2d6c4718b829d9f0294767818d030a2d244718b749d9f20a48b3490196aa425c5bf4829814a45446084827842a3b3a2c3cb1922922c7a022c0450a6e161c2bd8583104e01922c3c0450a6e14e448088290b0e0192257c051095d3aae1e9845d1dfa139a5fbc0e901c62c725cec04d00962e725fac15917952fce9688c2897e303ac8d54ae195c615ec5704bef817e2a1a5b6cc1316da2ffa5f6c5370a7216145604beb800a25da54cc58515312f5e2109046975f08547314ba1a2b245ca5cac00510852c361a58b0c9723053c7c44b7b884e14647684b658b76170c2244b4f829e4b5a378c7290de12b1660f93731819198e1a68b0c8a432b14290464f8c9e198a5a0c5370a76024c2108feb24712c9e028811117412bbe34c850891c7042c253811300fe04ba46fd08d01551ba61ee937c8a8714dc29c8b02895f042474d43afa56202ca1b9c49f1729029e20e8ff8814b02942578b4f014e07161f390c8814f029c5f9852717e1069e027929e814f069c5f880a517e612bc5a7803f0c6218f429b853d014e12140e284ad09a64d341b984cf02b6042421d83af1d362d0402385430a063fe4593803501ba1ba40ea9203172203e49b68159175e2fd40fe92170db51ba67fc8b2701ba00d4023807903ea056436d921723ee2fd22a1c6c317ed07165f8863717da12cc4d681c515e6290429b8aef0bae193c29c8af12686204c374857b0a8507164d685031ff2071459346378a7214ec99f41c5948202a455a40a7834e2fc40528bf3095e2d3c318863d0a6e14f48ce88e316ca18dc2698b2700924e240a98bc311be26b45778a410f46029c76681f5038a07545c841a7814a12bc5a7849f11c62c9c0b183e709de12b49038b7b034e038c78491a916c9238e20e8504834f0614282841d164d02965f984af169e2fbc47180eb014a2dec0d38b6502a24e247558f090e12061c3d38bd717d62fc424f8507172a0f0634c8bd0834f02945bd88e3095e2d3c01f805102123a6c0d38091164e06141e0908717e10f065f780eb02b23c345f541a7895e2d3c084803f00a23a6c04288e317de2fcc2dd85c316821124216919f132e1bb48d481a70f422fac5f840a591c62fbc5f984af169e00fc085920717e205641e08beb0f3a3c3c38080a500a246dc7c58e9a814b12bc5a7810b0c6218f45b284d3014a4582471cbef0a522fca052c8e313f62e8494f80a5164d3e2e042919f16813aae081938902712fae5f78bf3095e2d3c1e98bc327120f040848b6497874a9c27343c197e612bc5a7803f0b76170c29c853b095a4e242598b6517da014444c83c126f63a6a257c4af17852e8629e853b007a4cba5cdc20504b23aaa539c25b050912be7c58f05173641445d7913901d245d45398f5d14e641445d7836717ae0d945f582f901d244e40aa8f8b164e2e84257909ea2eb03dc0798b2716822e8404380aaa27329cc5cd818d1aca2c9a83bc25b23bd41468a78b9a94e72dec0808f8b0dee45d40aa8a729eb30f9c27b4b9b97362ebc9c68bee974314dc29e823520ee2e425cdd051168244e459380871f1644c45cd8f5900962e845f78f05006e05549b8818d17220fb40fb86d90e2a1bb48aecf2708a206ba0e5c101039541468988b9b042241445f582d7230a2d927accbef01da03840738f59175d2e861e18ba09f1744c47c58b650e061fdc9c48bf29ea312b43fb4637878618c431f86370a7218a45f883c922ba3d425d0c5370a722e827c5cf8b230a2eba7c5c0e9173607e45cd804b006e14dc29c81550daa0f0c90b8f8b17e92e867c58ba0a71b14dc29c860d0b1e2fd28c2c15d23094e2625685390a7612d425c8bf126262fb29c3c04b03f6))) (q (q (ReplayFast.packedGroup 6 0x4d8c46942e38aee01042a581cd1b96161447290270afa23fa0e6c58511d50176020807300ea152c2cc8503003e073447c805d11d907361b0801f839a007c17188c90a0601042a589050c92242c3cc8fc520090b8e0e6801f00e601d44158aed0b321e6434382a300e200fc020807305c634d46638dbb054e1a646cd4687839a007c343482b839a007c48586470f323f142ee479980e201bc020804300e601d42bb85851fee241a343cb111165007e00f86870a8a20aa343c071007e010c03a8878803f1e6400f887308f618cc0208687119e232c466850f1ece22fc2a588808d0f21cc3198687233621dc43e46878f32007c323887308f6010434388e111d222147b3854b11851a1e3cc801f116a21cc02186470c6601044408ff70ab215dc2e68e970d0d21ce45a8799003e01c401f804300ea12ac26c84f525e221cc43e864710ee203245cc33923cd22d63cc801f0c4a197c440488591c223a446788f108e643ea440d19b10e621f444085d71f9e204c3dc91208f331e64415c87d035220aa3ccc65b00e200fc021807525e213d425586332335007e00f8075110a23e446a92f10772239c26f88ed25ee1eb43cc879509760e8448492a30aee19ca43cc6250c66199c27a84aa90ef144443c426b88b236120e6c26b039a22f2437cc2f030a32c23a2c0d11be242ea0e6c26b039a006c00c817e839b09ac0e687451eb621da3a2cf5b02d621ba0e6c26b039a02fc13581cd00e601d43a28811216222d42cc853f0df922d613581cd0e8a2044858807100ea13dc27086fd0b0a01c403982e51b651d160e687951d2616147eb86fd82d607de45c8aed117507360e6835710ed073645a824100e200fc01e804100e60a5419f82e518ba34cc6628d0f162a236c18a901f0c8e3b840ab8ee30e8a1fec84a82d90dfa07dc0e64b1580e601d457688d90b3216146d2426b91ba181c1a9822900e201bc039807503da38f4135806f00e60a2a589c6471c19237646e8b11179d22f646e816b1179237e04380dd11be4bfa588d22f25ba0a5c45e4b0d961a23a428c88cc9183230c28988c0961b144c28f88ce95db19648b6427380a6013c2e485bf04e527061b68065235e1dec24290990745238e1ec8e76905305cc14f921a8fbb00d402391688cc7413432e9200895f19fc341833684e302fc4d141a78aee032e813897e80bb144c701401780ba001c07180df10521f748c68b1111a22e6c5988b1b04e22ca41b6855d002e2c540658b170206069c1d3844b22c1069e1388b2909722cba065c00704e22ca41b681a716262cbc25c805795da1fda00bc0e30fba20a48c688d11662037c5888b9b163609c4594855d00ae013c8db801680af001c29b8539008223fc2a08b18802f005c01f84af0fba038c41480df16222e6c58d918d11a22cc41388b290aba001c29b853926e22c642a080570332283202bc6310b76171431f85370a722c94185897f141a032c35b866314f9005e07187dd162e20a406f8b1117362c6c8c688d1166209c4594855d01b618c42dd85c50c7e14e49b8801711c62c94185897f0d6e2c3200bc7dd01c620a406f8b1117362c6c58c81b3000e46344688b31162604040c18271165215741b6805700ba00ec04280170d921dec3879195074e05c428d8b2e920312d409c47dd814e20a43ee8bf084e310ec29c853b04e1238e0cc825b01a523461f4938290a70db41d1482981d203ac59d8bf7232e2ec21ccc1f5040207fc1cc47eb9e0a1bdc9b780ac8f23038c38d903711dd19ae08091be8b0f03fc8df4395878e3b32052c3cb1d99001e05290cf014a001c9c080a5000e0f9429b853b072a108491f84a71de618fc314858722fe41ec10782cb0675161e00385770b0e193c05291510a6e30444e04587814a454429b853b000e0f947798c1113890e6629b853d03aa2e22003c00703ea2c7c29b853d03aa0e62223c0f120ed0e668988b86808b06147844007963e02948a8906b0a6e14ec0038c03008a129c8c48161165a425c5c08475233a2daa022c007088e2ff458f8045014a454460180eb182641ac29b853b234a2d5c01b90c30daa1b9437b8587090a0e6420384210fd62cb22c3c00716ae469458f8447008a02948a88c0301d641ac5ba8b810b0e2d045964587800e02948a891a516ae300c0758447006e304c5fe90c30e2a20a40c681ae888f20a40529151000e300c075906b0a6e14e429d8e6f07b243a42138395094e101c21091a516ae11745968587031a1e3442986d8800f20a400341138daa3c144774007963e02948a8906b164e011447181590a6e14ec0038407073212142538113088e161c36d866b16a612cc5ac466b808a056424285870db645c40c68b2909662cba223c0a522a241ac58f8b270a7614dc00384070732121425381130f220e5403d804511c605642dd85c31682411c05a8447010a19ac01b8b750db22df459c86ed237519ae0ac853716a62d1c59b842b0dc61bb436c803911a219ac86d4791808a0564052915117062d5401b86da822702948a88bf1208e4632003c0a522a22d84052915120d62c7c4718b27000e01140ac8b43168a161c3c886d51e0a23bc0898b5316fa129c9414113a2a22cac25381610226240484b807b010218341458b7296572d542148b588f2301140ac858700ca1e445954b45814a454429b853b2312) (ReplayFast.packedGroup 6 0x14940fb4321864e0c8242fc31b1ec9201e7b78f63100d216619c833b05f60b2e32e82ca907f023406f86f50dee3c3c385871320da05c428881ae906b3c345e1483181e611a2415c42716f63b442888a049047006490e4113806a044a40cc0df0cd51fd606f8bf286430c84192892a8fa31bbc3bb8f27001e0e8a3e6c36d078a0e223ccc1611f451cce01a80dd0d95035621d80d48e5704440ca87cc8d5f1a0c14b8fc08d1f01ec03c85968ca317bc1d0857d0abe1f44218457581a218241a88f9683d300643048669076e15d4859868f03d23adc7a9814109ad177607188ee8b9b0f341ea8dde8b2b17bc3dc878708a63ee216cc7951e2620bc16c8577251913fe22c8f6f0a1e3aec3dd84b08943334c0c68c6e891300ac017817e869306547c842e7807240f2141c65d05360b320a9c153027108c61988e2883ef055c25a8bc31e3e1fda039c01900a23c8a038c0e10856030a037c4c7213a00bc1de40418ca23df492f401d8076102c1e68f9e8033010400e80191171010e98187e08083177400e401f84f6361200ec01d03ee0064485801f115a08c485e88130f7212842bb8041008601bc4828ff711b901be0fb801f115a006448590bd10261ee48f6401d846219340378019003e0074039827b115642f44088795222e22a40f5928b252901be039807105ce007c037828900321b0c6af42318032007c458889f068a191c963889080eb11cc27f403f867a3baa01ec4df1b69006e6b68c59047234ba00cc01915da1a1400f807100de01cc03a91e70b320a24173801b0912223413d85851ab9006e00c807300ea2bb42cc801f00de0a248f3827d003601c4173927d0461006e01e80411a5a315c11c8d6a8033006c34c801880370a0c19888b7035220fa00cc3491f8e0064576807300ea165200cc349050617340378331007a006c00c804300ea05fc357860508d2353401f85048bef06340c18c40807f0d24141872b00e21974576803f008601cc03a82e5245e190425584f5201e0cf47a2801f106a21642fb885e8d5f0a0c1a4922f0c6a1aba395c01f003a01cc0f5929485071a64039807105ce007c141807515da1cac2ca8dbb007a01043cc873318c608d469b4799807e00f40208043197a31446a98d29031a150442c472b80e6007c00e81eb06922bb403a85ff0cca16642b846878caa40722e6c01f0442087444645579b360a9c663434983ee23ec0d4886683ef155c57686870e56416c1a481f7113642fc2e688ae86931a1c82d83490f3220743a688210e62155c57690ab115e479c44d830d25be21623ccc6a50d0d173619891e68aaf1a1c13d872b113a1cac34385fb20b642fc35289031162208432e87b90082010c97585570b9a47ca3a2c65d1c511cce41881a9112d1a1e3438733003e1cac45585ed111a1e6419887448f33007c343888d0bda1ccc32e803f008238a43a2d00d11411cce32e801f007e01041868e29000a2282343c01f113e007c39588ab111a007c57687c3114d0ca63998328869b0d34343472ba016202c703801f0e561a94452472b8e56402c4058e07003e4d14451472b8c8e40144058e070d491a1e11088188bf3131c2774489913a2bb444d4361868e40ca187c5ed0c2101760248b4e803f0174323931b003d017602e830f06c22244576889b0c9a17e21b0c30f00ba007c8f38331000a224a187c89d00bb007c1b0805d11b6122445d830f117222c2244c36109121774458448986c2017446d807100e60a8c18e82e70676192c00f8679007e010c5df8d931986122c24482f286c31a1c1b046fd8c92478a343c6490bf3478c00f45f39c0e0b8a1b0caed00ba23641b088af23ce0cc437e436195da017446c807100e60a8c1738aed00de00fc01e804100e621640908c2d196e08d41458cbc8463161445741cd8bda4c3202ec1cd00ba007c1188649118243720e6c2310a7e0d840e682310a7e017400f86a100de01cc03a859908d61b0401e8043190237ac2058dfc8bbb0a5c91743618462007c1b085dd09b217cc58690548be701c403a823106c2177427a84d90c9214fc03985f90cda20043fc87d31c0e17cc47a8599204d17ce00f8eb30fea17cc19e839b03ba1d1443e45f98aee15ec81388f48bbb192400f85f9119e1a1c2ee8dcb11c211ec891872b11e91a1e00f803f00860fd447c865b095611b423d88e10a3a208a2fcc03f00860fd42fc8ea91f4223e4470865b1e85176670b8e231c490d8600f82310a2617642f6858508b24304278423186c2017400f86a100de00f4020804300ea08c447888c315da197c2ac86b911f216dc2358647112e17b474c827526c2114c4678ebf10f908c600f836100ba1a84037803d0082010c03a868715da197c2ac86b90b9a11ac11888c7112a191c7e185ed1d32204440582750f2a381c9b0866d0a4a13c2118c679007a010402187990bda116463d8d3b1bca302c3078409046247f23ccc89d1fea17b422c91248d0f0d8402e801f118a17b42e984590c1e1f7c703934511d50d8602e801f0d4201bc020804300ea15dc7fb88c511e211ac22c807100e61b041728dae85c71464712405d803e1a8428186bd0a0601042a58071008601cc02e82e312060b9479542e380ba01042a582e30b0a23c2171c01f00ba01042a582e306c201042a581cc86c3191c00f83610bae0d1c51d4361803e)) (q (ReplayFast.packedGroup 6 0x2e1c10081f91a892e1e69f81fb1ab92e0e86c87cc896f12dc8c0844b07512dfe800803296a719642f192551ee5242e6ad8dad0c1a36da238c4711e351ffe238890a8e971d2c0c887fe871f0e3c01945db8b0a176a437caf712b60c44495474b8e9621ba588c185030630ea3e8c42f0fa125565a98d24929f06b448f494d878e10a43e8494ba61e02aa45bcc97085635fa3f6d35b085a10a46504237879a002200dc01b046e22da3ecc2cb06651ea628884df0f524bda3c9c16b13211d0e28989aa8c7719f411085f123fa4452248c9c91b750afe0d384910a06069c16882bf251e24ba15fc1a70c7618d431f8641057e4b7433e928f0ba6116449b890d07ea13fc49a92f1050a43cc49485f104f644545d191fc892305ac146d28f1265069e14b897b0fb226044a382a30c8218fc31a828d0c7612444b885d308b225e41fa84ff12ee1d0c439897d0bc624b413e81a70fc61f843ef8f130efa381c16d840d1d220dfc4c18913172215fc97882b7057e0a1465e41a784fa174c9858b1124fe069c4b94743925a11642e988010ff21ee4703930b222a3a444b989451ac2260a248c2970fb226044a382a3051a25ec281897512f21f5c953864b08e219ec3fd87f90fda3a943c987430b52124416d87f11721252618683608fb30a5c4a38647258e24b230dc79510e50d6612083588c33177c10d867707ee17f430c87d90f5e204c777861b1f85186630f86191295251e19f92e9052e0cfc5bf8635068e466c4c14807929e25444a38949129a201c4aa4b8187c211aa5bfc33f052e244a5bec2b31c992dee2be912c942f09f450b48dd91ba22825b9c5d30f721e042068ffb0c1d2db680d8e751ef529fe32e8a7e955f19ec22c83f50c261f847528aaf05c10066027801896d70db43b1876b189e0e92137c3c7241d06de0db81d2813f026404f826e96d310848494b6781ee0f849124b6182b23c2a5acc4070f212d5e2a7917d0c8611ec1ba482381e6013c0b28822828b04440a24b55837a07ba5a9c5291a45278e72c89e296531a8451f8b28818b3e04062808108d52ca65948a44949726b428e89b6948729c428e8a74947f290c2898517147d290e525850f148504b6016812c9677116459d4a0181e2020a4fcc9f91402282a5a7c0530412020a5a4c18319b92d1e7178e1c837306e40ec4b4599fa190c7dd817e965314745204a918b6e16c4027805508992a2654885130a2e2a22548ca8f0a3a2a2a546ca971522143c5464a01a20a280258acb29031e2c520d8c1b11bf52d0e2298a689683263422989969677114c51b4b3998d606346674b378c6a0c0a597c239140b150449d49ff9a16348c3068d2686970d2c56c49f993f2281428789fe93f3145c28989f8965b14a42938df8959716e42d8924e93db27b46798aac93db0d2c7aa45219596148244fc89f0a2627b2595d203240a05fa568c07d09dd14862908ad115fd098e1318f4f0b952ca66328cca964f0a640ea4a4d8d8249e249dca4d035224ea592c1dd0e912c7e281847e963711fc6c3459d8b3a3b9258cc29f02e60c1258bc10b02f12c560c88c309623174c22c8616948f175433d821b0be209e430987e11d4a291c17048a987ea22a210ec325043a3a3a586c07f1fcd2bb6107821505952a4e2e9845921050f962f08e8c872f0aec89e437587ca0dd41cb4a3b88320e4a4fec0e72481256628986a28bb314642ec490b91f2144c7db49098a263872483c03702aa03a4365490582c6128c911490182062402481c3551fd923fe06e92d1112923ee10582c691f3144c7e948f587b610ec4fa48f386820c5618a88ec91e3196c25548ef8ace38fa476c5d104f63ccc34648eb84f23882474c0b70172009c81448e78b3e13e2175c34105d52176473885c892711c424948e7835223ca472c699207523863468e7525ed1e160f881f3010200c41dd45f5874217d428d83f708e61e14218401980323be246ec0191df51f1600c87c4908f006442348db8032449a2d1c0190b45236600c90168aa700642a946df80321b7a46ac019175905f600c817c91a700646b148cf80323f32466c0192091232e00c8e2a9193006480848c7803240c2462c0191ea5230e00c8f569183006475b43ff80320ffa23ec01908f922fe00c8e9a917b006472948bb8032395a019c0190065020e00c808291731a0c0bd48b798de08d469c4877905e21dc3fc48b58d022a4a459c13f034522c610b91da8cab14bc32a828f0fd922be00c83e71dd122b620c91e49157143c4ac48a9868e4c021cac04d072907de1e981f6914f19ec75c47eb81c61faa331c1630cc522963209252914702fc990481983062062450c6831fb9227e3508b7a913b0ff48ad489b8c124c72005c14f0015035607980d490a70f1442941cb8306072a118c65d046101be1ee806e912f037c614448189024a1a44ac0dd25fd224e32e8fe48eff19743bf42c78cba0b1a166c65d05990b2632e82c89123197485246278c4e18a43158625094a04c2179c64d05e5223632e91f887e719dc1f94885879627f23f7c67b0fdd2206334912890fb197494848798baa440a43bc64d21e921ce324910082471974871401d8ba64af2007d19f0a524b42005c0ff02450026205800b0dca02b4004800f0039153632e854c872b03ac1ca4867881617723e8c14f01fe12e43e8917683ef) (ReplayFast.packedGroup 6 0x2fcc36190e500122c9c24d86991ee61d2c30b85da964f074c5f986c321ca002476090d30d32140c3a58da51ab92c560e98bf30d862ea4872865b03da0a04869849b0d3234dc3a589c91b35176e489890d1222176c49045cd857e3ec2004c47f001214ee0df86c281af2f1c6158191197d002624f8d7b03a6035c59384851a7e127424d86c30d321a545d490e518a2434c61785cd07ba14ec601819701a207b40f88281170e2c546ae8cf30011300e30286811a8234fc59781a30cca34a22e6c1d301ae34fc36190e521a630bc5938ba918a21a6424d8257032e03440f681f1050232dc5c38b150b99035e06b81d3164f392c5f980f7164d2fce725860508923cfc20280b681af11fc24f86c301ae06fe28188b081af074c87290d30d86196c5d48485092a126c281934b0d2a1d2c5d280d702be300c91d81ed1a5a3dcc4e440d799da2e943028681033a067c02780d10d560d54679864301ae10fc36f886f19d635a42948c9481af067402780cd01ae190c0df85ca964f3d740598027164d2f1e0c6818f18a510060ca902e83a7074c23f40a38802028a5aac29725f9074e0e982171af602e2593cbf303392bbe2f585ef1331074e6bd849f26962bbc2ff86651f5214e445881d30cba1a0424a84f50d862ea43bf81651bc63652577d0e521a64d2c24d90e503a619745938d370d8528c61898327064628c2513d32d02fe067a3f5c21521a5185e8698b2683a7127c0e945f799a217dc0c28c2a8aaf063462541d39af6074a17fc91708a6245209ec7eb0279074e6d985570d561ab457790e511621a045d48d95144e2d54361865b0c2e12546a582ff03a62f1c3214a278d861aac356868106aa2d5430bc65b22fe378a2abd0e51e8222c457781ed05021b0c32d8ba903da136424d8d3719da169c30b8557144d30d66238c35030a32ca623c183031a311a6cac74b16a92c9e59382c88b9b17346ae490b864224fc18e896c8b9b30cc2e6890a962b377c58a4b7fa21e2c645bf4b27964e0b126bec2f9067135761428cec9a531a0467e8d9506f5035e31f863d01ad279e46a82c8854f353c1538d2893cb27944f3845313dd354e1ca8d5308892b461f58ad10b2d332e1e383d51af9242e7668717035e14a448540c1818234a40ff8d5c94ff29fc6654ded8ba223826f1c69506f5377e8dc8363214133462fb8cae98db49dc636818d19a137760c781911869289e30b8a270e4130e60c18185187136de65e8367198514ee29d85390b860ef43029065222536ce0b2916f09e9369648a8459123d2d564c28cec901b194c4064ad3840a2d5255cccfd05f249a2390c72115a61c842298ab89b37366c1b38d5c9b2b0d540bc4d938126042c0bf4d7b8a061b0a6bbc083240a3cf4143817e9ad70d540d14ac18b0a15f456049859682116422a8984877f0f741df44dda06a137427a4d2d9a5a3572021c0430c25358e109922c944f173c324911d0f4928965138a24871f0e3c7ba4d61868a35426abc27b14c1354e1e883cb1bb935166cf83631b2934fe0af921296eb05545ba4bc7a35a169c5e34c8d809a012c0238c8c9a770fac7654d379ee60fac6724d358bc648a2619c037007600d46194ccb83a6429c66545898b121734699cded078a378a4f3c9e513cd169e77684550b4d34b61b28da49a1f431c7504ba98b222ea2628c0e918a12ea610b8edb09e92e2617f8642965f095c1ee8cc4963b001c58e8ba9176a2cbc5c44cf3a58a283650d827b04fa284c27f8a18917f16142be8a0c8b9b0f1c2e6445788b6115c4f340d7823622fa048c0ef0122035c8404c8580923212676cd9506ce355a4e9c27b13a533962cb858f041e4bb2662c6050892095c20183bc872b03ac0d787150e2e1b641ca85cc996f012465b4c2381d2308a64accbd00be03fc37a91bf0e0203ac3fb8d7b0972360a617c155185d150617a8642846b0f442a08c95046930f613e8e0a818308040fe8cc71a69017604380350db203043728279015500266628cbd00ba002461e4ccf81b611ac628400980ba002467641b983720764665c53d0c85331e0fa912b170d33161e683d51aed03063998f0f018132de026804b19c932160258047190932c60298205010532ae3f586d4992b32543724b2d8a5214ac6c341b1965a06c264ac76b071531ae2dc82271f49185e30b8b0298cb2ef45dc864298c30f341c44c5f81d63612500c04f140131766858c5910ce35e2052cc61014a317a62bcc571bfa0f2c6f74c5787aa0f1c6fa4c55841608441624c5181c603ac62a4c31918238ca4f2c45908aa2792612c0e301d6037c6124c2f82a232aa616c04f01de020a611c0df01d6325230bc5850e41185607180df1845166e30b859b0c29286e13e827b143530a613e827b1429304e32e8aed1c8a165a605c27b14252d0e1b38d9c94c329845a18a62980f165c9a98082883310648b24c038d02051c3558f8e846b08d40584a05846a28125ffc1551cda04a206bd19b01ad2ff666f8bed1a01223e13e827b111d029602680a497f703cc5c04bf781ee11aa5f9c15f028d2a3628b850f137d2a265448a8c97e3012401b805d0d9612143808f5109dd2fb627a84f7095a2f2e2428bc58fee412c02f4bb187ba39225d6c15f09e92e8e2568b9c973f16cc2e18424973b10ac37186f310a52e6e251919c9717197415b8642970f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3202665c4c90339331e9198cc903322fb46784cad9bea47646f54cab962637ea1d7c163075d32367e38e790b6200b22e3c5bd0b8e1132642c9c917f9317662c8cc10f22342a615c0051259309612b84c70339308e78185dc97ff2ffc0ce4c13829e2fc2601c6690b252ffe09f84c7260a13da451c8a326c92ea664d88df18c52e569198d5e970f33bc5c88cc08f0b15a43c24b7581e64da2260c25716ca1302597c6670d81030666380c0963f13240d149e98d0640523e2c68305f61f1432140a58fee00dc38187071e0a09fc13e89e901492c4e5898b1f133a144c4ca4b1f8a2214644df4b13938e265c28f89b695732ae4301835a960337ac6158d7895f3423c6544aeb99aa335c66e8cad0972214a546c9ff0e3617d238ccccb0e31292e6c284291afd28fe3bf8338944b37ec77f8d8c9433294c13c8a7a93df2ca451f8a5293b72e54434490392e242ac4ae48b195d62be45808b06861f3a4474a830e8fdb2afc55b851d15691d0e0aa81248d6b09ec13e8a188c2701440ce882c89bb13744e38a8d136913765258a8d0e8510060028978872b2494493810f8ba2043a162c2c5057e0b2217fd0cd0c25060622c8a12801311fc24f8008805b0fac925858e803f3c1462e400980123f1c0c0801f241a3fcc037819926b2304a00fc009030222c426e8009003e06047e3815f028e009c17f8009003e06043f686b511624384611840113fe17d4016924319e500b600481811162007c8708fc7077e057c0a3802d03e6323448186b5184600bc8b183950be9240e0c0815f0012007c3f68147004e100435a8fc705fe0a9a1cacb87006e05540d6839491633d6c7f947ed9ed63fcc69f91c48edb0fac74042699ed6094c13442ff8eda1a3c05a4181803e00247e381811c962cbc20e88b08303007c35a8181210200247e383bf05020bfa35ac41d08c5124624889db0d6709ec2e644918fda2c4a17fc1ad13dd0a063f6935d26b506060048f5b03160a140c0418b82ca4394172418180122d0c00f818b0012060458f833883033d6c1aa81811ad5099624e92aa8317007c823801f242206720c0d20d21c1007e0c08ff308fe002400f81811f8e1db42428f5b02be051c01681f300de34fc87284f507860f9c1f18d4d0d6a41740cc84dd184a32342fa8b8716ea27fa0c0c47f003e06040048fc70eda140c7b4818a830300247ad8285030200247e3801f0eda11fc8728f6921a612420c0c18100123f1c00f876d19660f9c079847f08d2140c9068355032e0ce43a541819ad6067430a80091eb63f1c00f876d080e11fc10b90e5090a434c0f88489185e2e1c642931326b24da459385f51966315c01a8caa803f2ea4458801f1fe60bfc00f8c5100123f1c23f821721ca0a04242849b0bea32cc3598f711f2a02649068ec904ca434c5c3818125124c4a0c0c485196e06042c492b48d6732cc51242ff80123f1c140800919663f1c597801f09b20bfa0c0c0fd01fe04040c08ce081cb03940738d84837f34cc359401f88fe22c40048c03003e127424d89031eb63f1c5ff83eb1d0234ec2c78621058a492c24485b10b6e4c4c35a9147032e06fa5ffc0091eb60a144588009003e121462885f5196606b45a1924317fd300e00f848500123d6c7e3874b042e0a0426e91db144b06b419acc510bea19ac4ff41bf803636bc5128d1b037d007e0048fc7003e39cc90686250c6a18cc1aa83351806065c609c8b1165d0cd624d83eb19ca0cd2601c0091eb6300c151821709ba476c62885f519e627fa601c01f001234dc906433598260cd2588cb11180632d200fc46300123d6c7e3828109ba007a69bc355066534ce35a8635205934b66f5840b1901348661f818d195909be214826e9a371fb46144cf3835a3862676c9d301ad1856074861499d706440c78c3a955305540a88cac8c830f441e58de08b7f055466440a3955219042df85c10b62126c212837d26d2006403380a311a92aa68638aa8892b16ec24a4cd184223d0265ec8d50599062e0c58807917e32040c68cde803f32cc4038985003d32ce593818d0be9125624a8642992b32f4644c18d18b1312e0ba829d006505de04982fb02ed311e63d818d19b10e561ca84451aa634ca568cd21191210ac68d476d87d62b442cb820f0ed930e648c816b122530ae3068de4962b434449683251301185e0dd81ea8baf060c0c78d168abb15746c742a793fe185c0c18b14837f0a9c65e418b837e24842eb8924831306240c58c6e980706346264bc79902337c3c88d2695ef3404677860d19f515766a1855d1afd288e57b83231445036612d80d896872d0c6af4b2798b232043068c7a8aaf22fc61c8557196917d66608cdf0c1a336217fc91705fe247448d85f5124519869938d8e84d704043c8826b237d164e19d83390cc21dfc14b85390b252c56660860d19bd2c4e66c81831a45164e5628aed0b25185e4ff818319b1176e18383388b9b33040c18d0a8a77127424a849b173e190a0dfc9210b0a06fa15ac2b51f61074e130809c837f247c48d8b131249002623f849f08fe14ec23f8009037e074c361865b02f63a8c8e1821721ca434c24d86990d2a3af44498f9503d648a412b8b2f204a0f743328e1e837f11fc36181bf0d86439432d81d317e6176c1f582810b32178c24a849b0d3239142ac874b0b99176e58a833d03a6) (ReplayFast.packedGroup 6 0x4dac27b846b084e057c20d8415013602945ff861503460be4283867f0d3602be02e84c508720dea052c05b26964dac1f38fe108d6105420d840709ee057c0b2814d204e109c86490eb095a10f421d8fbf259a029458885070cfe10dc17e926901fa348416791610e0e1ddc5758853031a31ca052c9c90149026e02d83e721d643249a58fe126d613dc03e806902ca057c04d846b082a101c81384270a0e3dcc04ec8bf0691026e1f3846b082a106c1fe809b015e22e47ca8635086e228463587d8813710f420a848108360ff4283867f086e027404d88a1044e231401983330536046a052cd8f1a02337c07480a480b7016c058849d0936127c09d80e509922ec49a58a25028211ec24280c1208e095c0bb89e9256505de2fa815513fe0a9c5468101107e261465140c1944a12142568c510182064c140805c818331446598b270bea055401b89ff066a09ac29480c0827702c424f847b093a121402d80e5099204ec5128265208e0ebc45c8176875f17d40aa89ff054e2a34080883f1b4a328a132c13b164e02c424f85f501ca121402d8c511966432c0aa8037176227fc6d280c104d504ee0728bb1016211ec24e86991cca1ae2072c0b1093e13ac274805b269603949088c5e81cb02c49a5867515ed030609d8dfc8163141402dc4ad269603040af91a9176202c4060815f09ee0f0c7f0805b269646a42fa80370af228945d88407095a05547ae82a704e214a45808d851bfa37bc07480e4816313a405840e584020b9a02dc0c117624d2c8d48a25080e12b402d40c1a6962bdc02484ad0182039427484eb093e17d40a787f717da1c1c380934b08422c0424f85f5006e13ac23d84e9095a02c41538aa9098a024c0748265090e080461040e5a6962bdc0608fe1084201242568151075e17d401b87f70e0e1c045808aa901d209fc24340c1a6962bdc02484ad164e00d436b84850936127c2fa814f0fee039458087030e0e1c0437b8ddf0546121c0fa8f410181121e24386ca8daf4d2c5128b2715ee12b461192070bea32cc1388b910a520a8c7c68dae8ceb13a4275849f0bea32cc5f64265893a27a4132457989363b12173c04d0daa01943b4877b05cd01761c0805d18b235fc6bc8579192d0e066408df51bd615e4654405d98661904100805d0702055461d8cd5190615e642980870de63c9a1c0cc910db238ec36586ed0ee63c9c4298c9e80bb324466b8c75059e32840aa805c8693320466f87711951044e0aa827f02250b9e1b68c4f074d0b3e66b818d18e904ee100860d1bde430c372827d06ca36bc8aa8dd7069227fa058cc570bea055401b8a25080e016c2108b01016236145258d8f1afe03ac2948b6b255d02c62038a2501d202c46fe8df50a5210a41c040b1880e315c100860d1bde01344e08e4b0501016e62b85f502aa2c9c6288cb300b602c46c28a4b0a521c6202dcdfd1bea14a402d40b1840218346f7804d187902be45c841b16ea10f404c843701aa0bf426b862b0ce900460a88049198231646c78d790fee038c0c683d10e0e2e1c1738bf1054634bc0fd82cf1a850036074840721d600346408cdf0fee06343818f05016100360748151009243ac20a8c33080e0804613813b187633541e886d70daa1b2c3948f050ed21c0409c800d0022004c05791bd070e09e465c85791cbe079c65d413b82a201243fb818d0e0e04ec6394c27840203a40a8804921d6101c20a8c27187633541e88c3c984f080407481510fee2fc438183d11e0a31cc058c27d01612aa66c28d8f01d60f5436582e703f634bc6a18d5f057247a246fcc271552321c46f8d0a9917476c079819c98bf0a9c2fa8c8b01d2317a645caf7095a1fdc38386ef02a201244ff8c231e122c9c6459047185a10840fa8b0117e2121e24383d11bf9322e6458d85192e11548364c8b82a209fc13d8bf1112e116c6514c8799f2322a554cce11552321a613cc3f18b231340a8810322c21c1c377827f04f630ec6408bf1112e0f2c6138d3718e9322e08191610e063c142ee840723b6118c07984271c31237e0a8827f04f609f46938cb517e2237c1e58c8b1a6e347267cc10322c21c0c782827d22a9321e2ee86e11e1e1b9401a8d0119de0804861827b19f222546438d3788762dd2611c4ad13fe308c57b8151020604e43818f051a6e4552611caf702a201140818c23027138a602287f7184711646114e2582064582711c3fd2225388679082569407280c50841bd837a39c24a3c985128e375a70bc3eb09d6197c70b4e1f99ba2fb467f4cad884e101c24284ad1ed2409c45f8cac9c3346cc64b4de7a04a379c2c74e17805a2d3c7584e0da36632a26fcc58f204a431c6f3c2091d613796333868120f927c605f89f2913f249c0028912905720ac768889f13e1378e06f81ae846f191c74c40e781ce08da007c0eb001d312e0b98c4a9203081474f404581c60112050c0a102fd23ae0ac89008f331754475410d821a1e62399c0470e65378618f90429bbf053c6f34a3b87c228ea240c403090136ce2f8929a9b37037c8ae4d9588e64b92089c0e3022520364938917123e14644064d7b95b2114c55f4d53923a249c289891e901b245c492891f101a244269bc27d1b0927964f28dae82ef190c67e81769a6727a40bd4d1b84ae130422480550dbd33ce04a80b295f3109c81389c915f2)) (q (ReplayFast.packedGroup 6 0x2d1c50440438ba2010a02ec00d07ce32948a084c30992057c263805d0cfe02743218f8f114a0ff4263809a813b196c27b405d80ba027400683e72282482c35f815f00a2131c4698ca5082a32b427b409d801a0f9c8a084c7194a0ff404dd0b305090176263800d07ce32948a083fd050a016e12d8e32802f17b42f58a0e801b4d2c006805b158a0f9c8648007007612b402e8017183e2dbc5ae839907a201240a891a080bb003402d8ac507ce001c01d90cf0b76170c25686e9235241942038bb9183e2d7460080e9073219040aa82e680b700341f5915280af11646bd4011878e015a006d34b0022003402d805d093a126c908809b0cd202ba04dc00d0022016c02e921108f60fac87590c9095a12744f4849b090a024c20390b702fe4aac63280fd02222d445b88c0f17f203a48b0804902a20f3438187070ed23b341c581f50a7e409202ecfe11eb9016e008800d07d6432402d849d093601741f58ce50c4234ec42c405d80b61274006849b191a13ac23d801107d6432433489e900ba142433f869d19fa190c1bd817f0c06180404c846301f6480c199821506b6044c4a3405d8a060ce202dc5050022016c45c800d07d6397403e85970cd2059478090c90bca141c34d805d1a82180c04d405b8a0a00341f58e5d00fa165c7e3866902be01a47808fe100221794283867f0d3633f402d85e5265a05fc46d82fd1caa390c7a6405b8cd20be455c4011a6960034008805b013a126c23d849d07d643ac05180a50a1219fc34e8ce50ab219a40608642814b42e46f389e4813b016c24d847b093a00341f5801121d643240e9405b8a0a00341f58e5d00fa165c00880a32192392c87581651fc2108c283867f19e6158c30186010922016a00fc82b1839004600687eb001a028c052801107d64324107849b095a089c7a28c2f18a230cc04e81bd08ae21fc00f4227801a028c052801107d64324107849b08f612742648bb1044e33942c9422789d611ec1f589e51d62220412b80c9169d083e24d847b093a0fac0e9c503180602be2c785e500590046052847b001a0fac00880af08d6118c176868e815f37e427584ad0a9602bc15c82dc8023003405284eb093a028c2648bb1002204ec23185c72025004624e8de51bf2126c1f590c9080e179400884611c2d0296051800d014a074c28241ef817e2aca0dec09d08b206f20e9c3eb1cba057c0b2814d2192101c25689f1037a05dc61a41bd83de33c40248c51013a116c13e827f1c16318a052c00d07d6397403e85970cd2057c7808fe101464dac8ed90891d6218042f280a509ae18e40e98e54814b4dac7f091db001a0fac72e807d0b2e18048449356814700341f590c9014643ac052849d08f6126c0de90470a12332c33f869d0c8603042ac859900f202e20dec49b08f612741f585030846300c01640a587d63f8472e850500fa057c21185970a0e19fc67986030c02351a051c0a3014a00343f583eb219213ac0ce81bd1e8a331a0f7ccef1a1631640f78cc08147141400683eb1cba02940b290c9080e3d1405141ef9c523612052c00d0992057c72e857903de0fac0de80a5033248ca052c00d0992057c72e857903de0fac0de90c91e8a02920ded0c90b7e12142fb81bd1a16363462c8cc1199e040438d826b107e04ec64d41efa172398415c82af0afe16d47cd41bd890a101c62e41778a522d244aa400f811a003a09dc0f323b5046e0c68c62822748cc072cc891981036e29481ae8183083c15a40a3895a028c057ccf118c6321c68840a3895a028a00fc1af088a1c4c13f801e814b09f413d8ba8814730bc628809d1b7214a40d787110e261c047828cc90fee33844fe8c3e813b31ec67d8d8519f2348a04dc09b13a63252008c4c70021026e4a78d531b71017645c926080b7247c48b84551b5d00464158de91be60f1466e8d8d18fe37cc692804d0225003602d934b01360034231842723b603cc06d849b07ce432487584ad00222ec402e401180b64d2c04d809d001a142434e867f08c6109c8ed80f301b6126c24e83e7219243ac2568c8b03460be4057400d813a026c24d84eb08f61274242934b00b60f9c86490eb095a101c7b4801108d2431c06d80a30cd202940068c3f1a0233bc67b8b711a4208d453f8ce2801b0f9c875800c81632c4c70f40a58cd22ec42b785730b7a06f424a40a380b64d2c04d848509d6126c04e8f6900222dd4863841b080e11ec24e83e7219243ac25680a3014a13240a0819513d205fc807802903de047c3058d41183a2cd45af818d162502961f390c921d60292008c40707ce432487584ad084e409c058861515f2017426380108163101c1f390c921d6028c0c980a5990a0046690800d801a0042051cbc71622272204ec09b2696016c1f390eb013a476c23180db01e6109c81380a3093613ac86488bf095a0e0440384c717f9028e24d8f730a11027604d849b08f612749a5805b07ce432487584071ed2029404e80a31a66199c33488bf1056380a051c05b07ce43ac864934b013612742038f690a06126c052809d09d602c42648bb11ed2101c24284d901824a8c2b78b11101a16f405184948163016c1f390eb21924d2c04d84070936029430a84eb095a02c2060c8bf178d02c61f38b1111bd02762139027013902965ba843b1959026e9a5805b07ce432487584ad1fc2) (ReplayFast.packedGroup 6 0x2bf452886a5069e09e423985d5103a0c3c32a85771ed22c12194c5ed08722a2422b8a42859717b442a81cd05962bf45478a75156e0ca481c44e99b9a33d425a8dce8597147436982ca821f043c45142358ba61652087c4e9021e2ab411a85ed0d462074752850308b513a6002820e89c32ba457d872f1599130653a8a7114d205a49a044af94e23b5c57843ed9e6a29a2087c10f041d0ebe5858ded15b102be00480ae87331ecc77392c2872b2bf428d8ad685f72a9428d8a9c846f0d1452d410f800a2a8c5558dcb154902be23f80af021e271c4d6820b8bda12ba087c47f015e085c872849f0a061b0405c828b072902be05780b1938e26b44e28dcb136d02be209810f042e11fc35c80af016214848728509093e0ff41058ebf08362372105c2890d660bea087c167021e3c5c323868b10221e5423f84d90a1219b43d285771ed222c2057c20b015d043e11b810f082e2bca173ce0709e108de57a8b0b15fe40e423990f08417082c323831b046d02be35c847f015e0ce41c040af8d7213640b380af07ce43ac1d78f17211608d2057c0af0a120ff475f839906720b9a1ccc23505f60d0478b823505f6191c1f640af88fe127c35c82170a4202bc7ae8398895f140c4db930d131912561a88950892309d47438a18890f334c0c18d1689031a643a5432b9b6e060c195445b95462a6c77b8aa488af0d3c3298a54887313c440e86cd1ffa1b4c547443794ea40fc52244238f62205481c44178bda119c351835b15f90fb6110885e875f481c0574399969234921c5c38b167102c635f8d25030602c21cac0af01ca09f44f7438b8322063c61b43818bae127c669437d8cb61a7a1aec9ed1b7d0d6e2e88e84869718a431e937f000d0d26003837f173d0cde31f937105990cd69a48d6d06c635d2195cd0506ce343217ecd9706c6368217dca4314f50bd61958e6a85cf1ae46e742dd821600ca167cf1120d90b2e9868abc85732cec51a42b589c2137c4cf41b7a3d206dc85d42af80f64ada153c57d12fd09ae27084df14d509961f083db06f907365228a41039a28d212ed1cd12c1096e27085d8843b177c10e425594622c52129c07f221108de5518aad1c262a9211acaa11559082e1058aaa844f03cc23242138a86499204bce4b016e3fe404b8448841f4b74556420b800a2c2a0e9cabf0152294a0dec00512f5044e08989a882ef1794914411382d6260a06cc04f00aa095a067c355201d02763fe87551e6d01760d182f90339015e0d48986802f3ef43dd400d801a005c02b805d01f613a434c828526e218c431f8eaf21920ccc86f82ca80bb16ec3618e7880af14dc29c86c124ca2c0c0d48ba0802f003400b81130a0649bc34c805d0cfe13a423d865b0d3a126c06c8057204e127c7b9809d01d630cc2758485084e074c0bb804f01e2095412c8a0101a2033c8e8817d03ea16240de81791dbe03f46178cb71d9a1b2c37d877315d6201c092417784ae13140bb41d3850a00320dec557090a27245e38d2d013905de30484c104ae346c22483b715a60ccc17a889a8237046c6644057802e003434c80571eda0a1202bc0170226126c006867f09d211ec32d869d01b23dcc281926f093e1a6402e827502ee015c39085ed0b0a19242e7910682ef37ec6238b1281b3084c3b68bab0cd2156415a864281470d2c54e409d9bfa31ec66c818d1391007e1f6908d1129005e006811309d613a400b8a010416013c078817d003e481c42c401f801a005c051828504aa176a00bc01f02261b0c792800d013a017413a8257076e005c06c82371e7503660068257076e1db445f8f690a11028e00f86c31e4a003404e9067003e044c361800d013a109c02e84ad04ae131c1db876d01461422052c3b10065027600f805d001a029404e8e20814b003400f809d003e01746be8c24803f00340de801f01b2447c76a85da803f06f400685070d860c3400f8e37014a403c415839518fe0634058c49f19b9029617c8e4f1cf20d7200fc1bd0a0e1b0c274830d003e403c4158d25072a060c8648cdc803f14240de800d0a0e1b0c27584e900ba12b405280f51ebe1f1c1428cb1067600ac1098f6d250a19741dd801f0502028a052c0a51cf213ac2748485093e127400f80b1105630d40bb8ca71a4a206466e41bd801a141c27584e9037a013c0788a0102fa082c0e9833910b205cc84341d3801a06f488f8a730bb506f600681bd00ba141c2848e3708f6074c32e8d7d163e27a419c41d3895e0cdc82b82fb163e14ea0dec50708f6332c51f81a11996141c23d849d095e150419b4113801a03ee2c88fe11db613da00fc4c9003e404a02bc0571af6115455840c18bda474a057ccdd031a31fa052cd4d0936141a02ec00d07ce329402e859107ce4d5204dc25304ba172a02ec0a5001a0f9c8a0809b24161afc02e8ca507fa03e418680af087610f407d876d0b2213dc8ee862f0ada105c65640af87ce45049058ca507fa02bc07c844f018103ee3348eb12222096414440c1802e1afc13a8043110e280c0be8db8815f0edc300844c814b00341f39141013601740d1809d81a20a1204dc00d01361afc355828520320ce204dc00d07ce450407c89011d62113c13a84d9013a026a051cf69117e3f8c6808e0d1a4d026e792833d061a026a04ec00d00ba35f471382848137005c0218a031422))) (q (q (ReplayFast.packedGroup 6 0x3a0c0d58ed712a105de0588177015e0b444bd81b786aa4cda0bbc0af135a02c40db89970bde07340bb89c30e5e15f474187e31d3a24e20bbc9b70a3617fc332817704e107364cb89c505e2270c39786470f9e1b34209868a836f02bc4bd80af05a105de28192f7046a2632057c0b1036e074c1aa80af039a20dc0f686350c6605dc7438ec10b22484c8f74177817e4b1414282370662399c58c910f060a16e4116816702ee2b8c5368a3d05730d144074177a58a140c0bb82fb24a20ae496084ae857305dc17d92510c221f8c3f087df1d063a9439a82b908e649d451a8a630fca2aea15ccafb1dae29d211bc0bf05be356c6a882b9046e0d1453642b9868a29c211bcd59096a12cc6748d55225e390447841cd816206dc0e98355046e49e47758f5b017e4b140e6850315c642a45438177065107362318285258a05dc92882d517762edc6c282eb14c20ae410d81cd065908fe326922a846f02c40db81d30ec20b6c05f823f05b602c40db823703a50bae0bb867b15e22b1c53882eb14810cb651b8ad5150a175419442eb87ee14c490442d595f615f41ca423786aa1a5434c85031632443c11b82eb1cce4b14116817724a20bec30887e30fc21fa47418ea50da212bc97b82d485d70d5411b82df05d62bc45388f3115150bae23182eb0a36368c6d6834514c10bae5348ad51e622a1216dc0b12592074a16aca69146e0c8c7f4423794ea09ec1a28acd08c62adc2298d9f070a35ba0e9c2eb016206dc16a860503a61a0416d897f046e0d5c2a280d10c6228bc9158649154e47bc0d085e3264508de2be823714b60bde73d861d24910b6e0e982f70afa41c40b48295067e4b0c3a8874f0ea61f4c78987950f620b6c6ca867285ef4a3c52742d585aa0bae551928f14810b560e982d512fe2a742f5857d0e5e3a0c3f18e9d145d0b560e982eb02d20c4c17b816908e60b549478a3685ef11cc56a92b90a360fdc7d742d58a360fdc16a42eb95f613842f5857d1d061f8c74e8a4485ab140478e872e847f2b6c8548ac315c629b4397857d1d061f8c3c141d383a62a8c0588313052a07b41ab82eb14e1074e058866503a607b42a2833d047e296c13d82f705aa0da217bca5b0cca17fc3af9299145d08fe189823f1c621d64962836885df4a3c50e41d3816206dc33285ff065a0d5c17786650bfe074c1898399047e146c3a882f714d10cb60f680b085df02fc1c7839908e60bbc54f832d14b50bbe11f82ef0ea61ec42604399954a0b6453a4395959a291454785ef0baa09f43269106871f0c4c54f8a9d0a06116c54d8235846a1eba177c169068208841778e050ea2167c13d8db2865b11cc19687510f5e0bbc7778a9c865b0cb43d98ee705de2a7411a850315350cb697b82f7953a0d0494c8a3685c30c4c16cc29505d508fe99d823e849b0a3c16c420b87da2a720dbc0b1049a0d5417b820b16120cb414b8a510baa4cdc2f5853115fa19ec5798ad707ee1cbc3e78ea505c24b540db432d8afa14c457e867b15e611cc43b8a9484170bdc058824d06aa4cdc10542fb8aee15f458188f7071d082e2e886470826082a17bc0b1049a0bc61aa9040849b02c41268aab05ee0bc453c8357266e2bf40b48399036d0bc6783931716110936058824d06ae0bdc99b90410ba2191c105c68910261f4c40891190415093605882f70c8e093452d85d10d12204c3e9931724e625fa126c6470ba21a244058ebb1c620a54126420b8ba2191c2708af126122b520dbc20b036d093611f81691e6a0bc453885ad00e908fe79a8a7484170e5457941d385f62a8a0bbc5f10bd629da087c34111d902c6058810f138e26b41058270816302c4087c177021e074c2819364821f074c203817715ea043c1968aff075e294c14b921b14f6086c1518b0b065e177c50c85f12072238402188130e621ce43dc823f20124c7c3cc83d508ba1e343c4871f1e1e4864126858523910ebe0bb8af5021e074c196817502e6059c57f8b0b14a60cbc2ef88fd20720ebc409880b09221ee475d80750b4a18442bb85530b0a2c1a196c1771616294c2ef81d315ea043c54b8aff08e60cb44058ebb25ee2b6420b85ab07e5105e5858a530bbe0cb44098731065e12447a59009160e070c2a5850683a705dc087850914a6074c191827d082e1b040e98a5304fa0b7c6af926f18c5105e14b833124da4bf41428c52839b0fdc73e92f6836f2bcc57e934115ad05de0878177036e0cc432e81cd05971b047b041cd821e06dc0bb833124da4b141428b55039a0c8c62980a90fda35a20dbc2cb036d0ca6326923085eb0ff446e42cb8bda0bd41658a8914522a3c351832304fa20842338fa10e6216b491e42cb8bda0b2c622881f0e7a47846f08a3c85eb17b40bb82f515122a3c3518473103a3a9477a850315050bd60bb850323c20732165d1e1148905de283817715e629041978205a21a40e20bbc10f02ee0a5c20982cb2436059c284841706a208a42908e8707fa42ec75f82051d410b2e2f6841305960d8452842cb886e1474369417782ee06de54591e1148105de42a810f059614242f683510cf20bd454a8f1715fa1a8c239881d0caa3a94582865f0722152c7b4854902ee43b499c81b702ce4a0456b42f58bda174421c85ed0a422a2459482f507fa3a1c4098ebf04ea49ea165c8550cf20b2c1948a9514f2) (ReplayFast.packedGroup 6 0x1c28685370a75084e8ac86c303df001c10981c51836307c60a85270a8507663618bd0800f076416680070ae645fc9b8833704720cdc9b885370a72453c668834b182212448da8bee800f001c1bf86310b76170c31e8539270a23449c1834b18220d241ef80bf15c607bc267844326f22b6c1d08ac2859b076429b853d2276121c8ac863f059a14e471b80a71c9646442a991ad12d225ac2bd8bcc8aa746442e2863f061208447a0886f0ad9121e0ec80a71c962d942a9934b090d154e318863d270a47d41a58c11099e08ce05f80b113e5076629b91590ae608cc0ec853a846745642b981d922b2154c31f8573059246b40538a99176a305c5f38c0917262d6c1198529031e24e22a9c57322b207642b991590b8a18fc16680a70aa60c248c89171182e2f9c604852920a617a22a9c0930aa515ce9a591590426029c9af91728427084c60d8529181915be49c831112f508e68d6917112562f9c5c982391661148607c83e702f9076631f85370a7a14840ec456da33215b2243c48722e5148629082c88adb001c5f08b4d16f22cfc245881881cf001c60480e71661158e1a4800706fe14dc29c8bdd15822f9a2a9d05f01651526108906e83f72f340fd8b968a772c741b380070a6e2c8c5c78a0517cd1486003837f0b6614f41068fa48a1b45245d241278916049a270c06d00ce11aa248c0bf15c1121e5ae8183031a2e1471b8b3288cf34640c28c7088af0fd47ea4217a1ca434c10b4451a096377a220c49f08fd10fe25384150a190d6e1ad8d0687db138494e4217a1ca085c1458b948777064463c437d87b6439a0f9c4870bae07ca18fc31f030e063c657431f9f6632fa185c00d001108de18f8191030e31220edc549046d0706461830a825b2dfc0ba8032823743fc338402d85be00b41dd856d025a45ac0e0811b1c6e359422b924517910706290802d07da065422d851b242211442488f60825b15b401683ed077614842819211023611ec33f913d21ae394408582ed09a2134c03e8069076218d4318837d265a068c8f7817f0066110421f812d0456172c0e085e303b50df603b807f0a06065c22d837d08d63b1a1ddc02d07da14ec29085530776046c71b8b94877744f4233916b016e121428183ba8aa7067c89e85628a7700b41f6853b019e0ccc20b8d9c8a7715b42b7916b032e0654016855300ba14ea2b7c56d032a148401683ed090a11ec281921102360eee25690d71ca21344269807f029a094c33481b1077639bc1b58c631b5e36d46d4840b0f1515b62b1802d0a4202dc2a04563805a3d122abc0370076335229dc53b1685154e0d488a28a93061c0c88c4c8a8334440c28c628a773d1471b811a8a430cec190802d1b3914766b2851a80830fdc020451b99d61282278c18d19b507ce0c38cb4826704cc6c241f1814e06c2096c1f103e601f409644678c5618e4319863d08f64afa22bcf5d1aca3f840d841339afe325c6bc8b9d1a1502de05b8503026504d622b8466826704d40998077249913ae2058eaa88af11ec22b44e1830e064462144c1868e0d1496e8a5e871f3714293838e89631a0c42844af9896231a196c32d0371029606c80a504ad1246312862b09a5116e17c8332871703cc1c54451812602cc90885031fc110de2b4868e863f0c7c68a438b887610da016c02d0d810cb6294838a86570d1c78a8e8886430c8451541b99bba06e218fc18518d106e6666818d18cd02462288dc50a4e371a016c6c307da0244333883705be181497886810d321a54348802d06f60a145d2402d81220fb4361802d0a0a199c22b8481083a2fca016c3ed0d02199c048883708f61b0c32d82a10372482c233831f0d321a540ca8b4509a62a64867802d23622f9a0dcc3ed0cce024441b86c30656199c22b82df0c0a1a0434c86950d220cb41bd85370c7a06e2196c6990cce115c22d432b8d86196c1f6847b01220b7c33388370d021a642338491063d06e60dc91ac863f140c0488605012e1202090c57d0b0a29f2048c091024206a45f741218d860b7c04883ed25e21a6428185a708c63572048c6c30d321a54348832b01220d5435683ed0cce0b7c340831f17820dea048c32b0d861a641f686670122115c257819305be0c7c1968cc31b3232646b281211a8a06a42168ac2895f07b497886671e9a01ec7f08ec286571b0c34c83ed0cce024422b832a88b70b7c22d409187da11ec333809108cf44f48a284d281231b0c34c865b07da11ec16f86670d0202441aa846709232d144f5853703b246b2233c6c30d320cae1f682df25e20a1419540918d860b7c0488699063e364419683651c6e353a048c3ed0cce024222ec3d30db5116e18f8d0d0306330a22bc135026641348114439a21e27aa21bc3db08d1105e1898a2286530bdc4bf40918342024419443f382ca13ba1f6c1a9015d0bd62f382f4875f145422a84b08733118c6e3439588aa1ea21c7c52b1b8d0e1613c8042816f02dc97d80b886b7061c0c88c40865b428462d4329833e44f424042f78afa0d1417b42fb868a0da2178c3451ae50bae1a38dbe85b70c8c1b042d5a51e0b6450942d19f32445a11bcc6f030a345a11ac4890339074e13d85d30afa0c3a0e6c6470cd905de1ad8e90816302c405789ad05a225ec1aa81ed136e270c33d84730a6205dc49c85eb0afa3a7443b87e312ce)) (q (ReplayFast.packedGroup 6 0x45608a8167017606721b9c02d030e0aec6b64115912e3c3c3888bbd06e636346af810d022a362c0ac85271bc60e5c0c38d6c822b0424313811520e614da1b9c1670b9a225c66081550dda1be438d84850fea363400785271b0a362c1f38ff082670f9c1f183dd026509261518450810301340fa807901023b341e3846b1b0906ce2bc8d78803701f403c80811abe22f410682151a8634bc6c781b3003609241b98d85079635fc2378407084235e4330836d070e1dbc3b387290ee634f48ca8241084e438445b446f9b0a0854124820d1a5e01e4040807d117a350c0fa80792126342c23780eb0072012c3658f0f0dc6194a1e5c01b00f202e46af820d042a006c6c783cb08424c9a1e5cd5f042a006c124820d1a5e00e403c808100fa22f46a1804b06e6361407581f507961b5438e91c9054600b422283d58a5236321e5c15102b205546778d8b111633021b9c01b010243aa124cd8f07aa0f446c2914d1af1006e6af806f00363632037cc5901ca3d1c0c891f11ad9006e6af8c5901c60834697803900f2020403e88bd1a86012c10a8d8f03ea09246c5801b07aa0f441e58d851af234ac6bf401b83ea357c10a8d8f00f2020403e88bd1a86012c1068d2f0072316407182491b1601bc237833d1d9a1b5437d870f1e0a006c6858195240e33bc6098cc0803731646af808922aa006c1b98cc10202072c794816e88df05440ac815508de33ba037cd75068a01ba124c15907ae149c222406f9aea01e4040807d117a350c03782d719dd01be0fa8079010201f445e8215041a34bc6a181b3007231646ba8249192e064c7a3806f02b20554237cd8b23523302037c1f500f2020403e88bd042a08346978d43036600e46ba8249192e064c6858d8d01c6363c03787150dca06bc2ee85270a52101c6c591db1b0901be02587270db2430c0f383d71afe156c0378d8a8493038c6a1804b1b1e021c12491eb0dda1c9c0f382d70ab61574677806f1b160564237415799820f0c1f383e107b6362c6bc92671afe055c1b6842f09660e8c3ba86f7024a049c33ac2a3005904c626484c302610b3e06f82cf1bc5003e0aa8183001d19c64238d7e8cc7481c6854655929a47fc64b8407208d194e8238c9686df1c4438987010dee1fdc1b7805e8c87401c72580e48c8305440aa8cef200e330231fce4b192d18f62958db08c6f14a42938daa8c6331fc2938c7c8c5f086c13c8db28c5b180475885391d5a185a30ec56302f1180e1ed92a288a311443fb45fb80a23d222d1c47b0cb615fa280c44d17f6110a11ec5f51e0e270a091c0bf002b235c3178a9f002a2b9c09189f3134608c61aa802d0c5a02ba109c31d239e3ce43434123947a2b94192863114da09dc30187e6802b27cc30e862f153e0a5c32e801513e618c453685fb11ae02c431b8ae506620d3c3548adf103a3a9409185a30cd2059c43e855315ba11b4758850107ee2b0a091c0150c6229b41a785fb0d52208439c8ae3042628f200ac62f153e27cc05889a3005a18dc572829706622b7c28f8ac3147a18c453685fb04ee0c8c11e8123058e21f41188b190212005410892ba847b18c45368277043642a40e18add047a3ac43968ae30e6a084a31bca3d0c6240fc53646318c62268c01689f28c63141c3178a9f0356197419882cb0a0918be3178ae71dca20743a689a325862b7a317c9f301624bc453682d90626268a316c66711b118a6302884d0161188633e92a48c3b00b44d146158a5a1efc3de87b91d4a239c88a4613862243f2308c44f2559182e55a81a91311180e40b86d105f517d64a2928f125117a637888948bb717bc3ea45d784fa17b41a1907f06221d641b445cf8c9a046e1a3811a8b9707b490583bc84db026413645c5867e260a26ac65d2159045e10c85c10b92135408b43858be20e122e1c2f7134d032e2bb857d019516fe00289708b7b09f460545bb85ca224a2dcc27b142d16d60b38fd88b6724bc8f0895c8a3b14740f945ad8f2625ca2d5c2f71331169e23d9292896315544a04007800e12c22cfc0071715026e003809a8b33001c4f44597800e3fba2cac0071a510dee003837a84c7001c1314593800e49a22c4c00716ad15fe00388b48ae7001c33142c1800e0b022b6c0072555158e0038d408ac3001c3584499800e12622a9c0070efd0256003809484bf001c12f4549800e4802098c0070261132e00384ca8a87001c7cd453d800e3e3a29dc0071cd114e600385ca8a6f001c321450d8aea4ddc74344b78c8e4c6a0e0c65d052e0702248c36d074d121e00386810d562e22220caed1c2904b6887812c882f0c9c4ec43c1939a0ae44ab42d185a20d221a5c6472236401209ac62d0c6a04d47a141e183c215821a4c5eb0fe50b365e789a8847349bc5884213868a1d6a0fdc41710dd07be9018d7683b3174c55740e782b220d205bc04f0c25016e1e484b6800f076411c80070c6216ec2e1863f03de4dc405b914f058e04d431b82850d82343c02d86b6816f08e4109937103b2456416680070c7e30441a48bf5058e02dc9ba81fb017e158c2a18b310322039a1a4c239230e001a0ecc239000e15241e081d8866f02049694239842607bc34c8337014e08e20f7d15903dd0cde16691591822150c5da917b22b20b34608854322be084a166c0070c6218f422090c907ba46a426b4239a2b2) (ReplayFast.packedGroup 6 0x38c02e801b0c8203fc02f8081095a04e438386ef1e4e109c7f0846481030f9c27783f304a6109c5a18b9505f2078a02fc06f18b2021c0098d8b008a342c9038cc1089e038c02e8bbb176e121424d858700be2f144a58d790dea17842048f0f1e4e225428a8e5b25e5007e1ac801e80df01740228d0b003635946c283d5123d01760228d0b0026362c00d92071982063c6b68d8d001a0c2c4fc404580ba12140b380131b16006c32080451abe05940378cef020611fc27b857922f212b41f38d791afe04cc09c8d8506da420438384270eee487a022cc590026362c0408cef1abe022c1e183e71b0a011423a408b8026362c0b282a500b9020602e848500df004c6c5815f003627c427b83e72189017603780e301be0172037c0131b1601bc00d849f002a06a448c406f82ce004c6c5801b0c8233042e6803702021c6c8df86f50df61c2c6c6883f0a52325c6c2804f01e60f9c418843b1afe43ac62c80890f2205c4203850f01022f14041815f19dd017631f8c58808b07d48698d5e8027006c6c68013095a12d46778899198201142e680e5031e05146b6872b1729011600d8d8d0a4e247a009cd8d0a4e136400d864113f6004c6bf84d1079201140738bc301d6038c06f879d1b0a316464b8773229a42046bc842710a5004e6c6852700360e6c48f8d8d0a4e006c4fd84d90c822eec5db804519de01744f892a7092e129c2698d790cce19a41e78a0b140e2f0c487879f00260414083876907124c9432490b480bb33042e680e51aca07dc6c240458036190c8038c9719821734072818f022235948158d6d1b0a0be40cd8d748037017464b80451b0a0e2c00d8d8b013a33bc6c684b50a4e04dc62c80e31afe13441e480af01cd011600d8d8b07a614ac09b8c5901c602746778d8d096a039c0378d5e80370114862805d192e006c045404580ba325c00d80451b0a022e00c81651abd011604e8cef02a2017464b801b01d601146608d8d1abe059404587f70e0e1c043bc8711035e039407786550ce1022e04e8cef008a33040758d5f02ca36340a884ad097202bc6bf81af07ba0dba022cd8d0cc6058c04e8cef02a2022c62c8045047612b420589051af1022e04e8cef00ba325c00d80ef185a211c1f18d7f1af212e4045844b1c49027604e8cc123520274660805d192e36340c98d0b1b16056429380a3015636141e9813718b23d1c11d80e7080e102c2598d791afe129c913413780ba18fa055c0a300ba325c6c68527013a33040ad8193009e006c079808307860f6c6bf84b301ce465c7a340a380ba028c64b409d80ba325c04e80a381d6038c6c2919718b1027604e805d192e064c685818302aa36340cc801b035e2e54293852902ba362c00c8d84813b017464b81931a161c4c37b871b013a4a9c6c5409d80ba325c0c98d0b0dee1c6c6c6801b02be00646c28529017d017604e8d0b00ba028c67781950669028e6c6805d013a342c05592071982028c06f8b4302ca2fb41e183dd0fa235fa02ec05d095a027468580ab240e330405180bb026e33bc0d18b910546116a09bc0ab013a342c00d819521a62e5202ec0ab013a342c02e8d3f19dd01766c681370162027468580ab240e330405180bb0a5201746c28d6518b2078c213842f0a2a14646bf89b51f8e0efa0f1d2190dda1be419982a3001502ae0558d8c815b105428240ab9b16056405185271bc61c543d080ab07a6078a055c0a31b1605642938de30e2a1e843898f050e223c3c04e8d0b01be2eec5db8d851aca316404380ad015623fc90c85e1043617f42b283cf03c72f0c08ac4ad0161028e04e8d0b022a33bc0ca8d751b1a028c6c58527015e12b40cd8d851aca01bc5ca419b8a4e056421683d317861e743d087b502af093c29140a3813a342c08a8cef1b1a06546ba8051005a197405d91a9198203940c78d651ada3614294842d015e1324261900f1c421f140514115805a197404e8d0b01be02ec5de81371abe01bc0498d651b0a04546c592071982063c6b68d8d00ba2534294856d1afe13140574115813a342c6af806f1aca36140a8802d0cba006c29583d3015e12b45e1879d0e021fdc6608e4723e22df4834409d8176059c0ce809d233a045404e80df090a3634084815b093e129c6c58d79028e149c1e784ad16c1045604e83731abd02760b38cc10b9a0554080809d107e363204ec09d19de3304080815502ce173406f871b090a04548368f0f0e2236340d7800f0a4e36146c581571fe10456660815502ce173438d8485013a33bc06f8115035e3634007842f0a4e36146bf8d8b07b6057c2fc4115998205540b385cd259602ec08a833d034104560b385cd011a330408087110e1605c41fb811502de08843898f050bfa109c5dd8bb71b1a003c2178d851afe0df462c85dd22aa17842d78316813b33040808155006e059c2e68115011a037c02380bb026e066c19e809d0e221c5c78787010e163c9c712816f0bfa0a540f182210e910276660810102aa059c2e68115011a037c0d783970dda1c34793816f02e20ee438186f70e36027496543b9822a08842fe8167017604dc0cd833d0202055401b808d01be011c7128295210a072c37d874903c712b421381df03c63b3436483c3073a0dac1dc8d7e872f33040aa81670b9a1be4382871b2596389424284db054612b46c592631abd)))) (q (q (q (ReplayFast.packedGroup 6 0x32479787510e72041c9a9835710c21f942fa4107905a276c066c0c9003e218c034806700d601b41aa8351066221a42fa8833217e20e2064d25d1059007e41680c90d0a03342fa86bb003d03360668843109e1744064886900a615d47538844819b032443485ed043a20ca064c64726a621842be8eb51065007e033806b048209ec00f40c78bde2a0202cc5111ddd006681383eb1d620824334860125b60164176815f0106006412b80c70192220200cc05905da057c8138e5d0cd2180496d83eb1d62082404184610032409483285c70cbe100c20285370a7a06f4019829d05410166813847b1cba11ec241862b204e3ac4334860125b603342218fc900b216dc46081b50ab24aa2066c6390c56409c758860125522c341fe85e5089a14e4130862c818b0a1492b8012814309ec2fa40978266181404b819b01423c94978884d0cce1a0434c86950d2214141bd847b0b46041c062802d09020acc1f640c5826e17d2050c0b1033604cc05081ed06ae181406280cd141a3f1c3488449080a100c763828506aa4d4c3328009012e14140c0812109be065e6c385291b01048649a928f12ed033605081ed019a03140cd8fc706aa0d5c9a98665001204cc30286810d321a44058838f03f604841bc8505092e11f40e88cbc824314dc0de8299076503160508133018a03cc340819b026602840628121055e178c3028665161a19642cb819d0ac616540f64121833604cc0508fc7018a01e40f683570cca181434085712546185c21a86950ad5031623591f70c050286099860501420d5c06881211dba0312090c0d106ae49147698cc48143066c05086250d2239ca050c19b016204842e480a10bea06b434c8137106e0d5459b40a1826604842828405080616dc05880d90c0a025c0cd8285005a1b7c0c080a102571a640d640a18c6600b428285c90b6e002499886ab060602841649059032d0286897812b0142067a0cbc8f1088231b406b8b810c1a06e20c0c02d0c0a1a041438e73037a0dec24b8480824304cc0588605012e066c14280090d0204841438e730d321a540cb81810be9065e04b8285026e06061bd835b046e137c35a413786524a3c17b893c824304cc0cd8605016204dc0908695035904de7208500824318143408539016203643198133012e066c14280090a0a12ac89781370892110c0668b530b1e065c1de8031045e0d549068699071e06842fa8121064606041dd41a184f60d140fb4197875a06c43558699033e10e416e4137a25e04cc05880d90c66066c302813704ca0f6c0cb819f0d5606b20cbc605089a1a048a3819702161a640968592826f11ac83280f3077a35ac11a41338336181434083fd113a179c29c81170c4a199c33280090266086428181371f96109422f924b19ca0684142826b0bea04846c486730d6a286c89985b883430ff41ab80d105ea43dc24481a08433199c0584133822e0904142813283ef35cc2938d708267199c004827b068a004c3558d731ae2149c05841178c0a066c2f3868107fa14e410c828723aa151419e81f7251e086c08b813306462004281822512e9086e9478a5b04360c8c2fa421ba51e09f41b4875f0eba1cc43ca887910e61f5c0e18a5d0a9629620fbd1d5067a066c2a28605050e1a0444e82850bce0ff429c8fcb0436045c0fb865d03f5086e2fa81a9143907de2f383fd0a7209ec08b830d0a060dec0fb816b23f507de1ad892c822f0bdc13d85f104320b641b4897f0ebe1ce43dc81170496113c0ee8fff0b35078e26c867283a70d5c2fa41bd8cba235429b40d9809e015406c935909c106ce22c83f50c75066e994819a8267086c2ea827b0e7236cc099419b8d863c94058418f8bca492a0a2c10b0b2504f61978384826f390420a8e2282671f944bf41318bde0fc42298432820b0a1400940cf80ee02640828131019e3f1c73c92f1024625ec2d88503047a0c349984131820a02fc00a8503131a271c0de8347127204c493c86af06a2270c0e985f482630d1c0de896705be42fc24a8da6820f0a84758902705323e9a082c0d30d81039606883511052443c09683b11861034e04c82710a0602c497880d30bea03944bd81a706aa18a416f8b4108c60d146cf40e581624bc42fa82e90ade0b62069c5a3024502ae16f8d60813b0cc4827409993ae026494789e08133026450582db123d026604c8a09013a27741a981ab03da277c11f8a06813b247c19185d504fa027419e880f140e17fc332862f01471d7c17d409d83da0bdc503409984fa1a1404582850d86004a045c6c31d9102061a1861280ef02c448f406f8a9e0adc2cf849906e901760848131028d01165c18124803f0a24009c013003e361400d8d8d0a5227c2009c0131b16011468592071982007c6c2806f18b2038c02e801b0c82121424d8d7908160f5409e401f808a342c0098d8b0036007c8658cee803f004c6c5801f16860f9c02e80451a16481c660805f82ca2fb200fc0131b160114685920719820f9c02e8bed00be017400d80451a16245420d80131b160f9c0378c59177a01dc0b28b9505f2007c64b8099106210f413180d280bf004c6c5840700be04ec64b405f80de31640228d0b0026362c00d805f19de40bc088815f1c0236342568d7f085e4864376876310a606ca02fc06f18b2021c20380131b16011468592071982) (ReplayFast.packedGroup 6 0x19ec1fb85da80330064891408380ae02ec04180ab005a400c99a90448157020c97080ab06aa1a4c13d8285046a25044b7831d24b102ae04192e1200602aa041c331005a0c3432d808306aa0d444b789410d260a3c10989cb0bc641d44044083a672030408f88e504fa20a41148331005a0c344b7865b0cfe1f0c32689cb2456178c69a8391139e41d44c780830fc61eac4ce411f866200b405540c1866200b44a088e501571a4c14280a1015502ee02b823b005a08f4186823f06a2252449b892b01820d1c77282751042207c74387871e2624c4796851f03ba047c05d81310a0616ca11fc23b005a0c3405080c0847b4b8411d802d0bea08ec01680570a06033c35288210f724cac2d9423b8d4208d636090448467101c2824007a5e2001a02bc505080e015a117c3311491088e05880988443143c7c1421f94b606a42fa421b84fa04120f7c2b5046507662e98459222a1f84752827b0be20fd40ec8ef509fa087c111847708f24be2047c4270a220e62040c08f0442087c97c40578102015c10d81ef045d08c62dc8104845f26a400a8961045e17d413d85c3068a09343ae825d05f508be4b085e7126609742ea827d0f86269432c828d12ea15841fe8991018e087683a87e2843702040f789a9126608740d5821a843b17d4118893304fa0a1400980150cfe1a6410e829704160b0411793190b8508c633285c2845f17d432e85c3068a49ac94c8577100219cc15a884d000d0876499821ba51e25d210cc61b0fc5082e2e086ad1ccd020602b85e70d4217b400a86c104163eac0fb8959104a1b440d480808417082c35086c1002a175413e801301f607dc2898107089e06c2105c933005a2752104c6c10025015e02b801483f70fd422c8b7283ef26840f7c1a9002907a650d810483cb191c1d082d0810325d4040893280330edc00c41c183ca24940e0880b1c0e001c772892683cb07944888007124e478448641e58132001c44f8007124e079448a809d02ce22a448e41e5921a079400389270bae069a0f2c007113e001c49383310a06026448c891d03ca0cf41a78f7f0be9079600389270b6a1ffa0e0c7e71219001e0e08007124a0c9448641c1921a07040038925121a177c13e868d10261ee493f89230cca205c36882fb203217d2003c007013107467b78f851c21001e486800703834a3c4894007800e0ba40e089110cba069c0d58e450bea0bdc49141c184fa175400386810c9a0c743e189210cb2178c915907512461d743f18e4505f6031c14e829f0bea245c1148082800f070448e81d11232254c003891683a324742fa827b08f6246c00484df0a1e0a146c341c1923a18cc80c8c3908f6246c27f85031229001e2428c390c0a02640d681c10bea3af40458ec10d2e001c1fe92f48383181404c834505ee248c33287d710024a6448640e584f6041200dc01b01c906f600d8230825b006c09641b9803614820d2c01b0381068600d84ae833f006c94b41818036279a0bec01b189504f600d8826826f006c4574133803607a206cc01b175d032600d88d8816f006c0be40a58036234a051c01b119d020e00d88cc80db006c465406b80362322034c01b07fd019e00d847c80ab006c7314033803600ca029c01b010501465968d82809f18dc31e8dac80871a0433385430a0d0096241861c803f007c3614023a532028a00fc01f03da0cf41aa83570bfe199404b8023008600943a881a90415010e50a82e11459009694c928f14ad008e18983231459007e01280230086025c00f928f0572295a021d2f102650096011897f012e4a3c51c4023803600b432e835503560cc414b8231060a399c1428097212200240118025159228e4567850f04f20bc2012c0230572007a011c28514ce2994614802189be361a00fc2f71429006e00d801f025e06a400f401b8036007c034806700aa008c010804f00a201ac036802526a6301c021817f033a220c43d88710afa05a456880b6808701a4033806b00da00946039353095a013c02880c91ad6006c02980230042013c0288099110605e4436857d03ca35246738c8f1a0611548d940258d82009400685fa804b009400f806900ce01ac0368043165607ca012c043004a01a403585ba804b006c00f805500460084012804f005a02941408874808701540118051210e134200dc19f026e010c011802102fe006c0d2404380ce01b4234813701b2006c227801f00d2014c027806b110e222443885d10bda0c6c1a68043267a21b209bc06700da11a4227801f026e03240db888710da04f4435413780ce006c029804f00d61afc145811f111e004a00dc06700aa01ac036833d026e059c23484e107fa060485980d90512067c35f801b018a287c96287c11435067e033806b00da11a409b818100d2007c5958a9101b2386c01641819e7a04de0278051033a007c03380550046008403580b310d60a2c13e85f7210e1344099c1a9025f02bc04c41078bda0bfa00bc0170a59033671786a281930d4c1398acb0ac102de027805504ae21d200fc0b710d220cc06680c9067a01a40358ee504fa17548f08825061e20ec36885770102069c172865d003e218c0348023004a01ac16282c7025e07542f184a70aa102de064806900ce01ac03681070d5a1aac0f780b6820f01ac03482e5019a019c1458b42819b20cc41680cd1086)) (q (ReplayFast.packedGroup 6 0x2f541e2853109221d8c3db800f0326065459e8bd3085e055a007d0071696003c5ef90cb0061003e0079007169600045ea805d079e122c06787690eae1e7c37f84e70e3612b40a58b76801f003c5ef852717c5003e8038b4b001e2f6c0a6800117aa0174297815f07ce3c647f984c701fa2f641528044801f14a45f14001801e00048038b4b006304d45bb400f80023e445df4001825a2e9c0008195009500065f18b7700022f6c0188bdf0a4a0f4c0968ba701da01740218199167a003c216808d16963c9c89786ed095a1e845e1404380962e9a01cc7730f3a2f0a018c04316ee00e4018404380022f6c0968ba70a6604449a38d3f03262f8c84e8bd3095a2cf45ec824704ce1bcc0384039825a2e9c01c808d00f900e60808183006e04b45d3800117b603b402e85350a662f8c2948061237e1c4424286c5009a44dc5ec400180022f7c0af857880632e6c5a5400187c201e40188001200e2d2c0a681c0806300dc01a8b4b1642056c07b8052800300045f283d7025a2e9c100807901d20f8402e813d17b20dc45f18527006212b409f805301ee03cc5908b3d0fba1e8c0cf403180ba44bc5378b4b167a05340238444800304b45d38b0f008600045cc80bd17b200c409e81fd177e2e340ae81b5112223bc2c4859680632c3c29880370072217406a8b4b171a159c018806f03ad04f602680e900ba14cc29886cb0ee60e9c2598be281ab00e401a8b8d08322c8205ec3711926151c06a400183f20002021c12d174e03a402e8b0f00c60f245ec83711926151c5f1852701aa2e6405e87250e461c7438881af029a00b45df80431695035689a856903760ddc29c40bd8a6a14c406a4079825a2e9c03c80bd17ca08545df40d583ce090c1228bd303322cf205ec1f507ae0694000c0e900ba000403ecb3d0332012e1b28bd28003012c29a8531048a079c39187270d961bb400080bc80f307d403e807907c204b45d385350a663b7c0a18149200e2ddc01380fd095a2d2c01b8bbf027a22f45f28b9907ae012c06a8907167a023436240d58a6a03544428bd8834b2e641038bbe833f01745e140f981f2067c5df414d831a060c5908d6516ed04d60c181c0825b46145df40db8fb600b42428b6080e70f8407c8072819f14cc297848b0711018607580da80bb05445b18155169604245df815917be01840a68b0f0a6614c4297912f00ba4274256848509462f649238bd4808714d429782a3057a073c5c640418132008e01f802d25e2199c0118043043e06f42a98355106e29e423d81a514d229d42e8832700820052021d2f105dd008e01f80cf00460c8c20981bd145d01060b380408047033c0218329145e17fc1a2827b0cce008a021c03f005a06f414b8042819f0b8401fc0cf0d8624e40968647023a48ac96389c7007e270a083c09903520702060c5770b0a0302040c355038100760d680810bde007402c8135020e3aa4098413593a204ae08e893e820f191c2584059803a4c5c02c801d035a0204083812b025a0d2c4e1412b88f6199c34085d3026a13640d985310afa04ac950839b0fc61f7c26b8795039a19b4322864d0afe14f44b681a7114a1f240ee41b3939a42bc4dd413587e217bc2d3839b025627347fa88130f0e10c428889ba80b3101c231801d01020fc40d68009262e04d402c89ac826b04d428a8076826b19446fb84df138504ae2e9857d06921e3c95041078a16007604081ad080e1a14095810708c604b410c8685025a101c97a801d09fe1414342812d0a22174c09a885710b626bc60281c125e217d40d981d8826b196c342812d0a220fc42f781fb0f5e13f40b38685025a14442f184070382020c090808f1b5a4bc41b39059238e0a246c1401d880e4bd4342812d07e217bc0fb89b90cb6178c5b987bf10020ebc0e089ab0b464bc42fa93110fc21df400e837f25de154415f857703c604d2083c12b14921a140968081020e08ec4d2825b139508ee1c18f77135217cc3ef4107835a0204342812d090a041c0408685025a086610c8f76820f0fc42f785d31396215c42d82e30a321764410810709c6139407487810f0e1ee400e843121f21f342c58f9c82571a640d6840708c604ac65542359352084e08e893282571a14095812c826324dc08e89be81030204098899c83bb466c2fa4081838202044cd81ad042624c41f287e30f2a07741128997132a0fd427f80831326059c9788a470be9084e2f6899d15de19942f885f5203207764b9928f12610206098899d03ba17c457780810be907760d686470aaa24c20e9c50f132906b6203898482630474498412d819e271208ec5d504fa04741a3830e823b161408e8361061a0c4484d8e3912fa0d8408e857d0b0a15dc186831d2136086c0e08351105249b47bf812d12d225ac2f18fb4823b09f435086bb0436004c08e834721be369c08fc3510381047612a836081cb03ac214913e81833da44e540bb89be191c25680bb061a047205dc0bb064a250205dc6850d7a37340c58d9c8157090407240918a8a0702040c6652336070202cc1c10ba60fc422a80810cca17fc8cd82870bea25dc88a863b0fc2187c7528059135502064d885ef0afa11542e9860f0fc63a0c2af839f0fc23a943ef8531035a00241f88849109626ac2888ef509fa02ac04884790102074a048c6c31baa1a641b180908157) (ReplayFast.packedGroup 6 0x3c5a580ff00522f7c02181530e06002c5ea801107c214c400a842700b62f64018914b16410056299853500022d8c0078b4b01fe005402486c700162f5400883e116ce2c840438b3d082a27d2014c011005600a459e800b17aa1054113402b806a2f640008b63001e2d2c2998531084e2f8c25c83ab0ef61c243fb40298a6614d40008b63001e2d2c07f8015009200ac59080870d8e1c0c37586c5006a2f64008805d005e1fdc44a84ad073a090439981f503be2e640f58029007201145d3402f80022d8c0078b4b01fe0054024802b005e2c8201ac00b17aa34ac008403180022d8c0078b4b01fe00540088049084e10ec59e802f81ba021c017402b80162f5424d800b17aa004451d802b0022002c83c8bd4801f00440058bd5001e02b200ac00b17aa00dc5a584a700162f540088037169600d459080f707c222b402a8bbe8023002c5ea8b0f0a6200545ef83e3002200dc42e8b4b02c6128c2b9866909e500465ed80eb002a2f7c0058bd500022d8c02e853300222c845f18529008e2d2c07f818d237e06bc24287110e2e1dcc380877904de45845ec84ad0061011e02580468023011c008800b17aa03bc5b440319f5a489c213840725c62f9491b8bbe8023011c5ed800116c62cf40258b4b01fe00c40438b21002a2f7c5ed800b17aa00045b1849b0842489c5ec801109722f8a025c015240e2f7a023cbdb00022d8c5bb8103008e2cf40468030808f2ddc023808501122c84077800b24722f52023c00116c6040c5ed800b17aa012402e85350a66187c36386c50d921c4c370870f008e2f5c5904047830a17748aa806102de12340b840118a6614c4008404380022d8c25a8be2806303840058bd500022d8c024805d0a6a14cc363802f0e06109c215813917b212b47d6402f8a6a14cc7bc401597b60f4c0008b630a5600545a58be3096a00045b187f70e1201743d38bc2802b2f6c295800f254e0052007c00b094e2f52005c00b001e2f7c2978533079e0e242428233070d003e0078b4b005e2f6c0a683e700022d8c02f8bbe805f14cc297800b079a0e1c2058b21001e2d2c63084850076101c0008b6301fe012402e85350a66411c59e8fe1016a424c0428b770d8e060c38986eb1b35003e00585330a5e058c0078be507a20e1c1c48407090a3d645ed840b11d22c82007c163005e00c45ed852f0a66002c0078388806300c45ec852f0a66002c0178389090a0e1c203816308162c8484b8b77208e2cf45d19234806314bc299800b005e0e242428163161e428c2b9402f80c60f341e28bdb17b200bc59e8823177d00be0b180a5174e0fac02185350a6203dc5908437173209142f481e680171d9c3ab8f0f0dfe00bc1e183cf079a0f441e28bdf17b62f945ec8031174e002c5a5804301e603dc59e8b21112a48641208245084e1e145cc404381b22efa005c00116c6053400582a31cc22efa018c02f078a2f641e88be5079a2f6c1e187671e1e450c875838b084e2c8490c8b3c805f00c45ef804700862d2c01d875700622f7c0008b6300920174032802f174e07e410081fd177e2e645f28b8d11760af482f402f80022d8c024805d0eae00ec03281f500622f7c0218b4b02c61da409b8bdb005e2cf450083eb17ca4e1c0ff8b99171a096456e402f80622f7c0218b4b02c61dac37287670ee600ec0258bd9005e03d45908867240e2dda025c5330a62012a021c03b0eae00c45ef87670e021dcc0008b630092017429a85330a6203fc36280850fee12b40238065008600e459e8ba7010e2c8407a8bbf037202dc5ed83dd17b2012e21583a4808f03a40758ba717b601160dc8bbe808700045b187f7095a1bfc024805d00ca00e45d3804317a6111c5bb81cb0e360a8c2429263177d010e078800116c60b5c5df8b9904b222ec56e8be503fe2e3201ccb0f03f208040fe8bbf17322f945c68e61036a153491b88ef0562019c29b40318eae1bfc0008b6300ba00c45a580ff024e122c3a182a3029a00b45ed852b013100c60188161177d00c63b3803116ee1da43cf8713007212140228b210126485402180eb17b5010e049805d242a2f6c2958042808b1d9c0188039090a1da43cf871300ba038c5f185270087139c0d784ad025d00e684b8b7680631c040008b6311d62f8a017c75700022d8c024805d07ba211c0fa806501da2e9c05b8bbe801f12147ac400197c6000401785290a4e2f6c5ef83e7175900060188b4b005e003c0008bd50a6614c429784ad028204fc5f185290a4e2f6c5ef909d17b201341e284910eea1dcc3b483870712101c24291931cba2e9c5f28201120d00c65f1802f0a4e46a45ef402f80722ddc5f1802f169644bc02184ad00622f62017c00f00022f540178bdf079e017424580cf0ed21e7c08a84e6807300045ea802f17be0f3c01c8b4b0916033c86c871a807300045ea802f17be0f3c02e8531225e12b40218bd900721242021c04301d203ac5d38bdb07b603e2021d12f095a00045ea802f17be0f3c0078b0f01b6197426582b3177d00be5f1815f0086484c5bb912f1696060c0a380fd005e003c0008bd500ba01145ec935107ba109c1678b3d033203445e98b190b961302022c05d0a6614c429783c5008a12142548bdb00c210a48d38710808700045ea85330a6214bc25684c717b20f1424887750ed202fc1c440318002))) (q (q (ReplayFast.packedGroup 6 0x11c4c1400b80860124213803f080e121418c81c1012e40e405d8813136a1f4c23d8019139e002c9b389cb0c9e47641a440499282011e04b81c0808712dc0214045921220843e988f90f36144c239930722163e8426f84bb07f60fe425e80cd078e054408180eb02de1c343b186d9074a160c0f040438a0604aa01dc1670106070201bc03712de04744954037838200ec069896d006e258c0cd895f03ca25ac33285ff03da466c143833d0bea0c544ad403b807600dc4b184df0012010616f8db0807700dc4b1850f12c900e667f8d3f1bfd00de01f81c125e217d413d803912be17bc4b283f70a2219ec3508037050a24ac5d9925a807300e401d895d0ba625941fa84270cce12b435080d3006e116497a896108f600644b585eb15261f8c3f08e830f2a1df41a48b7b081a0f141b6864923ae214a01dc667022e070201cc19b038100de4b785770b0a15f44b4896b0cca00dc2fa803912b605ac4b08f6912ba024400e40378aee25bc2be896b0cca17fc2b88585006e25a201cc96f0afa4b3c4b5403784822b74745896d0c8e1634495403581360a12018c023013100be14280a1002500ae497811d131d00a62ce8a528047008c0584015803a16fa007c015001e37342938dce802b003c01484e9007e003c6e6802919ea000c66980ff002a243c00792a71b9900560078dcd00060f4c28e8dc8801f373c00a800f1b92000c669802919ea00ac07f80eb0a5246fc097802d095a0922015cdcf001e37242948098802b12140178d17000600ac2508dcf002a02fa015c00f1b9200ac01f402f8006334c0c1800f1b9203ac0148cf508fe12b4784802b8a52373a007c02b1a2e0f9c8758c6f005e00a467a800319a603fc0a78035090a04943c886f5080e3c3c007402f9a2e000c0188cd28057000c28e802a801f0f9c5fb8463027631bc213800e805700ac256802f006b0f9c27b81651b3900be0018cd300522f2c67a402b8006147403b8d6518de373c0148cf50006334c07f814f005e00ac6e1850f0a2a11fc24281250dea3c3c90c8c9d08762652015c02919ea0f9c001802b19a500be0148cf507ce000c66984b900572f1424283f31b39000e6e780030a52149c6e481c51b99000e001849f0245000e01484e91b9a33d40a88049013202c426880031b920f6c4fb90eb1b8231bc01d83cf01c62f0c01587a2800700a467a8dcd09d2054402480eb07a62f0c3ce87a30e02054c001802b9d9a07d48c58d9c805300ac014812f005600a403b402b9b9e149c6e685291b920f9c5d680299b9e00a46e68527017e00a46e68159095a373c29380351b820f3c5e1879d1e1e00ec0178037005637240758eab080e411c6488c9d08ba030c0fa827f048239fc6b6402b806e00ac6e183db17ee107401bcdcf005237342938159095a00d46e083cf17861e74787802b1b8600bc63780e309d6372401b843b01e6265c7ed81da806f00bc00740359b9e00a46e68527095a00bc01a8407006e10546e4403782b203ac05f8eaa806b00ac6e1837107b200a46e681591b9e149c25688e30726197c01b8dc907a62f0c3ce87a1006a1c5482381591b9e129c28d8060806f00ac6e183d906e20e4c471865f1c7200a46e681591b9e149c47a8c9d006a1c446f1843f0a3900d66e780291b9a149c04c8c9d01be00ac6e184cd095a00bc78787b520da030c2918d1704821a840ca81a106b900ae0148dcd02b2373c29384ad005e0f245e1879d0ee6214c6e0802b1b9210540158dc9095a00a46e683c9005e05646e7852717861e743b983a306d6214c6e083a90f4600d489f80e301be31bc8238c9c806b07d42c18d9d00e63744009916503fa34e2015c4ad005e00a46e683c902b2373c2938bc30f3a1dcc1d4855b10a637043d180e503ea160470a8dd08053373c0148dc90a52131c017803f008200ac01a825701322b640ca82ea806b064c8038e4b0a3500a601a8029006d00d601a84c309922fa40aa8d9d19a612940868536806f00dc01a8485098e370c02684c3099212b40178be9093e126c24e8cd30a3a37042ab853710a61dd43b986f70ed21b2c09487cd03ea071c151853f214e34e201bc035098e370c1e2849b1b8100d60af8dcf024614a47ac8dc88053038c0148c6e805f00dc01a80b1006a00dc6e785290a4e37246e683e702be13bc242802e806b00d46e780990a52372428e81c0806f373c01b80391b9a149c04c4039884e373c2638dc3085210bc6e48b75193900de6e7813f006e00e429485271b923d646e64039824600de2428037005f00d466984271b9e14a42938dc91b9a0f9c873802f18de32740c9822716b2345a01bc4ad006a373c01c8dcd008637242168037193a064c0f94043806a147401f4039806a334c2138dcf098e00bc6e18c9d0852064c6e48d1703e600e43354035806a44f201ccbe901d2038c06f8d6d18de327482390e10822107c12f403781d60f4c0734035a25e19745f48035006e00fc8038dcf085e32740c98e4b03b500de0848dcf0a4e421c6e640359b86367415984ca806343ac0c4402f9b9e109c21793511b8500ae1c0919d03e500a606f8e4b193900562948d651b91004603492e6801f486464e400b801e01fc005400f872217947b4865f21da003c1f4846100a5003e1c885e502da392c7b4800b07be095a005c3910cbe063a000c00116c6) (ReplayFast.packedGroup 6 0x1c23988f90f361ec47b7804f008a13e497b83ef007e11cc28b802f0096136c71a8f2f002e0e6c3088930808b013c003803f0042145c47c87b108e613e41fd83f90b52169488581c11c3a207c3cd87970102210441e80448103059c239803f208a020c01b84db09da195c45384bf0206124c14992f8809f426c010404b8d42084c000802a800f001c010c021137e24dc02785f504ee07041aa86e712f1008601f84ad0a1e012c010808109be25042fa8277050a059c00981071b0e11fc242808313061a9c34c8d688103012c0108167002a00dc040809d13c502061a8938a804300fc287804f007e0a14050802080cb00040f74021895a0082027c357038100860048020809711cc01f850f09f61ecc773804f009625047ef8982809700fc287867f020e025c1ab85f501420a1401786ab0d5a012c68485e70d220dea027c11f0bea0ba4239803f0a1e13ec3d78739048217c40508251009e015c032806d10ca0764281802a80db025c08340658002020404c404f84820a14050803f0a1e12b424284db163501366ed83650025012e01f8985009a137c239861480870c8c1898a328083026c4da402782160a6c013818100ba0a0c8318f871f49006e05481a9146d00660488360802b041c00a8019012e0d54151802d0036265402180411325010e97881ed0b5617d2020c67b002a041c0118e1109be11cc3fd8ea50fe216a4179401b802a041c01182a3005a00641aa82df0082006c70888030d9e0eba020c02325e207b42fa80410a220bdc4dd40418bea0d146d1401b884e00540838023054600b44d585ef08aa00744a9860b00ae179c03c865b063a1f0c76c821d135d006605682a3020e00b400d812109be006400a80090082143c4bc401b80320a8c083802d015a005432692f1043e09ec2f8801b12e6032c194828f068a441c75885a11649006e978821f005a109c052850312f2254c4ba40198546041c016803f02d600541518107005a006470887fb0e9a1ff42fa835705be0cfc8e091ca80330a4417480150546041c016864d02424bc42fa834105561ff40218746802b0a8c083802d007e00643268015105e1fe470386a50bea012c0278b1309ba463c00d404f8032005441782e70ff1012e02580651c39005696e80190bda005200dc13300363a1c4dd830d04ea0d1c289808c802b0a8c083802d007e00642e792a7002a137c0f78beb1356020c0b388a90a06182a00ac0190b9e4a9c2bb8015054e041c00c85cf09b219fc041805702ea196c23d804f016214dc14e806c8163013c083808302e605d425682a30032173c26c864d0c6a02c41d8803304560a3c744832b103e010c39e8f13055a4b649a740b18c6a0b7c2688195032637c418183472381013e02b810701060a8c01682df007e006458986a3103e1e5470784d9009e0a8c083802d1626020c16f8db909a21a640ca8d9906c6368a027c65b1cde3d0c2818e5104a6013a00ac2a3020e00b400c867f204e19a458986a3103e1e54707822509b2005404180570cb611ec29b84cf076a05f200ad0270546041c01689750a06005200cc2a3020e00b416682a3020e00b44df803f090a140c4c783f503a226d423d80b10aee4b74417898310021fec04187b91d4a059c27e8b1300322a4c4e740b18cb612141518107005a26fc33d864d05be4b741478983010602d474589cb0a5e02dc4e78941063a07240588e2d1a6226d423686690b3102de1518107005a3a2c4e5857b0d8236ea05ac2a3020e00b496e8983090a020c0b3828f137e19340e180b5139e38fc4a0831d0f960aa44e5873f0e763da439c8ebb131e1f941fa85f509fa15d458940b5820e0a8c016803f03860a3c32682a3128247a418e82a90e7a1d043ae88051fd238442fa9285136902c633d864d08e6188c36e87410ff21a1c7088b06815b0a8c083802d007d029600e89028137047449a4099803a00aa048c323023902367048e1c80a7095402940898d6a004a043d27106c60d946a74073871e01cc11b4085a66a059c1aa833d005a49b432e8f61050a03140098a1b258a16f4289845680232234282838d002101fe95384f080fb07c45884079800224ca03bd157091e1eb2039c5270a56061c68f40718eca455a037cd132422319a026c01d1315005600a804c800b294c0028a2e80d338e40ea40658a261002031c51503a50186242808280bf075426a405d82160a0c10682c880b7081c10182c680ab084447d40538672003a026c01d131d012e1a385c48093105c0e0404388a219d45e2400b9d5e00ba003c11d126d000600089370a0626f401f86471f86204c3dc85df008626fc49b827d018e011c4ca40018002010c00389410c8e3f0c40887950c8e030433740018002140c361808b005d001e281893f00862744000803f1e760d5400389b325e207b41e04007836e002a000c043007e140c00389d1000204840e0809700170e544cd40018a06001c02189d10002011c4cd40018a0609542818007127e010c4e885d513020fdc0e092f10bea17f431083390001001e00392dd000e00fc005831900920484239850f0c8e40e414a87ee8093070418c92f1021e17d2005c007001600fc498804b009224d2025c6470ba222aa024c1c125e223cc2fa40078016010c496898312e600fc28885df0c8e22ac30c8121000e17d2005c00b0086)) (q (ReplayFast.packedGroup 6 0x1c013801e8067199c49a40318cce009c003804480530fd42118074803f007c082401d823a0072001c0030091009e001808a804b000c19040238006104a010c003060d007e0018a1e803b000c49f401b8006274200cc00315ad005600185088023000c485400980060cea003c0030d85001602980038042000c1988297000a001c82290030612141405180610aa61aac8274007800a141400a80090042000c0038331010a0d7c00180210662001c00a8085001200444fc80090042000c0038331000a2d54360800f032231fa008c00300420cc40038015010a352c1808009000a0a5c33f8543165e08bc999801100be16c458b805500b609b200ac00900422934001400982ce00840018007066200145aa82970a0a3af42d182850062002404b8463002a035c903803c802b001423180210006001c1988b550d6a286c6ab850f0036064463b40098042000c1988009000e00141168ebd050a2d5458b8cec8013000c01083310cfe399c004801504161a542b14015800600841988e6706aa352c00282971c720044903803100be0cdc0d840118042000c19888930e8a083403440098006008419883551a96001428282970cba019c0bc848702160a0c02e8068800b008400183310cba19fc2f38f61002a082c00480050ac6399c3558594800b002400180210662001c00a8ebd050a140c115822d111a001400c80d70216425c58b8033012e3bc40084019800608ac01083310a0600244468301002a19747ae842100f607b40c740058012059c010865d00060cc400a80311d7a00142f3850300ae1ad403b8a1a8013001401080030662140c00a847f1d7a0a14018900300120d5405389d30079005601080030cba0cc41654009850a001400180210662140c02b800706b608dc35a84db2589001601080030bce0cc4281865d1ec20a5c33f8b2f0aa601ac08c80051a961874446820b045d00160108003052e1974198806b01920214003400380060c340048029000a0d841074009800e000c004817b0062025c34c8f5b002a06c405384631de2140c84b863100fe08c200ac30b000700240bd801d000600c404b802300320a1468786070012001c34a8015065900660118007001205ec00180970062007400c80d70d2a042c84380150d5a00f451384630a06467200cc023000e00240bd8003012e00c400e848913d6008432e867f0032179c281801f004a181c2c9837b002a19941968415004d009650d86b5072a30a200fc00700624bc400f8a1b12a616e200dc463000e355c50d85bd0d6a01bc3d4801a8033001c004817b0006025c23180230062007400c92f1003e355c50d851118ee06440474019800e00240bd8003012e118c018801d141a181c00c817f02160cb2011c007001205ec001809700620074010865d1ec2118c28d9207036100661ab809e80070024003801d0d82146c0018e3900861bf400c401d891200846c980931eba41640c0400980120a1401180350c0e009407a801c804b00240118007006a00c40128ed30b22008432e867f219200dc28185490c6a01547508072806f008c0038009004a3b4c86480350062329403940358042197400386c11ec249bc0ed40258042001c3a58c550f8d008e00480230042001c01881230d82140c93780370471008e004800700461a6403e80fb0a0608e2011c00900463b4c142869921921a740d88269081e3b72011c0091da60a14003867f0d82432434e81b11dba029c207850304be00d48ce819d21aa119a004c0230412008c00980210cba001c33f869906b60c7c01280090cce14ec84340258062029c01e4023820e09f400381a9148a28bc0118024806f0aec2a040298352001a012c00702d20c4c0144021800e00b4083401d8cfe02e405985e70129005633f8144800f0054003803f126e070404b801d1262254c00b4015807e0054003802105d230aa010c021002a001c4968471004a005a010c007126d00564a08007802a015c010803725ba00dc08e8007136a260c35789cf045e48ac32489ca806f001c01b85030c16011c00e40378b46069c18885030382025c978805905a9009601d88a8802b001c01f804b009a00544c9847100da26d200ac1c1009a005401b864b254e00fc02592f50bce12140128fab0b5a025c0898513204100960268015006e4bd424286c1012e00942d6404d8096254c01f404ba5ea001c4d58015006e012c98a80258cce19742f3867f06620a5c005820b0aa601ac42680248097192c95389bf0bda046a022c285011100f60288527032d006600c893a800f012c003833d007a0114026404b807e12b426e804700c5011634c803d000e0cf425680450316021a022c03f000e00f426f83651acd00f6256803d0b223b4c27a8007067a00fc86f84df0d320bf201ec03f095a164476990df09ea00f2010c015006d001e0228131008a24dc003803f095a002413e8021002a137c01b80831ae10116022804b095a001c02780810012019401f8015006e020c6b8827d002e254c0238930810700fc14281ab020e025c6878dd30d3211546de8973062224c2040c0450096013c003803f095a24bc13e8009002a137c6b88037050a06ac4b88699062236f2027c4ff007d012e3608045800e00fc2878dda8043001c01f84ad09be085c6ec401780f224ba003c021007e145c70e881d0e9a) (q (ReplayFast.packedGroup 4 0x5436081a9015e02ac012800900460a5c32e8683001a068c459800b218e343c003400d80061b04011800f001a048c357847b0326134400186c10046003c32e8005024602ac01280091cde12ac8f882c3172a152c6b18b031b75002e0c984cb0502095c00c820515b1002628686091139001e00982e5246500060138007020e00041a8802e8003004400480270006002c00d8229008200840b38131005200ac26e801712822db400089a88037001c0174017823a206c00b4009820e006c01380030022001c00e89410c8e007c0048297018a486c005922b02ce273c5b686af0469007e0088027000600743238941000e031491589cf02662c4a00ec0270022001c0048005005e1cdc18682048037009c00181308023009c001801d00350026003801100110016018801f000a001c19e8fd1018900160028106803f041c00f8005800e0d4400240318006009a012c01f0006002c0128a21006205da012c0070435000e0038003020d004601280108007000c4a1401f800e007a018c345068e2882004c009001d002e00a8027064a0c9c01f8079126e11c411089410066001c0054027800e0012001c667044600c426f8037006a19dc333800306aa009c00381e9037e11cc2878167007230646ed82d300e1000e001868b1f2643ba01bc647006b) (ReplayFast.packedGroup 0 0x1020e009c00186c1005a0a5c05580252436009c0168003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30165 : (runProg 6 (evenMask 217) (s30165,get4 s30165 0) p30165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h27 h32 h46 h56 h60 h64 h78 h86 h91 h96 h109 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s30165 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),(R (R (R Z5029 u15 15) u109 109) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),(R Z6650 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2844 117),(R Z7848 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4098 u15 15),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z5352,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u121 Z2123 121),(R Z6883 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u1 Z392 1),Z4676,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1487,(R Z5827 u109 109),Z1487,Z1487⟩,⟨Z2321,(R Z7292 u64 64),Z2321,Z2321⟩,Z3422⟩,⟨⟨(R Z651 u109 109),(R Z4824 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1723,Z6274,Z1723,Z1723⟩,⟨(R u56 Z2673 56),Z7673,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3884,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R Z5072 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u110 Z1968 110),(R Z6712 u64 64),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z219 65),Z4198,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1282 u91 91),(R Z5551 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2176,(R Z7021 u64 64),Z2176,Z2176⟩,Z3211⟩,⟨⟨Z459,(R (R Z4745 u15 15) u78 78),Z459,Z459⟩,⟨(R u32 Z1513 32),Z5989,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2418,Z7386,Z2418,Z2418⟩,Z3495⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z4860 u78 78) u109 109),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨Z1782,Z6442,Z1782,Z1782⟩,⟨(R u53 Z2725 53),(R Z7700 u28 28),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3995 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1129,(R (R Z5158 u86 86) u112 112),Z1129,Z1129⟩,⟨Z2022,Z6767,Z2022,Z2022⟩,(R u121 Z2944 121)⟩,⟨⟨Z304,(R Z4482 u109 109),Z304,Z304⟩,⟨Z1330,Z5693,Z1330,Z1330⟩,⟨Z2217,(R Z7117 u64 64),Z2217,Z2217⟩,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩,⟨⟨Z532,(R (R Z4767 u78 78) u86 86),Z532,Z532⟩,⟨(R u32 Z1555 32),Z6070,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2576,Z7568,Z2576,Z2576⟩,Z3570⟩,⟨⟨Z859,(R (R Z4883 u78 78) u112 112),Z859,Z859⟩,⟨Z1817,(R Z6494 u28 28),Z1817,Z1817⟩,⟨(R u117 Z2745 117),(R Z7747 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4032 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1167,Z5247,Z1167,Z1167⟩,⟨Z2060,(R Z6837 u28 28),Z2060,Z2060⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z341 4),(R Z4594 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5768 u112 112),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u60 Z2254 60),(R Z7187 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3372⟩,⟨⟨(R u68 Z586 68),(R Z4789 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1608 32),(R Z6190 u28 28),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2635 u59 59),Z7644,(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3619⟩,⟨⟨(R u27 Z926 27),(R (R Z4972 u15 15) u112 112),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u68 Z1857 68),Z6550,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2763 53),(R Z7802 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1006 68),(R (R Z5040 u15 15) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1931,Z6666,Z1931,Z1931⟩,(R u117 Z2848 117)⟩,⟨⟨(R u1 Z180 1),(R Z4118 u15 15),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5382 u109 109),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2145,Z6930,Z2145,Z2145⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z415 65),Z4702,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1498,(R Z5845 u112 112),Z1498,Z1498⟩,⟨(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),(R Z7340 u111 111),(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u112 112)⟩,Z3430⟩,⟨⟨Z657,(R Z4840 u78 78),Z657,Z657⟩,⟨Z1736,Z6354,Z1736,Z1736⟩,⟨(R u60 (R u56 Z2683 56) 60),Z7680,(R u60 (R u56 Z2683 56) 60),(R u60 (R u56 Z2683 56) 60)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3954,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R (R Z5081 u86 86) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1982,Z6732,Z1982,Z1982⟩,(R u121 Z2932 121)⟩,⟨⟨Z248,Z4234,Z248,Z248⟩,⟨(R Z1310 u28 28),(R Z5567 u112 112),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2182,(R Z7036 u64 64),Z2182,Z2182⟩,(R Z3235 u64 64)⟩,⟨⟨Z466,(R (R Z4751 u78 78) u86 86),Z466,Z466⟩,⟨Z1517,Z6002,Z1517,Z1517⟩,⟨(R u16 Z2463 16),(R Z7501 u28 28),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3505⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R Z4867 u78 78),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨Z1790,Z6454,Z1790,Z1790⟩,⟨(R u53 Z2731 53),(R (R Z7711 u28 28) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4013 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1146,(R (R Z5170 u86 86) u109 109),Z1146,Z1146⟩,⟨(R Z2027 u111 111),Z6774,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z317,Z4510,Z317,Z317⟩,⟨Z1337,Z5720,Z1337,Z1337⟩,⟨Z2225,(R (R Z7127 u28 28) u64 64),Z2225,Z2225⟩,Z3323⟩,⟨⟨(R Z544 u91 91),(R Z4773 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1562 32),(R Z6126 u28 28),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2599,Z7621,Z2599,Z2599⟩,Z3577⟩,⟨⟨Z882,(R Z4889 u78 78),Z882,Z882⟩,⟨(R u4 Z1827 4),(R Z6513 u28 28),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2751 117),(R Z7758 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4048 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1176,(R Z5261 u112 112),Z1176,Z1176⟩,⟨(R (R Z2081 u112 112) u120 120),Z6843,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z4622 u109 109) u112 112),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1447,(R (R Z5789 u109 109) u112 112),Z1447,Z1447⟩,⟨Z2270,(R Z7227 u28 28),Z2270,Z2270⟩,Z3382⟩,⟨⟨Z609,(R Z4793 u78 78),Z609,Z609⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z6210,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨Z2649,(R Z7649 u111 111),Z2649,Z2649⟩,Z3633⟩,⟨⟨Z956,(R Z4997 u15 15),Z956,Z956⟩,⟨(R u68 Z1863 68),(R Z6568 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2806,(R (R Z7816 u64 64) u111 111),Z2806,Z2806⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1013 68),(R Z5056 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1954,(R Z6678 u111 111),Z1954,Z1954⟩,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u65 Z202 65),(R Z4126 u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),(R Z5396 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2159 u46 46),(R Z6970 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u110 Z3196 110)⟩,⟨⟨(R u65 Z424 65),(R (R Z4735 u15 15) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1502 32),Z5954,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2403,(R (R Z7352 u28 28) u64 64),Z2403,Z2403⟩,Z3469⟩,⟨⟨(R u16 Z666 16),(R Z4849 u78 78),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨Z1755,Z6370,Z1755,Z1755⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7688 u28 28),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3978 u78 78) u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R Z5113 u86 86),Z1082,Z1082⟩,⟨Z1998,Z6739,Z1998,Z1998⟩,(R u121 Z2936 121)⟩,⟨⟨Z254,Z4306,Z254,Z254⟩,⟨Z1316,Z5662,Z1316,Z1316⟩,⟨Z2193,Z7058,Z2193,Z2193⟩,Z3259⟩,⟨⟨Z490,(R (R Z4757 u78 78) u86 86),Z490,Z490⟩,⟨Z1533,Z6022,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7512 u28 28),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3531⟩,⟨⟨Z811,(R Z4871 u78 78),Z811,Z811⟩,⟨Z1802,Z6470,Z1802,Z1802⟩,⟨(R u117 Z2737 117),(R (R Z7724 u28 28) u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4022 u78 78) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1154,(R (R Z5176 u86 86) u112 112),Z1154,Z1154⟩,⟨Z2032,(R Z6818 u28 28),Z2032,Z2032⟩,(R u57 Z2952 57)⟩,⟨⟨Z327,Z4529,Z327,Z327⟩,⟨(R u27 Z1352 27),(R Z5731 u109 109),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R Z2237 u111 111),Z7135,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3339⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4777 u78 78) u112 112),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1593,Z6140,Z1593,Z1593⟩,⟨Z2607,(R Z7634 u28 28),Z2607,Z2607⟩,Z3594⟩,⟨⟨Z899,(R Z4903 u78 78),Z899,Z899⟩,⟨(R u4 Z1834 4),(R (R Z6530 u28 28) u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z7768 u64 64),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4068 u15 15),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1180,(R Z5278 u112 112),Z1180,Z1180⟩,⟨(R u57 Z2089 57),(R Z6855 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u68 Z366 68),(R Z4650 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1472,(R Z5797 u112 112),Z1472,Z1472⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R Z7247 u28 28) u64 64),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3388⟩,⟨⟨(R Z621 u15 15),(R Z4814 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1689 65),(R Z6232 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,Z7655,Z2661,Z2661⟩,Z3641⟩,⟨⟨(R Z968 u91 91),(R Z5011 u15 15),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1874 53),Z6610,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z7826 u64 64),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5064 u86 86),Z1023,Z1023⟩,⟨Z1963,(R (R Z6705 u64 64) u111 111),Z1963,Z1963⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z212 65),(R (R Z4164 u86 86) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1270 121),Z5403,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,(R Z6982 u28 28),Z2171,Z2171⟩,(R u110 Z3200 110)⟩,⟨⟨(R u65 Z431 65),(R (R Z4741 u15 15) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1509,Z5974,Z1509,Z1509⟩,⟨Z2409,(R Z7369 u64 64),Z2409,Z2409⟩,Z3475⟩,⟨⟨Z748,(R Z4854 u78 78),Z748,Z748⟩,⟨Z1763,Z6409,Z1763,Z1763⟩,⟨(R (R Z2718 u120 120) u124 124),(R (R Z7694 u28 28) u111 111),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3986 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1093,(R Z5143 u86 86),Z1093,Z1093⟩,⟨Z2009,Z6746,Z2009,Z2009⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4398,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1325,(R Z5687 u112 112),Z1325,Z1325⟩,⟨Z2207,(R Z7094 u64 64),Z2207,Z2207⟩,(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4761 u78 78) u86 86) u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z6038,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7530 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3540⟩,⟨⟨(R u65 Z845 65),(R (R Z4877 u78 78) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,(R Z6490 u64 64),Z1813,Z1813⟩,⟨(R u117 Z2741 117),(R (R (R Z7731 u28 28) u64 64) u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4026 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1161,Z5225,Z1161,Z1161⟩,⟨(R u56 Z2044 56),(R Z6828 u64 64),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u121 Z2977 121)⟩,⟨⟨Z332,Z4566,Z332,Z332⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z5737 u112 112),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2242,(R Z7162 u64 64),Z2242,Z2242⟩,Z3353⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4783 u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6158 u111 111),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2611,(R Z7638 u28 28),Z2611,Z2611⟩,Z3614⟩,⟨⟨(R Z915 u86 86),(R (R Z4919 u15 15) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1848 68),Z6541,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2759 53),(R Z7790 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4090 u15 15) u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u56 Z1186 56),(R Z5296 u112 112),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u57 Z2102 57),Z6872,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z379 68),(R Z4666 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1476,(R (R Z5817 u109 109) u112 112),Z1476,Z1476⟩,⟨(R Z2316 u46 46),(R Z7277 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3415⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4818 u78 78) u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u65 Z1700 65),Z6254,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2667 56),(R Z7666 u64 64),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3647⟩,⟨⟨(R u4 Z976 4),(R (R Z5021 u15 15) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),(R Z6628 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2820 53),(R Z7836 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z999 68),(R (R Z5034 u15 15) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),Z6654,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2845 117),(R (R Z7852 u64 64) u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4104 u15 15),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5356 u112 112),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 Z2125 121),(R Z6900 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u1 Z398 1),Z4686,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1495,(R Z5838 u112 112),Z1495,Z1495⟩,⟨(R u110 Z2391 110),Z7330,(R u110 Z2391 110),(R u110 Z2391 110)⟩,Z3424⟩,⟨⟨(R u16 Z653 16),(R Z4825 u78 78),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1729,Z6286,Z1729,Z1729⟩,⟨(R u60 Z2675 60),(R Z7675 u111 111),(R u60 Z2675 60),(R u60 Z2675 60)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1039 53),(R Z5074 u86 86),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u110 Z1970 110),Z6719,(R u110 Z1970 110),(R u110 Z1970 110)⟩,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z225,(R Z4222 u109 109),Z225,Z225⟩,⟨Z1288,(R Z5552 u112 112),Z1288,Z1288⟩,⟨Z2177,(R Z7026 u64 64),Z2177,Z2177⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z461,(R (R Z4746 u15 15) u78 78),Z461,Z461⟩,⟨(R u32 Z1514 32),Z5990,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2426 u15 15),(R Z7387 u64 64),(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3498⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R Z4861 u78 78) u112 112),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨Z1787,(R Z6449 u28 28),Z1787,Z1787⟩,⟨(R u53 Z2726 53),(R (R Z7702 u28 28) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3996 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1134,(R Z5164 u86 86),Z1134,Z1134⟩,⟨(R Z2024 u111 111),(R Z6768 u28 28),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z306 u15 15),(R Z4486 u112 112),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1331,(R Z5710 u112 112),Z1331,Z1331⟩,⟨Z2219,(R Z7118 u28 28),Z2219,Z2219⟩,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩,⟨⟨(R Z540 u91 91),(R Z4768 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1557 32),Z6074,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2581,(R Z7577 u64 64),Z2581,Z2581⟩,Z3572⟩,⟨⟨Z864,(R (R Z4884 u78 78) u112 112),Z864,Z864⟩,⟨Z1818,(R Z6502 u28 28),Z1818,Z1818⟩,⟨(R u117 Z2747 117),(R Z7753 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4044 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1169,(R Z5251 u112 112),Z1169,Z1169⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z6838 u28 28) u64 64),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4596 u112 112),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5769 u112 112),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u60 Z2259 60),(R Z7214 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3373⟩,⟨⟨(R u68 Z587 68),(R Z4790 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u16 Z1609 16) 32),Z6193,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2645,Z7645,Z2645,Z2645⟩,Z3620⟩,⟨⟨(R u27 Z928 27),(R Z4978 u15 15),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R u68 Z1859 68),(R Z6557 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2784 117),Z7806,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3873,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1008 68),(R (R Z5041 u15 15) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,(R Z6669 u64 64),Z1937,Z1937⟩,(R Z2857 u120 120)⟩,⟨⟨(R u1 Z182 1),(R Z4120 u15 15),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5383 u112 112),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2151,(R Z6931 u64 64),Z2151,Z2151⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4730,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1499,(R Z5852 u112 112),Z1499,Z1499⟩,⟨(R u110 (R (R Z2399 u78 78) u109 109) 110),(R Z7342 u64 64),(R u110 (R (R Z2399 u78 78) u109 109) 110),(R u110 (R (R Z2399 u78 78) u109 109) 110)⟩,Z3441⟩,⟨⟨Z658,(R (R Z4841 u78 78) u109 109),Z658,Z658⟩,⟨Z1738,(R Z6358 u28 28),Z1738,Z1738⟩,⟨(R u60 (R u56 Z2684 56) 60),(R Z7681 u64 64),(R u60 (R u56 Z2684 56) 60),(R u60 (R u56 Z2684 56) 60)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3974 u15 15) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R Z5086 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,Z6736,Z1984,Z1984⟩,(R u121 Z2933 121)⟩,⟨⟨Z249,Z4246,Z249,Z249⟩,⟨(R Z1311 u28 28),(R Z5570 u112 112),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2186,(R Z7042 u28 28),Z2186,Z2186⟩,Z3244⟩,⟨⟨Z476,(R (R Z4752 u78 78) u86 86),Z476,Z476⟩,⟨Z1518,Z6006,Z1518,Z1518⟩,⟨(R u16 Z2472 16),Z7502,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3506⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R Z4868 u78 78) u109 109),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1791,Z6455,Z1791,Z1791⟩,⟨(R u53 Z2732 53),(R Z7718 u28 28),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4015 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1151,(R (R Z5171 u86 86) u109 109),Z1151,Z1151⟩,⟨(R Z2028 u111 111),Z6777,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z321,Z4518,Z321,Z321⟩,⟨Z1338,Z5724,Z1338,Z1338⟩,⟨Z2230,Z7128,Z2230,Z2230⟩,Z3327⟩,⟨⟨(R Z545 u91 91),(R Z4774 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u27 Z1566 27),Z6129,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2600,(R Z7626 u64 64),Z2600,Z2600⟩,Z3589⟩,⟨⟨Z885,(R Z4893 u78 78),Z885,Z885⟩,⟨(R u4 Z1828 4),(R Z6514 u28 28),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2752 117),(R Z7760 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4052 u15 15) u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1177,Z5268,Z1177,Z1177⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6845 u111 111),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4626 u109 109),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1469,(R Z5790 u109 109),Z1469,Z1469⟩,⟨Z2272,Z7228,Z2272,Z2272⟩,Z3384⟩,⟨⟨Z618,(R Z4794 u78 78),Z618,Z618⟩,⟨Z1659,Z6214,Z1659,Z1659⟩,⟨Z2658,Z7650,Z2658,Z2658⟩,Z3635⟩,⟨⟨(R Z964 u91 91),(R Z5003 u15 15),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1864 68),Z6570,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z7817 u64 64),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3877,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1015 68),(R Z5061 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u110 Z1955 110),Z6682,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u65 Z206 65),(R Z4134 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1244 57),(R Z5397 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2161 u46 46),Z6972,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3197⟩,⟨⟨(R u65 Z427 65),(R (R Z4737 u15 15) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1503 32),Z5958,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2404,Z7356,Z2404,Z2404⟩,Z3470⟩,⟨⟨Z742,(R Z4850 u78 78),Z742,Z742⟩,⟨Z1760,Z6394,Z1760,Z1760⟩,⟨(R Z2715 u120 120),(R Z7689 u28 28),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3980 u78 78) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1087,(R Z5114 u86 86),Z1087,Z1087⟩,⟨Z2001,Z6740,Z2001,Z2001⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4310,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1317,(R Z5665 u112 112),Z1317,Z1317⟩,⟨Z2194,Z7062,Z2194,Z2194⟩,(R Z3260 u111 111)⟩,⟨⟨(R Z491 u78 78),(R (R Z4758 u78 78) u86 86),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z6026 u64 64),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7513 u28 28),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3534⟩,⟨⟨(R u1 Z814 1),(R Z4874 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,(R Z6481 u111 111),Z1803,Z1803⟩,⟨(R u117 Z2738 117),(R Z7725 u28 28),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4023 u78 78) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1157,(R (R Z5177 u86 86) u112 112),Z1157,Z1157⟩,⟨(R u56 Z2033 56),Z6819,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u57 Z2953 57)⟩,⟨⟨Z328,Z4530,Z328,Z328⟩,⟨(R u27 Z1353 27),(R Z5732 u112 112),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R Z2238 u111 111),(R Z7136 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3341⟩,⟨⟨(R u4 Z555 4),(R Z4778 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1594,Z6142,Z1594,Z1594⟩,⟨Z2608,(R Z7635 u28 28),Z2608,Z2608⟩,Z3595⟩,⟨⟨(R Z911 u86 86),(R (R Z4904 u15 15) u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1836 4),Z6533,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u56 (R u53 Z2756 53) 56),Z7782,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4078 u15 15),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1181,Z5280,Z1181,Z1181⟩,⟨(R u57 Z2095 57),(R Z6862 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u68 Z367 68),(R Z4653 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1473,(R Z5800 u112 112),Z1473,Z1473⟩,⟨(R Z2292 u124 124),Z7252,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3390⟩,⟨⟨Z637,(R Z4815 u78 78),Z637,Z637⟩,⟨(R u65 Z1692 65),Z6246,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,(R Z7657 u111 111),Z2663,Z2663⟩,Z3642⟩,⟨⟨(R Z969 u91 91),(R (R Z5014 u15 15) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1877 53),(R Z6618 u111 111),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2817 53),(R (R Z7831 u64 64) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),(R (R Z5065 u86 86) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u110 Z1964 110),(R (R Z6706 u64 64) u111 111),(R u110 Z1964 110),(R u110 Z1964 110)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z213 65),(R Z4166 u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1271 121),(R Z5525 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u110 Z2173 110),(R (R Z6991 u28 28) u64 64),(R u110 Z2173 110),(R u110 Z2173 110)⟩,(R u110 Z3203 110)⟩,⟨⟨Z436,(R (R Z4742 u15 15) u78 78),Z436,Z436⟩,⟨Z1510,Z5978,Z1510,Z1510⟩,⟨Z2412,Z7381,Z2412,Z2412⟩,Z3488⟩,⟨⟨(R Z752 u80 80),(R Z4857 u78 78),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1765,Z6418,Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R Z7695 u28 28),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3988 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1095,(R (R Z5149 u86 86) u109 109),Z1095,Z1095⟩,⟨Z2010,(R Z6747 u64 64),Z2010,Z2010⟩,(R u121 Z2941 121)⟩,⟨⟨Z281,Z4414,Z281,Z281⟩,⟨Z1326,(R Z5688 u112 112),Z1326,Z1326⟩,⟨(R Z2210 u59 59),(R Z7106 u64 64),(R Z2210 u59 59),(R Z2210 u59 59)⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨Z520,(R (R Z4762 u78 78) u86 86),Z520,Z520⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z6054,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7556 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3563⟩,⟨⟨(R u65 Z849 65),(R (R Z4878 u78 78) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,(R Z6491 u64 64),Z1814,Z1814⟩,⟨(R u117 Z2742 117),(R (R Z7732 u28 28) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4027 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1163,(R Z5228 u112 112),Z1163,Z1163⟩,⟨(R u56 Z2047 56),(R Z6829 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u121 Z2978 121)⟩,⟨⟨Z334,Z4582,Z334,Z334⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z5754 u112 112),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z2243,(R Z7166 u64 64),Z2243,Z2243⟩,Z3355⟩,⟨⟨(R u68 Z574 68),(R Z4785 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6162,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2613,(R (R Z7640 u28 28) u111 111),Z2613,Z2613⟩,Z3615⟩,⟨⟨(R Z916 u86 86),(R Z4926 u15 15),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1851 68),Z6545,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2760 53),(R (R Z7795 u64 64) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4092 u15 15) u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R Z5297 u112 112),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R u121 Z2112 121),(R Z6873 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z384 u80 80),(R Z4670 u112 112),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1479,(R (R Z5818 u109 109) u112 112),Z1479,Z1479⟩,⟨(R Z2318 u46 46),(R Z7282 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3417⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4819 u78 78) u112 112),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u65 Z1703 65),Z6262,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u60 Z2668 60),Z7667,(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3651⟩,⟨⟨(R u4 Z980 4),(R (R Z5022 u15 15) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1891 53),Z6630,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2821 53),(R (R Z7841 u64 64) u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u68 Z1002 68),(R (R Z5035 u15 15) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1913 117),(R Z6661 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2846 117)⟩,⟨⟨Z175,(R Z4114 u15 15),Z175,Z175⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5366 u112 112),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2136,Z6904,Z2136,Z2136⟩,Z3158⟩,⟨⟨(R u1 Z401 1),Z4690,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1496,(R Z5841 u112 112),Z1496,Z1496⟩,⟨(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112),(R Z7332 u28 28),(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2396 u78 78) u109 109) 110) u112 112)⟩,Z3425⟩,⟨⟨(R u16 Z654 16),(R Z4838 u78 78),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1734,(R Z6290 u64 64),Z1734,Z1734⟩,⟨(R u60 (R u56 Z2677 56) 60),(R Z7677 u64 64),(R u60 (R u56 Z2677 56) 60),(R u60 (R u56 Z2677 56) 60)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1041 53),(R Z5076 u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1973,Z6725,Z1973,Z1973⟩,(R u121 Z2930 121)⟩,⟨⟨Z228,(R Z4226 u112 112),Z228,Z228⟩,⟨Z1296,(R (R Z5559 u109 109) u112 112),Z1296,Z1296⟩,⟨Z2178,(R Z7030 u64 64),Z2178,Z2178⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z462,(R (R Z4749 u15 15) u78 78),Z462,Z462⟩,⟨(R u32 Z1515 32),Z5994,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2459,(R (R Z7396 u64 64) u111 111),Z2459,Z2459⟩,Z3500⟩,⟨⟨(R Z757 u111 111),(R Z4862 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1788,(R Z6450 u28 28),Z1788,Z1788⟩,⟨(R u53 Z2728 53),(R Z7703 u28 28),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3730⟩⟩,⟨⟨⟨Z88,(R Z4008 u78 78),Z88,Z88⟩,⟨Z1135,(R (R (R Z5165 u86 86) u109 109) u112 112),Z1135,Z1135⟩,⟨(R Z2025 u111 111),Z6769,(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z2946⟩,⟨⟨Z315,Z4490,Z315,Z315⟩,⟨Z1335,(R Z5717 u109 109),Z1335,Z1335⟩,⟨Z2223,(R Z7119 u28 28),Z2223,Z2223⟩,Z3317⟩,⟨⟨Z541,(R Z4770 u78 78),Z541,Z541⟩,⟨(R u32 (R u27 Z1558 27) 32),Z6078,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨Z2582,(R Z7586 u28 28),Z2582,Z2582⟩,Z3574⟩,⟨⟨Z877,(R (R Z4887 u78 78) u112 112),Z877,Z877⟩,⟨(R u4 Z1822 4),(R Z6506 u28 28),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),Z7754,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4045 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1172,Z5259,Z1172,Z1172⟩,⟨(R Z2078 u112 112),Z6839,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z346 4),Z4598,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5772 u112 112),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u60 Z2261 60),Z7220,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3375⟩,⟨⟨(R u68 Z592 68),(R (R Z4791 u78 78) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6202,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2647,Z7646,Z2647,Z2647⟩,Z3625⟩,⟨⟨(R u27 Z935 27),(R Z4991 u15 15),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1860 68),Z6561,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2785 117),(R Z7807 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1010 68),(R Z5042 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1945 u46 46),(R Z6670 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u56 Z2878 56)⟩,⟨⟨(R u1 Z186 1),(R Z4122 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1235,Z5389,Z1235,Z1235⟩,⟨Z2152,Z6964,Z2152,Z2152⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4733 u15 15) u78 78) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1500,Z5856,Z1500,Z1500⟩,⟨(R (R u110 (R Z2400 u78 78) 110) u112 112),(R Z7343 u28 28),(R (R u110 (R Z2400 u78 78) 110) u112 112),(R (R u110 (R Z2400 u78 78) 110) u112 112)⟩,Z3445⟩,⟨⟨(R u16 Z663 16),(R (R Z4842 u78 78) u112 112),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1744,Z6361,Z1744,Z1744⟩,⟨Z2696,(R (R Z7686 u64 64) u111 111),Z2696,Z2696⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3976 u15 15) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R Z5104 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1986,(R Z6737 u28 28),Z1986,Z1986⟩,(R u121 Z2934 121)⟩,⟨⟨Z250,Z4250,Z250,Z250⟩,⟨(R Z1312 u28 28),(R Z5571 u112 112),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2189,(R Z7052 u64 64),Z2189,Z2189⟩,Z3246⟩,⟨⟨(R Z487 u78 78),(R (R Z4754 u78 78) u86 86),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1519,Z6010,Z1519,Z1519⟩,⟨(R (R Z2475 u46 46) u64 64),Z7510,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3527⟩,⟨⟨(R u32 (R u16 Z778 16) 32),(R (R Z4869 u78 78) u112 112),(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1792,Z6456,Z1792,Z1792⟩,⟨(R u53 Z2735 53),(R (R Z7720 u28 28) u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4018 u78 78) u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1152,(R (R Z5172 u86 86) u112 112),Z1152,Z1152⟩,⟨(R Z2029 u111 111),(R Z6778 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z322,(R Z4522 u109 109),Z322,Z322⟩,⟨Z1339,(R (R Z5725 u109 109) u112 112),Z1339,Z1339⟩,⟨Z2235,Z7131,Z2235,Z2235⟩,Z3331⟩,⟨⟨Z546,(R Z4775 u78 78),Z546,Z546⟩,⟨Z1568,Z6130,Z1568,Z1568⟩,⟨Z2601,(R (R Z7631 u64 64) u111 111),Z2601,Z2601⟩,Z3591⟩,⟨⟨Z887,(R Z4896 u78 78),Z887,Z887⟩,⟨(R u4 Z1831 4),(R Z6526 u28 28),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2753,(R Z7762 u64 64),Z2753,Z2753⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4056 u15 15),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1178,(R Z5270 u112 112),Z1178,Z1178⟩,⟨Z2083,Z6846,Z2083,Z2083⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨(R u4 Z353 4),(R Z4642 u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1470,(R Z5795 u109 109),Z1470,Z1470⟩,⟨(R (R Z2289 u112 112) u124 124),Z7230,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3385⟩,⟨⟨Z619,(R Z4797 u78 78),Z619,Z619⟩,⟨(R u1 Z1663 1),Z6226,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R Z7651 u64 64),Z2659,Z2659⟩,Z3637⟩,⟨⟨Z966,(R (R Z5004 u15 15) u109 109),Z966,Z966⟩,⟨Z1865,Z6602,Z1865,Z1865⟩,⟨(R u56 (R u53 Z2808 53) 56),Z7821,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3878,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1016 68),(R Z5062 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u110 Z1961 110),(R Z6686 u64 64),(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u65 Z207 65),(R Z4142 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5401 u112 112),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u110 Z2163 110),Z6976,(R u110 Z2163 110),(R u110 Z2163 110)⟩,(R u110 Z3198 110)⟩,⟨⟨(R u65 Z428 65),(R (R Z4739 u15 15) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1504 32),Z5962,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2406,Z7357,Z2406,Z2406⟩,Z3471⟩,⟨⟨Z743,(R (R Z4851 u78 78) u109 109),Z743,Z743⟩,⟨Z1761,(R Z6398 u64 64),Z1761,Z1761⟩,⟨(R Z2716 u124 124),(R Z7691 u28 28),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3982 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,(R (R Z5131 u86 86) u112 112),Z1088,Z1088⟩,⟨Z2004,Z6742,Z2004,Z2004⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z277 u86 86),Z4382,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1319,(R Z5673 u112 112),Z1319,Z1319⟩,⟨Z2196,(R Z7067 u64 64),Z2196,Z2196⟩,(R Z3261 u111 111)⟩,⟨⟨(R Z492 u78 78),(R (R Z4759 u78 78) u86 86),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z6028 u64 64),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7520 u28 28),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3536⟩,⟨⟨(R u65 Z840 65),(R Z4875 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,Z6486,Z1805,Z1805⟩,⟨(R u117 Z2739 117),(R (R Z7726 u28 28) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4024 u78 78) u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1158,(R Z5201 u112 112),Z1158,Z1158⟩,⟨(R u56 Z2038 56),Z6823,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u57 Z2955 57)⟩,⟨⟨Z329,Z4546,Z329,Z329⟩,⟨(R u27 Z1355 27),(R Z5733 u112 112),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R Z2240 u111 111),(R Z7151 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3351⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4779 u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1595,Z6146,Z1595,Z1595⟩,⟨Z2609,(R Z7636 u28 28),Z2609,Z2609⟩,Z3596⟩,⟨⟨(R Z913 u86 86),(R (R Z4911 u15 15) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1837 4),Z6537,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z7784 u111 111),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4080 u15 15),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,(R (R Z5285 u109 109) u112 112),Z1182,Z1182⟩,⟨(R u57 Z2097 57),(R Z6868 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R u68 Z372 68),(R Z4654 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1474,(R Z5801 u112 112),Z1474,Z1474⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7256 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3412⟩,⟨⟨Z639,(R Z4816 u78 78),Z639,Z639⟩,⟨(R u65 Z1694 65),(R Z6250 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,(R Z7659 u64 64),Z2665,Z2665⟩,Z3644⟩,⟨⟨Z970,(R Z5015 u15 15),Z970,Z970⟩,⟨(R u53 Z1879 53),Z6622,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2818 53),(R Z7832 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3882,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),(R (R Z5066 u86 86) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u110 Z1965 110),(R (R Z6708 u64 64) u111 111),(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z214 65),(R Z4182 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1279 121),(R Z5535 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2174 110),(R Z7000 u64 64),(R u110 Z2174 110),(R u110 Z2174 110)⟩,(R u110 Z3204 110)⟩,⟨⟨Z440,(R (R (R Z4743 u15 15) u78 78) u109 109),Z440,Z440⟩,⟨(R u32 Z1511 32),Z5982,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2413,(R Z7382 u64 64),Z2413,Z2413⟩,Z3489⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z4858 u78 78),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨Z1770,Z6422,Z1770,Z1770⟩,⟨(R u53 Z2722 53),(R (R Z7696 u28 28) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3993 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1098,(R (R Z5150 u86 86) u112 112),Z1098,Z1098⟩,⟨Z2013,Z6752,Z2013,Z2013⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z302 u15 15),Z4418,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1328,(R Z5691 u112 112),Z1328,Z1328⟩,⟨(R Z2212 u59 59),(R Z7107 u28 28),(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z523,(R (R Z4763 u78 78) u86 86),Z523,Z523⟩,⟨Z1553,Z6061,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7565 u64 64) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3566⟩,⟨⟨(R u65 Z851 65),(R (R Z4881 u78 78) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,(R Z6492 u64 64),Z1815,Z1815⟩,⟨(R u117 Z2743 117),Z7736,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4029 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1164,Z5229,Z1164,Z1164⟩,⟨Z2052,(R Z6830 u28 28),Z2052,Z2052⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z335 4),Z4586,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5755,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u60 Z2245 60),(R (R Z7171 u64 64) u111 111),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3357⟩,⟨⟨(R u68 Z580 68),(R Z4787 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6166 u64 64),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2623,(R Z7641 u28 28),Z2623,Z2623⟩,Z3616⟩,⟨⟨Z917,(R (R Z4930 u15 15) u112 112),Z917,Z917⟩,⟨(R u68 Z1853 68),Z6546,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2761 53),Z7797,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4094 u15 15) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z5298,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R u121 Z2117 121),(R Z6877 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z387,(R Z4672 u112 112),Z387,Z387⟩,⟨Z1481,(R (R Z5821 u109 109) u112 112),Z1481,Z1481⟩,⟨(R Z2319 u46 46),(R Z7286 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3418⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4820 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1706,Z6266,Z1706,Z1706⟩,⟨(R u60 (R u56 Z2671 56) 60),Z7671,(R u60 (R u56 Z2671 56) 60),(R u60 (R u56 Z2671 56) 60)⟩,Z3672⟩,⟨⟨(R u4 Z982 4),(R Z5024 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),Z6634,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2822 53),(R Z7842 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1004 68),(R (R Z5037 u15 15) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,(R Z6662 u111 111),Z1924,Z1924⟩,(R u117 Z2847 117)⟩,⟨⟨(R u1 Z176 1),(R Z4116 u15 15),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5375 u112 112),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2140,(R Z6916 u64 64),Z2140,Z2140⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u1 Z402 1),Z4692,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1497,(R Z5842 u112 112),Z1497,Z1497⟩,⟨(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112),Z7333,(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112),(R (R u110 (R (R Z2397 u78 78) u109 109) 110) u112 112)⟩,Z3427⟩,⟨⟨(R u16 Z655 16),(R Z4839 u78 78),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨Z1735,Z6350,Z1735,Z1735⟩,⟨(R u60 Z2681 60),(R Z7679 u111 111),(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3950,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R Z5077 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,(R Z6730 u64 64),Z1977,Z1977⟩,(R u121 Z2931 121)⟩,⟨⟨Z242,Z4230,Z242,Z242⟩,⟨Z1305,(R Z5566 u112 112),Z1305,Z1305⟩,⟨(R u110 Z2180 110),(R (R Z7035 u64 64) u111 111),(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z464,(R (R Z4750 u15 15) u78 78),Z464,Z464⟩,⟨(R u32 Z1516 32),Z5998,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u16 Z2461 16),(R Z7397 u64 64),(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3501⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R Z4863 u78 78),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨Z1789,Z6453,Z1789,Z1789⟩,⟨(R u53 Z2729 53),(R (R Z7704 u28 28) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4011 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1137,(R (R Z5167 u86 86) u109 109),Z1137,Z1137⟩,⟨Z2026,Z6773,Z2026,Z2026⟩,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z316,Z4506,Z316,Z316⟩,⟨Z1336,(R Z5718 u112 112),Z1336,Z1336⟩,⟨Z2224,(R Z7126 u28 28),Z2224,Z2224⟩,Z3319⟩,⟨⟨(R Z543 u91 91),(R Z4772 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z6106,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨Z2598,Z7592,Z2598,Z2598⟩,Z3575⟩,⟨⟨Z879,(R (R Z4888 u78 78) u112 112),Z879,Z879⟩,⟨(R u4 Z1825 4),(R Z6510 u28 28),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2749 117),(R Z7756 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4046 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1175,(R Z5260 u109 109),Z1175,Z1175⟩,⟨(R (R Z2080 u112 112) u120 120),Z6842,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z347 4),Z4614,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5773 u112 112),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2264,Z7225,Z2264,Z2264⟩,Z3376⟩,⟨⟨Z599,(R (R Z4792 u78 78) u112 112),Z599,Z599⟩,⟨(R u32 (R u16 Z1620 16) 32),Z6206,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2648,Z7647,Z2648,Z2648⟩,Z3632⟩,⟨⟨Z940,(R (R Z4995 u15 15) u112 112),Z940,Z940⟩,⟨(R u68 Z1862 68),Z6562,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2787 117),(R Z7811 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),(R Z5050 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u110 Z1952 110),(R Z6672 u64 64),(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u1 Z192 1),(R Z4124 u86 86),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5390 u109 109) u112 112),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2157 u46 46),Z6969,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u65 Z422 65),(R (R Z4734 u15 15) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1501 32),Z5914,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2402,(R Z7344 u28 28),Z2402,Z2402⟩,Z3446⟩,⟨⟨(R u16 Z664 16),(R Z4848 u78 78),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨Z1746,Z6362,Z1746,Z1746⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7687 u64 64),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3977 u78 78) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u86 86),(R (R Z5108 u86 86) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1995,Z6738,Z1995,Z1995⟩,(R u121 Z2935 121)⟩,⟨⟨Z251,Z4290,Z251,Z251⟩,⟨Z1315,Z5657,Z1315,Z1315⟩,⟨Z2190,Z7056,Z2190,Z2190⟩,(R Z3258 u111 111)⟩,⟨⟨(R Z488 u78 78),(R (R Z4756 u78 78) u86 86),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1520,(R Z6018 u111 111),Z1520,Z1520⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7511 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3530⟩,⟨⟨(R u16 (R Z780 u15 15) 16),(R Z4870 u78 78),(R u16 (R Z780 u15 15) 16),(R u16 (R Z780 u15 15) 16)⟩,⟨Z1796,Z6462,Z1796,Z1796⟩,⟨(R u53 Z2736 53),(R (R Z7722 u28 28) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4020 u78 78) u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1153,(R (R Z5173 u86 86) u112 112),Z1153,Z1153⟩,⟨Z2030,(R Z6805 u64 64),Z2030,Z2030⟩,(R u57 Z2951 57)⟩,⟨⟨Z323,(R Z4526 u112 112),Z323,Z323⟩,⟨Z1340,(R Z5727 u109 109),Z1340,Z1340⟩,⟨(R Z2236 u111 111),(R Z7134 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3337⟩,⟨⟨(R u4 Z548 4),(R (R Z4776 u78 78) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u27 Z1571 27),Z6138,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2602,(R Z7633 u28 28),Z2602,Z2602⟩,Z3593⟩,⟨⟨Z888,(R Z4897 u78 78),Z888,Z888⟩,⟨(R u4 Z1833 4),(R (R Z6529 u28 28) u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u56 (R u53 Z2754 53) 56),(R (R Z7767 u64 64) u111 111),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4066 u15 15),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1179,(R Z5277 u109 109),Z1179,Z1179⟩,⟨(R u57 Z2086 57),(R Z6847 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,⟨⟨(R u68 Z361 68),(R Z4649 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1471,(R Z5796 u112 112),Z1471,Z1471⟩,⟨(R Z2290 u112 112),(R Z7237 u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3386⟩,⟨⟨(R Z620 u15 15),(R Z4798 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1680,(R Z6230 u64 64),Z1680,Z1680⟩,⟨Z2660,Z7654,Z2660,Z2660⟩,Z3639⟩,⟨⟨(R Z967 u91 91),(R (R Z5005 u15 15) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,Z6606,Z1871,Z1871⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z7822 u64 64),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,(R Z5063 u86 86),Z1018,Z1018⟩,⟨Z1962,(R Z6702 u111 111),Z1962,Z1962⟩,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u65 Z208 65),(R (R Z4162 u86 86) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1268 121),(R Z5402 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u110 Z2169 110),(R Z6981 u64 64),(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3199⟩,⟨⟨(R u65 Z430 65),(R (R Z4740 u15 15) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1505,Z5966,Z1505,Z1505⟩,⟨Z2407,(R Z7361 u64 64),Z2407,Z2407⟩,Z3472⟩,⟨⟨Z745,(R (R Z4852 u78 78) u112 112),Z745,Z745⟩,⟨Z1762,(R Z6406 u28 28),Z1762,Z1762⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7692 u28 28),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3984 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1090,(R (R Z5141 u86 86) u112 112),Z1090,Z1090⟩,⟨Z2007,(R Z6745 u111 111),Z2007,Z2007⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4394 u112 112),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1322,(R (R Z5680 u109 109) u112 112),Z1322,Z1322⟩,⟨Z2198,(R Z7084 u28 28),Z2198,Z2198⟩,(R Z3263 u111 111)⟩,⟨⟨Z493,(R (R (R Z4760 u78 78) u86 86) u109 109),Z493,Z493⟩,⟨(R (R Z1549 u78 78) u96 96),Z6030,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7521 u28 28) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3539⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,(R Z6489 u64 64),Z1808,Z1808⟩,⟨(R u117 Z2740 117),(R (R Z7730 u28 28) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3753⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4025 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1160,Z5224,Z1160,Z1160⟩,⟨(R u56 Z2042 56),Z6827,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u57 Z2956 57)⟩,⟨⟨Z330,(R Z4564 u112 112),Z330,Z330⟩,⟨(R u27 Z1358 27),(R Z5736 u112 112),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2241 u111 111),(R Z7157 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3352⟩,⟨⟨(R u4 Z561 4),(R Z4782 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1599,Z6150,Z1599,Z1599⟩,⟨Z2610,(R Z7637 u28 28),Z2610,Z2610⟩,Z3613⟩,⟨⟨Z914,(R (R (R Z4914 u15 15) u86 86) u112 112),Z914,Z914⟩,⟨(R u4 Z1838 4),Z6538,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2758 53),(R Z7786 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4082 u15 15),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1184 32),(R Z5293 u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2100 57),(R Z6871 u111 111),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z373 68),(R Z4656 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1475,Z5806,Z1475,Z1475⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7271 u64 64),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3413⟩,⟨⟨(R Z646 u78 78),(R Z4817 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1698 65),Z6253,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z7665,Z2666,Z2666⟩,Z3645⟩,⟨⟨(R u4 Z973 4),(R Z5016 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1885 53),(R Z6626 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2819 53),(R Z7834 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1036 53),(R Z5071 u86 86),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1966,(R Z6710 u64 64),Z1966,Z1966⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z218 65),Z4190,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1280 121),(R Z5544 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2175 110),(R Z7015 u64 64),(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3206⟩,⟨⟨Z453,(R (R (R Z4744 u15 15) u78 78) u112 112),Z453,Z453⟩,⟨(R u32 Z1512 32),(R Z5986 u28 28),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2415,(R Z7385 u111 111),Z2415,Z2415⟩,Z3491⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z4859 u78 78),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1777,Z6426,Z1777,Z1777⟩,⟨(R u53 Z2724 53),(R Z7699 u28 28),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3994 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1100,(R (R Z5157 u86 86) u109 109),Z1100,Z1100⟩,⟨Z2016,(R Z6763 u64 64),Z2016,Z2016⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z303 u15 15),Z4470,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1329,(R Z5692 u112 112),Z1329,Z1329⟩,⟨(R Z2213 u59 59),Z7108,(R Z2213 u59 59),(R Z2213 u59 59)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨Z526,(R (R Z4766 u78 78) u86 86),Z526,Z526⟩,⟨(R u32 (R u27 Z1554 27) 32),Z6062,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2560,(R Z7567 u28 28),Z2560,Z2560⟩,Z3568⟩,⟨⟨(R u65 Z854 65),(R (R Z4882 u78 78) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1816,(R Z6493 u28 28),Z1816,Z1816⟩,⟨(R u117 Z2744 117),(R Z7740 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4030 u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1165,Z5234,Z1165,Z1165⟩,⟨Z2057,(R Z6832 u28 28),Z2057,Z2057⟩,(R u121 Z2980 121)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4593 u112 112),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5761 u109 109) u112 112),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u60 Z2248 60),(R Z7172 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3359⟩,⟨⟨(R u68 Z581 68),(R Z4788 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6168 u64 64),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2634 u59 59),(R (R Z7642 u28 28) u64 64),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3617⟩,⟨⟨(R u27 Z922 27),(R (R Z4945 u15 15) u112 112),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u68 Z1854 68),Z6549,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2762 53),Z7801,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4095 u15 15) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z5333 u112 112),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨(R u121 Z2119 121),(R (R Z6882 u64 64) u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u1 Z389 1),Z4674,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1485,(R (R Z5822 u109 109) u112 112),Z1485,Z1485⟩,⟨(R Z2320 u46 46),(R (R Z7291 u64 64) u111 111),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3420⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4821 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1712,Z6270,Z1712,Z1712⟩,⟨(R u56 Z2672 56),(R Z7672 u64 64),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3674⟩,⟨⟨(R u4 Z986 4),(R Z5028 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1903 117),Z6646,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2843 117),(R (R Z7847 u64 64) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30165 ok30165)
