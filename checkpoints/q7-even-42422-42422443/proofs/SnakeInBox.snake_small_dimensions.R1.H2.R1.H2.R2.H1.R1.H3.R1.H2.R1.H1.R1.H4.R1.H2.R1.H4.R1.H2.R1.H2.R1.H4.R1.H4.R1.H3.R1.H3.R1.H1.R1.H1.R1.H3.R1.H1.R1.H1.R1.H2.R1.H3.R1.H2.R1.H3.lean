import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s30671 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117653515763719) (lf 90117) (lf 90117)) (node (lf 8412526037914533249156) (lf 7527109347266800336942) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 7010483400919983849484) (lf 15638077641) (lf 15638077641)) (node (lf 2056403) (lf 1153018272770555942) (lf 2056403) (lf 2056403))) (node (node (lf 1138699) (lf 102262098051079) (lf 1138699) (lf 1138699)) (node (lf 105015240155307) (lf 98963563429940) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448521) (lf 1153024868229808142) (lf 14027448521) (lf 14027448521)) (node (lf 1148555360443678910) (lf 140751985377368) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5570207763) (lf 963865983540641820) (lf 5570207763) (lf 5570207763)) (node (lf 4228177943) (lf 9298122896727891165262) (lf 4228177943) (lf 4228177943)) (node (lf 69825364418639) (lf 7969876226739257507860) (lf 69825364418639) (lf 69825364418639)) (lf 3309873)) (node (node (lf 837756402512576650) (lf 95668115505198) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139650796044446) (lf 846766896543399972) (lf 139650796044446) (lf 139650796044446)) (node (lf 909387) (lf 990896381961420826) (lf 909387) (lf 909387)) (lf 3277151))) (node (node (node (lf 1597579) (lf 112160790339660) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 927837188266770478) (lf 15637749927) (lf 15637749927)) (node (lf 12249124496039062568972) (lf 855785093665898508) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980549813) (lf 936849889374634032) (lf 16980549813) (lf 16980549813))) (node (node (lf 15944059559947) (lf 1135020364721520718) (lf 15944059559947) (lf 15944059559947)) (node (lf 1450033) (lf 927843783860142138) (lf 1450033) (lf 1450033)) (node (lf 117661905731730) (lf 7305586274501646270484) (lf 117661905731730) (lf 117661905731730)) (node (lf 3326217) (lf 1044938474623057980) (lf 3326217) (lf 3326217))) (node (node (lf 29139004497941) (lf 918836583665713180) (lf 29139004497941) (lf 29139004497941)) (node (lf 32439015923739) (lf 125351037190228) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752254075040) (lf 990876590483390486) (lf 140752254075040) (lf 140752254075040)) (lf 3522875)) (node (node (lf 10478020867438799962124) (lf 918836589168787514) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13624729795) (lf 14765457507) (lf 13624729795) (lf 13624729795)) (node (lf 1941613) (lf 6936768493214165762080) (lf 1941613) (lf 1941613)) (lf 3441009))) (node (node (node (lf 319495) (lf 918829986595848197) (lf 319495) (lf 319495)) (node (lf 1400971) (lf 1135002771931217966) (lf 1400971) (lf 1400971)) (node (lf 8707854109071898132676) (lf 1153040261258608652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056379) (lf 1153029268558086192) (lf 2056379) (lf 2056379))) (node (node (lf 113811198713999) (lf 8926396506) (lf 113811198713999) (lf 113811198713999)) (node (lf 417811) (lf 1026922976333479994) (lf 417811) (lf 417811)) (node (lf 52232641372183) (lf 7674566191972782178324) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 8560226106682844512324) (lf 3162391) (lf 3162391))) (node (node (lf 118208171532435) (lf 1144026463994478620) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124085) (lf 1135024762163953750) (lf 4094124085) (lf 4094124085)) (node (lf 134705543946405) (lf 990895282181341206) (lf 134705543946405) (lf 134705543946405)) (lf 3227975)) (node (node (lf 855771900802154638) (lf 963883580558852174) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1630279) (lf 140750105829436) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 990895282852429856) (lf 7584210991) (lf 7584210991)) (lf 3539321))) (node (node (node (lf 79791760605869320014184452) (lf 1135006070465789957) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15906152589) (lf 9371864822732938641460) (lf 15906152589) (lf 15906152589)) (node (lf 113813078204559) (lf 6494001589552452780046) (lf 113813078204559) (lf 113813078204559)) (node (lf 9445872513900345131228) (lf 103366441812028) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5436088337) (lf 98966650126364) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740181) (lf 1144026463994544204) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973385289) (lf 882806691967041556) (lf 5973385289) (lf 5973385289)) (node (lf 3277089) (lf 120960775340120) (lf 3277089) (lf 3277089))) (node (node (lf 10805780629) (lf 117655261069340) (lf 10805780629) (lf 10805780629)) (node (lf 516155) (lf 138003474382860) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 990883187821690906) (lf 1908841) (lf 1908841)) (lf 3473749)) (node (node (lf 12013887651) (lf 1144031963700510806) (lf 12013887651) (lf 12013887651)) (node (lf 5973286983) (lf 7010429357724455305228) (lf 5973286983) (lf 5973286983)) (node (lf 13577312605488510992432) (lf 1153040262600785952) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539327)))) (node (node (node (node (lf 548875) (lf 125353251864604) (lf 548875) (lf 548875)) (node (lf 11745419427) (lf 837765194242801710) (lf 11745419427) (lf 11745419427)) (node (lf 6107537483) (lf 720652912501719052) (lf 6107537483) (lf 6107537483)) (node (lf 2007157) (lf 1044936279760633894) (lf 2007157) (lf 2007157))) (node (node (lf 1812062219) (lf 1144016568860000314) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155279) (lf 1135006070466281524) (lf 105015240155279) (lf 105015240155279)) (node (lf 941365585509941392) (lf 7305793436785970806798) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195139) (lf 17181376606) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 1135002771930857500) (lf 10403094675) (lf 10403094675)) (node (lf 170428463366166) (lf 1135020364117262414) (lf 170428463366166) (lf 170428463366166)) (node (lf 14832836817) (lf 1153029266679037972) (lf 14832836817) (lf 14832836817)) (lf 3473717)) (node (node (lf 102264984453258) (lf 1135002774213197870) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228358177) (lf 855780692867924016) (lf 4228358177) (lf 4228358177)) (node (lf 1007659) (lf 990906277566218266) (lf 1007659) (lf 1007659)) (lf 3375461))) (node (node (node (lf 7158066364012550996100) (lf 10603888647) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 95663552102446) (lf 12416589993) (lf 12416589993)) (node (lf 121509793849541) (lf 140749837533196) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114783959) (lf 1044936280431722544) (lf 17114783959) (lf 17114783959))) (node (node (lf 9887797105876965343236) (lf 8926396500) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703081) (lf 9371873833230728282170) (lf 7583703081) (lf 7583703081)) (node (lf 48933972254741) (lf 6936669407425293664276) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260685) (lf 1153029269497610302) (lf 3260685) (lf 3260685))) (node (node (lf 83417800140907063963435012) (lf 102260621656092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178115550791936065562) (lf 125351842578516) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 827491) (lf 7305631311597431685142) (lf 827491) (lf 827491)) (lf 3440961)) (node (node (lf 88521357615247) (lf 102265185321018) (lf 88521357615247) (lf 88521357615247)) (node (lf 46734412161093) (lf 17181376635) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389501029) (lf 1153018272367902752) (lf 8389501029) (lf 8389501029)) (lf 3391859))) (node (node (node (lf 1368199) (lf 95666437783598) (lf 1368199) (lf 1368199)) (node (lf 12550758539) (lf 1135002771931398190) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 1153049057351761932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1711436586065756220) (lf 990910677089189936) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 6420178585566483398790) (lf 125353251962980) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550824099) (lf 1026922977138868282) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 8560009907512451268628) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293463) (lf 140750642462788) (lf 3293463) (lf 3293463))) (node (node (lf 963857191877664902) (lf 1026933971449659420) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 68723570860085) (lf 1135032458745249882) (lf 68723570860085) (lf 68723570860085)) (node (lf 1099005867796758692) (lf 140752253534230) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3457357)) (node (node (lf 2214830097) (lf 1135020366399242318) (lf 2214830097) (lf 2214830097)) (node (lf 12027664488512367419398) (lf 140751984681048) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 2089199) (lf 7674701306558673305632) (lf 2089199) (lf 2089199)) (lf 3391869))) (node (node (node (lf 1646727) (lf 918836587625283642) (lf 1646727) (lf 1646727)) (node (lf 1062946280492531852) (lf 927840486801653812) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1071971074416656526) (lf 7231916388498450808846) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2089087) (lf 120959031246910) (lf 2089087) (lf 2089087))) (node (node (lf 11879456911) (lf 10603888668) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447573) (lf 9298185946023162839116) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384921) (lf 140749837598740) (lf 14564384921) (lf 14564384921)) (node (lf 3227941) (lf 17181671518) (lf 3227941) (lf 3227941))) (node (node (lf 14563942553) (lf 7516930076) (lf 14563942553) (lf 14563942553)) (node (lf 1040447) (lf 138003474448404) (lf 1040447) (lf 1040447)) (node (lf 7047258153) (lf 990888685379911706) (lf 7047258153) (lf 7047258153)) (lf 3211609)) (node (node (lf 10773132748219717271556) (lf 139648580960346) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047028805) (lf 1153002877862707212) (lf 7047028805) (lf 7047028805)) (node (lf 958515) (lf 140748226543648) (lf 958515) (lf 958515)) (lf 95666571690012)))) (node (node (node (node (lf 1204357) (lf 138547391594524) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 9371783754641110941742) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 990883186882166796) (lf 13758980235) (lf 13758980235)) (node (lf 958517) (lf 990896382766727206) (lf 958517) (lf 958517))) (node (node (lf 13624254603) (lf 1026932874152804428) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 7896125300132025040954) (lf 105015105872015) (lf 105015105872015)) (node (lf 5704933443) (lf 1153030365788028942) (lf 5704933443) (lf 5704933443)) (node (lf 3514795) (lf 1153030368875036732) (lf 3514795) (lf 3514795))) (node (node (lf 12013723795) (lf 927840484519739420) (lf 12013723795) (lf 12013723795)) (node (lf 12416614552) (lf 1135020364117442638) (lf 12416614552) (lf 12416614552)) (node (lf 14832771233) (lf 1153035863748902932) (lf 14832771233) (lf 14832771233)) (lf 3424567)) (node (node (lf 33537319477275) (lf 927840489888661556) (lf 33537319477275) (lf 33537319477275)) (node (lf 175926021685280) (lf 140749300523056) (lf 175926021685280) (lf 175926021685280)) (node (lf 1941707) (lf 120956614590490) (lf 1941707) (lf 1941707)) (lf 3506533))) (node (node (node (lf 303109) (lf 10604290160) (lf 303109) (lf 303109)) (node (lf 3154468899) (lf 1144009971320127534) (lf 3154468899) (lf 3154468899)) (node (lf 114912724033677) (lf 1153024868095590412) (lf 114912724033677) (lf 114912724033677)) (node (lf 25233883224) (lf 1153024870511509552) (lf 25233883224) (lf 25233883224))) (node (node (lf 13758505101) (lf 139646903238740) (lf 13758505101) (lf 13758505101)) (node (lf 11879702673) (lf 102262098264122) (lf 11879702673) (lf 11879702673)) (node (lf 12544308434414017740820) (lf 693635712783958036) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260687) (lf 1044956072580546622) (lf 3260687) (lf 3260687))) (node (node (lf 83572884127876) (lf 1144016568389681180) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015911276699) (lf 139646433362004) (lf 105015911276699) (lf 105015911276699)) (node (lf 59930430971941) (lf 1153009475603660822) (lf 59930430971941) (lf 59930430971941)) (lf 3178821)) (node (node (lf 105014166282383) (lf 1144016570537721914) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681079912863791333380) (lf 891816086956720188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676941) (lf 972878685319921696) (lf 15906676941) (lf 15906676941)) (lf 3539315))) (node (node (node (lf 204805) (lf 95666438012974) (lf 204805) (lf 204805)) (node (lf 12684976269) (lf 837768492375031860) (lf 12684976269) (lf 12684976269)) (node (lf 44535523106831) (lf 1153003977508569102) (lf 44535523106831) (lf 44535523106831)) (node (lf 141304224719069) (lf 140752253747248) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1140973581) (lf 1144039658134208517) (lf 1140973581) (lf 1140973581)) (node (lf 33538661834773) (lf 1144016568390123578) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116066455) (lf 990883187419037716) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244315) (lf 120959567380550) (lf 3244315) (lf 3244315))) (node (node (lf 5972893719) (lf 117653516222492) (lf 5972893719) (lf 5972893719)) (node (lf 8389107741) (lf 1144052852273938522) (lf 8389107741) (lf 8389107741)) (node (lf 16577798311) (lf 6936696432321592819738) (lf 16577798311) (lf 16577798311)) (lf 3211601)) (node (node (lf 88521290481808) (lf 125354929586260) (lf 88521290481808) (lf 88521290481808)) (node (lf 14430052551) (lf 7010402336126691033100) (lf 14430052551) (lf 14430052551)) (node (lf 17114718383) (lf 990899680899006496) (lf 17114718383) (lf 17114718383)) (lf 3506557))) (node (node (node (lf 1646725) (lf 102263507550266) (lf 1646725) (lf 1646725)) (node (lf 1433647) (lf 1026919677798547508) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 846777894545358862) (lf 62127843434573) (lf 62127843434573)) (node (lf 14093884496544365527102) (lf 120959433900100) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14026940557) (lf 10604118044) (lf 14026940557) (lf 14026940557)) (node (lf 103915996881045) (lf 9372081008709192351820) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696389844702937114) (lf 990895282047123476) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3260711)) (node (node (lf 32437539397643) (lf 1135032458745249820) (lf 32437539397643) (lf 32437539397643)) (node (lf 69823216705583) (lf 846761398985261082) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638241449) (lf 855785094605422618) (lf 15638241449) (lf 15638241449)) (lf 3359067)) (node (node (lf 10773348927599102173188) (lf 138549069316208) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 13490512069) (lf 6936669403027247153164) (lf 13490512069) (lf 13490512069)) (node (lf 13651140117477859147826) (lf 855785095276511268) (lf 13651140117477859147826) (lf 13651140117477859147826)) (lf 102263641554972)))) (node (node (node (node (lf 1335431) (lf 95668115922990) (lf 1335431) (lf 1335431)) (node (lf 7046832169) (lf 927837186387722286) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 7674638245168773726220) (lf 1679437) (lf 1679437)) (node (lf 7852564565) (lf 990906278371524646) (lf 7852564565) (lf 7852564565))) (node (node (lf 11476885643) (lf 113258623828046) (lf 11476885643) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 9298077849736501100602) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107586579) (lf 120955809284110) (lf 6107586579) (lf 6107586579)) (node (lf 3211529) (lf 1153040264479834172) (lf 3211529) (lf 3211529))) (node (node (lf 7748434236364146507923) (lf 1026919677798285340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1026938369496236116) (lf 1531963) (lf 1531963)) (node (lf 17248755873) (lf 140752253517844) (lf 17248755873) (lf 17248755873)) (lf 3391803)) (node (node (lf 18143888187405) (lf 1026919681690992692) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 104465953480766) (lf 4765294659) (lf 4765294659)) (node (lf 1958059) (lf 990882088712699936) (lf 1958059) (lf 1958059)) (lf 3539307))) (node (node (node (lf 1351813) (lf 139648581017726) (lf 1351813) (lf 1351813)) (node (lf 3959775243) (lf 9298122879135705120814) (lf 3959775243) (lf 3959775243)) (node (lf 130306960629957) (lf 1153025967607234572) (lf 130306960629957) (lf 130306960629957)) (node (lf 1007707) (lf 7305793455477668479024) (lf 1007707) (lf 1007707))) (node (node (lf 9961593089371192508422) (lf 1144031961552699397) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959857203) (lf 8412679170193105797178) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 828750302298767380) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227925) (lf 7674737355146901635140) (lf 3227925) (lf 3227925))) (node (node (lf 1237015) (lf 112156226453532) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 1135024762163773526) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076771388835266596) (lf 7231916392896497319958) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293509)) (node (node (lf 105014031999119) (lf 112160790151244) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412634141899923931268) (lf 138003474776124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941709) (lf 140749837697056) (lf 1941709) (lf 1941709)) (lf 3424633))) (node (node (node (lf 598033) (lf 918833288956182580) (lf 598033) (lf 598033)) (node (lf 15906349233) (lf 9371783757939645825076) (lf 15906349233) (lf 15906349233)) (node (lf 100949364581849158054887438) (lf 6493974567954688507918) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 141304224522429) (lf 882808893406216252) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2214731789) (lf 138546787516423) (lf 2214731789) (lf 2214731789)) (node (lf 11363716799950764785684) (lf 9298086866831360507980) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1108004270018969750) (lf 990888684977258516) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3522845) (lf 8560262142076933308496) (lf 3522845) (lf 3522845))) (node (node (lf 10268893333) (lf 138546787287068) (lf 10268893333) (lf 10268893333)) (node (lf 16980091067) (lf 1144052852273938544) (lf 16980091067) (lf 16980091067)) (node (lf 135255904026790) (lf 720660609083113498) (lf 135255904026790) (lf 135255904026790)) (lf 3162451)) (node (node (lf 11208532131) (lf 117658348109910) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 6051198665889813790732) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129856716849) (lf 990906277968871456) (lf 62129856716849) (lf 62129856716849)) (lf 3408255))) (node (node (node (lf 1384601) (lf 1026922978548154426) (lf 1384601) (lf 1384601)) (node (lf 34637770743823) (lf 963869282344288308) (lf 34637770743823) (lf 34637770743823)) (node (lf 101553901283135817486237712) (lf 101164599984142) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1153061709118619886) (lf 114361558089808) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 7674638256168252850316) (lf 837765192095219740) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857885867424759956) (lf 1135020364117213262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16913244364) (lf 990896381558767636) (lf 16913244364) (lf 16913244364)) (lf 3457327)) (node (node (lf 10404224881745549475850) (lf 1144052852273938460) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 140200551866527) (lf 846764697520144416) (lf 140200551866527) (lf 140200551866527)) (node (lf 893003) (lf 7010609509406131847194) (lf 893003) (lf 893003)) (lf 3490139)) (node (node (lf 15369281699) (lf 810743596075876398) (lf 15369281699) (lf 15369281699)) (node (lf 14027399365) (lf 1153006176397639692) (lf 14027399365) (lf 14027399365)) (node (lf 2007219) (lf 990896382632509476) (lf 2007219) (lf 2007219)) (lf 113258757996572))))) (node (node (node (node (node (lf 286725) (lf 117656804573212) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 7600896323561772761134) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 7674566187574735667212) (lf 15638143177) (lf 15638143177)) (node (lf 2056371) (lf 846777896155971622) (lf 2056371) (lf 2056371))) (node (node (lf 1006739467) (lf 102263641997370) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 1135006070466101300) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448465) (lf 7231979438893234110478) (lf 14027448465) (lf 14027448465)) (node (lf 17249067261) (lf 14765457502) (lf 17249067261) (lf 17249067261))) (node (node (lf 1812127763) (lf 95663551791132) (lf 1812127763) (lf 1812127763)) (node (lf 170428463464486) (lf 9371909873022863589454) (lf 170428463464486) (lf 170428463464486)) (node (lf 12913288357382577635406) (lf 990899680093700116) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3375413)) (node (node (lf 86871821664394) (lf 963865988372807726) (lf 86871821664394) (lf 86871821664394)) (node (lf 1144019321196232862) (lf 846767996055027750) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 909355) (lf 1153025968546758682) (lf 909355) (lf 909355)) (lf 3318163))) (node (node (node (lf 1335443) (lf 113260301967438) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 9298086850338686091310) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531337228) (lf 882806691430170636) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16443547829) (lf 972878686393663536) (lf 16443547829) (lf 16443547829))) (node (node (lf 42333143932939) (lf 1135020364855738446) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288719401) (lf 8412643141396086767674) (lf 3288719401) (lf 3288719401)) (node (lf 48933972369477) (lf 990874391325884436) (lf 48933972369477) (lf 48933972369477)) (node (lf 3178765) (lf 140750105591868) (lf 3178765) (lf 3178765))) (node (node (lf 46731190542357) (lf 927843783054671900) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665770) (lf 7516930132) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140752254009504) (lf 1153006177068728342) (lf 140752254009504) (lf 140752254009504)) (lf 3350935)) (node (node (lf 10478020865789331144716) (lf 927843788423544890) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14161633475) (lf 14765457531) (lf 14161633475) (lf 14161633475)) (node (lf 7584194661) (lf 7674638256163890004000) (lf 7584194661) (lf 7584194661)) (lf 3457393))) (node (node (node (lf 581639) (lf 918829990421299246) (lf 581639) (lf 581639)) (node (lf 11745452195) (lf 1144009971320176686) (lf 11745452195) (lf 11745452195)) (node (lf 8117504253868195217548) (lf 1044956069225103372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2072701) (lf 1153030368069730352) (lf 2072701) (lf 2072701))) (node (node (lf 96217938911371) (lf 7516930055) (lf 96217938911371) (lf 96217938911371)) (node (lf 12550840499) (lf 102262098313274) (lf 12550840499) (lf 12550840499)) (node (lf 12617996333166656897094) (lf 7969714097152671875092) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3211543) (lf 8560262135479863541828) (lf 3211543) (lf 3211543))) (node (node (lf 711652314142883974) (lf 113255335444508) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094124061) (lf 1144031961552912470) (lf 4094124061) (lf 4094124061)) (node (lf 1099008067021611204) (lf 1153024868766679062) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3260743)) (node (node (lf 855771350710796430) (lf 113260301598798) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98530627489893313900199942) (lf 140754334220348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523735119) (lf 846764697184600096) (lf 8523735119) (lf 8523735119)) (lf 3187075))) (node (node (node (lf 1187975) (lf 1135006071070359604) (lf 1187975) (lf 1187975)) (node (lf 15906349197) (lf 927840484922605620) (lf 15906349197) (lf 15906349197)) (node (lf 131405532684431) (lf 990883187016384526) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445872513900345131196) (lf 1044938479991849020) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5436219409) (lf 102265185058844) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995749) (lf 8412679180088710447180) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973385241) (lf 936849887495585812) (lf 5973385241) (lf 5973385241)) (node (lf 3326241) (lf 140752254074968) (lf 3326241) (lf 3326241))) (node (node (lf 12416393365) (lf 1135024762163740700) (lf 12416393365) (lf 12416393365)) (node (lf 4228341807) (lf 846754801915494414) (lf 4228341807) (lf 4228341807)) (node (lf 7584161893) (lf 828759098794573850) (lf 7584161893) (lf 7584161893)) (lf 3490133)) (node (node (lf 801734203301724323) (lf 125354929586266) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 7047028807) (lf 7969660049559096819724) (lf 7047028807) (lf 7047028807)) (node (lf 13577312605488510795824) (lf 120957017243680) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 102263507337223)))) (node (node (node (node (lf 548899) (lf 125353386082332) (lf 548899) (lf 548899)) (node (lf 783718705347707014) (lf 8412553062806469427246) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6107553867) (lf 8560009903114404757516) (lf 6107553867) (lf 6107553867)) (node (lf 1024117) (lf 140749837746214) (lf 1024117) (lf 1024117))) (node (node (lf 9597722763) (lf 1144016568994218042) (lf 9597722763) (lf 9597722763)) (node (lf 131404458762415) (lf 1144013269855240244) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728595) (lf 7674728318260832927758) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 140753059119208) (lf 3260675) (lf 3260675))) (node (node (lf 12013707411) (lf 1144009971319816220) (lf 12013707411) (lf 12013707411)) (node (lf 1396149972701069334) (lf 1144027563506221134) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 17248788697) (lf 891794096388620308) (lf 17248788697) (lf 17248788697)) (lf 3522869)) (node (node (lf 837756402512576650) (lf 1144009973467955246) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228259873) (lf 936845486160740400) (lf 4228259873) (lf 4228259873)) (node (lf 614443) (lf 1153035864151556122) (lf 614443) (lf 614443)) (lf 3391845))) (node (node (node (lf 1089541) (lf 10604306516) (lf 1089541) (lf 1089541)) (node (lf 15637815465) (lf 1026916379263664174) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 7010609501709550452748) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023639) (lf 140749837828144) (lf 2023639) (lf 2023639))) (node (node (lf 9887797112474236461060) (lf 9060614228) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 7583703057) (lf 963872580610719802) (lf 7583703057) (lf 7583703057)) (node (lf 64327403610133) (lf 7674539170375017906196) (lf 64327403610133) (lf 64327403610133)) (node (lf 3162383) (lf 990906279982137406) (lf 3162383) (lf 3162383))) (node (node (lf 83418980732527781374738436) (lf 1026922976333217820) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124557991190806554) (lf 1135032458745249876) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 811075) (lf 7674566193072293806102) (lf 811075) (lf 811075)) (lf 3473729)) (node (node (lf 105014166282395) (lf 1026922980225876026) (lf 105014166282395) (lf 105014166282395)) (node (lf 55531042054213) (lf 17181925560) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693645) (lf 846777895753318432) (lf 7315693645) (lf 7315693645)) (lf 3424627))) (node (node (node (lf 1630343) (lf 95663149137927) (lf 1630343) (lf 1630343)) (node (lf 11879669901) (lf 1144009971320356910) (lf 11879669901) (lf 11879669901)) (node (lf 8707854109071898083468) (lf 990873291411587086) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1711436586065690684) (lf 1153040263674527792) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 7600770206283894702214) (lf 1135032458745249797) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550824083) (lf 9298185936127558189114) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 1153009475469443092) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326231) (lf 990906280519008326) (lf 3326231) (lf 3326231))) (node (node (lf 1253401) (lf 113257214492700) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 1144039658134208602) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099008066820014244) (lf 140747555454998) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3490125)) (node (node (lf 1297054836503805968) (lf 1144027565653999694) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 12027664488512300269574) (lf 17181925596) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1958095) (lf 990896382364074016) (lf 1958095) (lf 1958095)) (lf 3416479))) (node (node (node (lf 1187973) (lf 927843783054671877) (lf 1187973) (lf 1187973)) (node (lf 1062952877965000844) (lf 9298086853637220974644) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1071971074416623758) (lf 7674638246268285353998) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1720444884832075870) (lf 104465953439806) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 14026940559) (lf 117658348077084) (lf 14026940559) (lf 14026940559)) (node (lf 134702859493557) (lf 9371972922318135263308) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311374549144) (lf 7010609506107596963860) (lf 119311374549144) (lf 119311374549144)) (node (lf 3309861) (lf 140753059414120) (lf 3309861) (lf 3309861))) (node (node (lf 14564139161) (lf 138546787336220) (lf 14564139161) (lf 14564139161)) (node (lf 8523341871) (lf 140754333892628) (lf 8523341871) (lf 8523341871)) (node (lf 7584161865) (lf 792718203121172506) (lf 7584161865) (lf 7584161865)) (lf 3227993)) (node (node (lf 10773348921001831055364) (lf 125354929684580) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973352521) (lf 990874390789013516) (lf 5973352521) (lf 5973352521)) (node (lf 811091) (lf 1153049058693939232) (lf 811091) (lf 811091)) (lf 98964972404764)))) (node (node (node (node (lf 1335429) (lf 138547525812252) (lf 1335429) (lf 1335429)) (node (lf 7046766631) (lf 918829987132964910) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 828759097855049740) (lf 13893198019) (lf 13893198019)) (node (lf 8389566565) (lf 1153025969352065062) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403045515) (lf 112159112429644) (lf 10403045515) (lf 10403045515)) (node (lf 131404458745999) (lf 918836584605384762) (lf 131404458745999) (lf 131404458745999)) (node (lf 5704933395) (lf 990906276760911886) (lf 5704933395) (lf 5704933395)) (node (lf 3547567) (lf 936852082894962748) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 98961684070428) (lf 14161207443) (lf 14161207443)) (node (lf 101716906541208) (lf 1144027563506401358) (lf 101716906541208) (lf 101716906541208)) (node (lf 17248788641) (lf 990910675210141716) (lf 17248788641) (lf 17248788641)) (lf 3473719)) (node (node (lf 15944730714125) (lf 98966650388532) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926021586976) (lf 140754334122032) (lf 175926021586976) (lf 175926021586976)) (node (lf 1941675) (lf 1044956070164627482) (lf 1941675) (lf 1941675)) (lf 3309929))) (node (node (node (lf 565253) (lf 10604306544) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 963865983809404974) (lf 3959808043) (lf 3959808043)) (node (lf 130306960662733) (lf 7674701295563557027852) (lf 130306960662733) (lf 130306960662733)) (node (lf 25233784920) (lf 990896383437815856) (lf 25233784920) (lf 25233784920))) (node (node (lf 918813498284261508) (lf 139646433132551) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318457376912) (lf 1135009369000935482) (lf 97318457376912) (lf 97318457376912)) (node (lf 1761367) (lf 1153006176934510612) (lf 1761367) (lf 1761367)) (node (lf 3326223) (lf 140752253861950) (lf 3326223) (lf 3326223))) (node (node (lf 810731505810817156) (lf 927853678659469340) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911211163) (lf 1144052852273938516) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139018789) (lf 7305658333195195957270) (lf 57731139018789) (lf 57731139018789)) (lf 3195205)) (node (node (lf 87421577519247) (lf 112160789921868) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926681115941660810297348) (lf 936852083230507068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941733) (lf 120958628397088) (lf 1941733) (lf 1941733)) (lf 3252619))) (node (node (node (lf 335877) (lf 95666572230702) (lf 335877) (lf 335877)) (node (lf 12685025445) (lf 7896044232040197341236) (lf 12685025445) (lf 12685025445)) (node (lf 52232238784527) (lf 990876589946519566) (lf 52232238784527) (lf 52232238784527)) (node (lf 141304224719037) (lf 140749300285488) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2214731791) (lf 1144039658134208519) (lf 2214731791) (lf 2214731791)) (node (lf 29140480991253) (lf 9372080998813587701818) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108004270019068102) (lf 828759098391920660) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3277083) (lf 140752253927494) (lf 3277083) (lf 3277083))) (node (node (lf 2214797333) (lf 6040485916) (lf 2214797333) (lf 2214797333)) (node (lf 68723570810909) (lf 1135032458745348196) (lf 68723570810909) (lf 68723570810909)) (node (lf 15637995687) (lf 7674566195271317061658) (lf 15637995687) (lf 15637995687)) (lf 3244369)) (node (node (lf 1335331) (lf 10604118100) (lf 1335331) (lf 1335331)) (node (lf 118211393151171) (lf 990869992742436876) (lf 118211393151171) (lf 118211393151171)) (node (lf 16040714415) (lf 8560172043696106668064) (lf 16040714415) (lf 16040714415)) (lf 3539325))) (node (node (node (lf 1253521) (lf 102263641767994) (lf 1253521) (lf 1253521)) (node (lf 34637904994343) (lf 98963563380788) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434569) (lf 855785093800116238) (lf 62127843434569) (lf 62127843434569)) (node (lf 14093884496544365527102) (lf 140750643200068) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11879587985) (lf 138549069316124) (lf 11879587985) (lf 11879587985)) (node (lf 134702859460773) (lf 113255738146894) (lf 134702859460773) (lf 134702859460773)) (node (lf 12765696388194831515674) (lf 846758100114833428) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3309863)) (node (node (lf 50031738724379) (lf 1144039658134208540) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341871) (lf 138003474497562) (lf 8523341871) (lf 8523341871)) (node (lf 128108407095464) (lf 936849887898239002) (lf 128108407095464) (lf 128108407095464)) (lf 3391835)) (node (node (lf 11342749859) (lf 139648580960368) (lf 11342749859) (lf 11342749859)) (node (lf 14027399367) (lf 7969687071156861091852) (lf 14027399367) (lf 14027399367)) (node (lf 2023669) (lf 120958628429860) (lf 2023669) (lf 2023669)) (lf 112155286536197)))) (node (node (node (node (lf 1597575) (lf 98966650806324) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 7896134300734210031662) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 990888684440387596) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852564533) (lf 140752253665318) (lf 7852564533) (lf 7852564533))) (node (node (lf 13624369291) (lf 113255335444487) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651726) (lf 9371864826031473524794) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102157552558725185994768402) (lf 140752253468686) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3227913) (lf 120958896291900) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 98963563118620) (lf 1220629) (lf 1220629)) (node (lf 33539064487963) (lf 117655261069396) (lf 33539064487963) (lf 33539064487963)) (node (lf 17248690337) (lf 140747421237268) (lf 17248690337) (lf 17248690337)) (lf 3440955)) (node (node (lf 33537319477269) (lf 98966650617908) (lf 33537319477269) (lf 33537319477269)) (node (lf 13356277955) (lf 114361558130768) (lf 13356277955) (lf 13356277955)) (node (lf 2056395) (lf 828753601639006240) (lf 2056395) (lf 2056395)) (lf 3285391))) (node (node (node (lf 1613957) (lf 139648581034110) (lf 1613957) (lf 1613957)) (node (lf 1433771) (lf 9371909855430677545006) (lf 1433771) (lf 1433771)) (node (lf 121509793800333) (lf 990906276626694156) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007675) (lf 7674728336952530599984) (lf 1007675) (lf 1007675))) (node (node (lf 81605370723237347941498886) (lf 1144031961552699399) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3557187603) (lf 963872582355566650) (lf 3557187603) (lf 3557187603)) (node (lf 52232775720983) (lf 6936696429023057936404) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277077) (lf 891820484667686980) (lf 3277077) (lf 3277077))) (node (node (lf 10256777027746147745798) (lf 1026932871938015260) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224218816401005428890) (lf 1144031961552732246) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 134705812644037) (lf 1153018271696814102) (lf 134705812644037) (lf 134705812644037)) (lf 3342661)) (node (node (lf 720663361889681550) (lf 1135019266887614540) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1026930679425286276) (lf 103360737558588) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1957999) (lf 7010609512704666730528) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 335897) (lf 98964972716084) (lf 335897) (lf 335897)) (node (lf 15906250893) (lf 7600977391653600460852) (lf 15906250893) (lf 15906250893)) (node (lf 114912858300559) (lf 828750301896114190) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664527069) (lf 936852088934760508) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3288473613) (lf 139646903238768) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025196665124454420) (lf 1026932871938080844) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108003719927611542) (lf 1153018271562596372) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178785) (lf 120960238469200) (lf 3178785) (lf 3178785))) (node (node (lf 10805780631) (lf 139646433132572) (lf 10805780631) (lf 10805780631)) (node (lf 16980091061) (lf 138001326563388) (lf 16980091061) (lf 16980091061)) (node (lf 130857454583974) (lf 8560009910810986151962) (lf 130857454583974) (lf 130857454583974)) (lf 3375445)) (node (node (lf 11476967587) (lf 1026938373388664918) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 6493920523659648335884) (lf 1646665) (lf 1646665)) (node (lf 62129722499121) (lf 936836689732173856) (lf 62129722499121) (lf 62129722499121)) (lf 3441023))) (node (node (node (lf 1646745) (lf 1026922978682372154) (lf 1646745) (lf 1646745)) (node (lf 34637770711055) (lf 963869283820683316) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716465226540187664) (lf 1044936278150021134) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9445881521099734106302) (lf 140751448506448) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1204243) (lf 918829986595848220) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 1144027563506171982) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232909938767) (lf 1153025968144105492) (lf 52232909938767) (lf 52232909938767)) (lf 3178801)) (node (node (lf 10404368996933625331722) (lf 810743601041932334) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 140200551768223) (lf 138003474546720) (lf 140200551768223) (lf 140200551768223)) (node (lf 892971) (lf 7674692296060883664922) (lf 892971) (lf 892971)) (lf 3539291)) (node (node (lf 125906229436579) (lf 810743596478529582) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270277) (lf 6493974566855176880140) (lf 14564270277) (lf 14564270277)) (node (lf 2056439) (lf 140752253648932) (lf 2056439) (lf 2056439)) (lf 5637373957))))) (node (node (node (node (node (lf 548869) (lf 8926216220) (lf 548869) (lf 548869)) (node (lf 10846892702916925472774) (lf 837765193840148526) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1663051) (lf 7969714092754625363980) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 936849888703545382) (lf 1728691) (lf 1728691))) (node (node (lf 1812045835) (lf 1135009369605242938) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155303) (lf 1144013269855060020) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027432137) (lf 990896381156114446) (lf 14027432137) (lf 14027432137)) (node (lf 17249059068) (lf 127558114279528) (lf 17249059068) (lf 17249059068))) (node (node (lf 5570256915) (lf 1026916379263352860) (lf 5570256915) (lf 5570256915)) (node (lf 170428463464470) (lf 1026933971449757774) (lf 170428463464470) (lf 170428463464470)) (node (lf 1576329145188302934) (lf 882786897133862932) (lf 1576329145188302934) (lf 1576329145188302934)) (lf 3391797)) (node (node (lf 102265185853586) (lf 95668115554350) (lf 102265185853586) (lf 102265185853586)) (node (lf 139650795946142) (lf 101166881726512) (lf 139650795946142) (lf 139650795946142)) (node (lf 811083) (lf 990899680496353306) (lf 811083) (lf 811083)) (lf 3342687))) (node (node (node (lf 1597587) (lf 10603888645) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 9371873826633658515502) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301387) (lf 936849886958714892) (lf 121510062301387) (lf 121510062301387)) (node (lf 138554908639412) (lf 120958628528176) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 9887580933094851559428) (lf 125353251864660) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719377) (lf 927843785336537146) (lf 3288719377) (lf 3288719377)) (node (lf 48933972369429) (lf 5903651739295679725588) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195149) (lf 1153049060572987452) (lf 3195149) (lf 3195149))) (node (node (lf 46732801155093) (lf 102260219002908) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550665754) (lf 138546787336276) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140751985574048) (lf 6493974572352735019030) (lf 140751985574048) (lf 140751985574048)) (lf 3375425)) (node (node (lf 10478020867438799912972) (lf 102265185271866) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 945866985711370435) (lf 16846127288) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 8389533805) (lf 990888685782564896) (lf 8389533805) (lf 8389533805)) (lf 3482023))) (node (node (node (lf 1171591) (lf 927837189676056622) (lf 1171591) (lf 1171591)) (node (lf 12550791339) (lf 9298185929530488422446) (lf 12550791339) (lf 12550791339)) (node (lf 8707800064226900869260) (lf 140752253452300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1711436586065756268) (lf 990906279042613296) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 113810124955787) (lf 139646433181701) (lf 113810124955787) (lf 113810124955787)) (node (lf 12148170915) (lf 1135009369000984634) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 990879888884105236) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227927) (lf 120959433162820) (lf 3227927) (lf 3227927))) (node (node (lf 7895918115861830975622) (lf 963883575726948380) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389107771) (lf 9372081014206750490710) (lf 8389107771) (lf 8389107771)) (node (lf 1099008067021611172) (lf 990896381692985366) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3342663)) (node (node (lf 1318945) (lf 1026933975342153806) (lf 1318945) (lf 1318945)) (node (lf 12027628456416746422278) (lf 138003474792510) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8523735087) (lf 8560136014899087638560) (lf 8523735087) (lf 8523735087)) (lf 3219847))) (node (node (node (lf 1253511) (lf 1144013269854748677) (lf 1253511) (lf 1253511)) (node (lf 846773498378748044) (lf 7896134304032744914996) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1071971074416656582) (lf 1153012773601722382) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9445872513899808129212) (lf 140750106329148) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 9731956877) (lf 112160789856284) (lf 9731956877) (lf 9731956877)) (node (lf 103915996995733) (lf 9298122895628379537484) (lf 103915996995733) (lf 103915996995733)) (node (lf 12691760790363645214744) (lf 120958628298772) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178789) (lf 140751984640088) (lf 3178789) (lf 3178789))) (node (node (lf 14563877013) (lf 1144031961552699420) (lf 14563877013) (lf 14563877013)) (node (lf 8523341883) (lf 101165002678292) (lf 8523341883) (lf 8523341883)) (node (lf 62129454227529) (lf 7010555466210603302938) (lf 62129454227529) (lf 62129454227529)) (lf 3424599)) (node (node (lf 1351717) (lf 10604118106) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 990873291277369356) (lf 5436416069) (lf 5436416069)) (node (lf 958563) (lf 1044956070567280672) (lf 958563) (lf 958563)) (lf 10604306460)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926396444) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 837765195719196718) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 1153009474932572172) (lf 13893214411) (lf 13893214411)) (node (lf 958565) (lf 990895283255083046) (lf 958565) (lf 958565))) (node (node (lf 10403029131) (lf 112159112200268) (lf 10403029131) (lf 10403029131)) (node (lf 131403519221903) (lf 9372080995515052818484) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 882783598598979598) (lf 5839167571) (lf 5839167571)) (node (lf 3293443) (lf 1153025970828460092) (lf 3293443) (lf 3293443))) (node (node (lf 14161191059) (lf 837768490630152220) (lf 14161191059) (lf 14161191059)) (node (lf 101716906541208) (lf 9298185947122674466894) (lf 101716906541208) (lf 101716906541208)) (node (lf 14832836769) (lf 990906277163565076) (lf 14832836769) (lf 14832836769)) (lf 3359031)) (node (node (lf 18143888236565) (lf 837768497341087796) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094042145) (lf 138003474677808) (lf 4094042145) (lf 4094042145)) (node (lf 109412288176133264657432618) (lf 990910675612794906) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424613))) (node (node (node (lf 106501) (lf 117658348478550) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 95665028497454) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849485) (lf 990895281510252556) (lf 121509793849485) (lf 121509793849485)) (node (lf 206715971502168) (lf 990895283926171696) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 9731940491) (lf 138547391594580) (lf 9731940491) (lf 9731940491)) (node (lf 11216124826914795094032) (lf 102260621869114) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308436063486623812) (lf 7969687075554907602964) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3211535) (lf 1153035866567475262) (lf 3211535) (lf 3211535))) (node (node (lf 83418980840614172431630340) (lf 102262098051100) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105016045559963) (lf 1144039658134208596) (lf 105016045559963) (lf 105016045559963)) (node (lf 811043) (lf 990879889018322966) (lf 811043) (lf 811043)) (lf 3522881)) (node (node (lf 88521357582479) (lf 102265185501242) (lf 88521357582479) (lf 88521357582479)) (node (lf 55531042086981) (lf 855787289937690684) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389501005) (lf 855785095008075808) (lf 8389501005) (lf 8389501005)) (lf 3473779))) (node (node (node (lf 204807) (lf 95666437832750) (lf 204807) (lf 204807)) (node (lf 12684976293) (lf 9372080992216517935150) (lf 12684976293) (lf 12684976293)) (node (lf 1695823) (lf 666610816484802574) (lf 1695823) (lf 1695823)) (node (lf 14020088513050675347516) (lf 120958090985520) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7600842263877932630150) (lf 1135032459349426276) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 837768498751226002) (lf 9371972912422530613306) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415255) (lf 7231862348601457147924) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162395) (lf 1153035867104346182) (lf 3162395) (lf 3162395))) (node (node (lf 1677910037) (lf 1135020364117164060) (lf 1677910037) (lf 1677910037)) (node (lf 4094074909) (lf 138546787516506) (lf 4094074909) (lf 4094074909)) (node (lf 16040927431) (lf 6493974574551758274586) (lf 16040927431) (lf 16040927431)) (lf 3457359)) (node (node (lf 10805829785) (lf 117658348077140) (lf 10805829785) (lf 10805829785)) (node (lf 118211393167559) (lf 140753058463843) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958063) (lf 1153025968949411872) (lf 1958063) (lf 1958063)) (lf 3441021))) (node (node (node (lf 1253509) (lf 927843783054671879) (lf 1253509) (lf 1253509)) (node (lf 1062952877562298508) (lf 9371873829932193398836) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1071970524325265550) (lf 990888684574605326) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1720444884832075838) (lf 1044939579503476798) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10805715085) (lf 10603937820) (lf 10805715085) (lf 10805715085)) (node (lf 101716973625493) (lf 1135019264605814860) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696389844703002698) (lf 7674692292762348781588) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162407)) (node (node (lf 1269787) (lf 139646433181724) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 846759199962005526) (lf 4228341807) (lf 4228341807)) (node (lf 7584161833) (lf 1153018271965249562) (lf 7584161833) (lf 7584161833)) (lf 3277145)) (node (node (lf 88255274414891845003001860) (lf 1135032461027147876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047094345) (lf 1153003977374351372) (lf 7047094345) (lf 7047094345)) (node (lf 811059) (lf 990883188492779556) (lf 811059) (lf 811059)) (lf 98965106622492)))) (node (node (node (node (lf 1138823) (lf 139646432673799) (lf 1138823) (lf 1138823)) (node (lf 3288670245) (lf 9298077843139431333934) (lf 3288670245) (lf 3288670245)) (node (lf 13893197963) (lf 6936768482219049484300) (lf 13893197963) (lf 13893197963)) (node (lf 8389566549) (lf 990899681301659686) (lf 8389566549) (lf 8389566549))) (node (node (lf 11476787339) (lf 1135019265209892940) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 8412634134196832010298) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107619411) (lf 1153035863346249742) (lf 6107619411) (lf 6107619411)) (node (lf 3383707) (lf 1153035866433257532) (lf 3383707) (lf 3383707))) (node (node (lf 12013756563) (lf 963869282075574300) (lf 12013756563) (lf 12013756563)) (node (lf 12416516248) (lf 9372081009808703979598) (lf 12416516248) (lf 12416516248)) (node (lf 17248755921) (lf 120956211937300) (lf 17248755921) (lf 17248755921)) (lf 3522871)) (node (node (lf 33537051025429) (lf 963869286907691060) (lf 33537051025429) (lf 33537051025429)) (node (lf 175925887369248) (lf 103366441852988) (lf 175925887369248) (lf 175925887369248)) (node (lf 2056431) (lf 140752253567002) (lf 2056431) (lf 2056431)) (lf 3359083))) (node (node (node (lf 1155205) (lf 138549069389948) (lf 1155205) (lf 1155205)) (node (lf 3154468875) (lf 8412679163596036030510) (lf 3154468875) (lf 3154468875)) (node (lf 121510062301325) (lf 990896381021896716) (lf 121510062301325) (lf 121510062301325)) (node (lf 1024123) (lf 855780692532379696) (lf 1024123) (lf 1024123))) (node (node (lf 1171471) (lf 117656670568534) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 1144016568389894202) (lf 1466419) (lf 1466419)) (node (lf 52232775721043) (lf 6051252713483388846100) (lf 52232775721043) (lf 52232775721043)) (node (lf 3178773) (lf 140750239809598) (lf 3178773) (lf 3178773))) (node (node (lf 98966046916740) (lf 112155823800348) (lf 98966046916740) (lf 98966046916740)) (node (lf 9224227824150620029098) (lf 1026938369496268886) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280644) (lf 990883187553255446) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227973)) (node (node (lf 105014032031895) (lf 112160789971020) (lf 105014032031895) (lf 105014032031895)) (node (lf 125907840311491) (lf 972880880249536572) (lf 125907840311491) (lf 125907840311491)) (node (lf 16980484301) (lf 101165807943712) (lf 16980484301) (lf 16980484301)) (lf 3375481))) (node (node (node (lf 204817) (lf 1135002772535476270) (lf 204817) (lf 204817)) (node (lf 11879620749) (lf 837768492777685044) (lf 11879620749) (lf 11879620749)) (node (lf 52232104501263) (lf 1153006176531857422) (lf 52232104501263) (lf 52232104501263)) (node (lf 141304224653533) (lf 1153049059767681072) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3288473615) (lf 138546787516421) (lf 3288473615) (lf 3288473615)) (node (lf 33538661720085) (lf 927853679062138956) (lf 33538661720085) (lf 33538661720085)) (node (lf 972895731106496662) (lf 6936768486617095995412) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3375389) (lf 140750776680518) (lf 3375389) (lf 3375389))) (node (node (lf 5972893717) (lf 125351037141020) (lf 5972893717) (lf 5972893717)) (node (lf 12685107381) (lf 1144039658134306916) (lf 12685107381) (lf 12685107381)) (node (lf 16040648871) (lf 7969714100451206758426) (lf 16040648871) (lf 16040648871)) (lf 3260753)) (node (node (lf 2617548835) (lf 138549069316180) (lf 2617548835) (lf 2617548835)) (node (lf 14430036163) (lf 5682263784414951669772) (lf 14430036163) (lf 14430036163)) (node (lf 62129856913489) (lf 1153029267484344352) (lf 62129856913489) (lf 62129856913489)) (lf 3359103))) (node (node (node (lf 1384593) (lf 963872583764852794) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 1135006070466052148) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418129) (lf 936849887092932622) (lf 62127843418129) (lf 62127843418129)) (node (lf 141304358953151) (lf 140750777417798) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14027071633) (lf 139648580960284) (lf 14027071633) (lf 14027071633)) (node (lf 6936804533563976614036) (lf 1026933971449708622) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 104576584825607806998102042) (lf 1153024868632461332) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326247)) (node (node (lf 50031738707987) (lf 138546787516444) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911243935) (lf 140754333941786) (lf 105015911243935) (lf 105015911243935)) (node (lf 909421) (lf 120958628347930) (lf 909421) (lf 909421)) (lf 3440987)) (node (node (lf 125905424130211) (lf 1144052854421438588) (lf 125905424130211) (lf 125905424130211)) (node (lf 14564270279) (lf 990876589812301836) (lf 14564270279) (lf 14564270279)) (node (lf 2056437) (lf 140749837729828) (lf 2056437) (lf 2056437)) (lf 112155286536199)))) (node (node (node (node (lf 1204363) (lf 102265185673274) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 927837186790375470) (lf 11879653543) (lf 11879653543)) (node (lf 12249124497688531386436) (lf 1153018271025725452) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7852433461) (lf 846777896827060272) (lf 7852433461) (lf 7852433461))) (node (node (lf 7453250302387237781643) (lf 113258624057422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715618958) (lf 927843783457488954) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134467) (lf 140747018584078) (lf 14430134467) (lf 14430134467)) (node (lf 3260681) (lf 1044956072446328892) (lf 3260681) (lf 3260681))) (node (node (lf 29139004465171) (lf 1135006070465789980) (lf 29139004465171) (lf 29139004465171)) (node (lf 33539064422427) (lf 1135024762163740756) (lf 33539064422427) (lf 33539064422427)) (node (lf 140752254075088) (lf 1153049057888632852) (lf 140752254075088) (lf 140752254075088)) (lf 3473723)) (node (node (lf 33537319477261) (lf 1135006072748081204) (lf 33537319477261) (lf 33537319477261)) (node (lf 13624713411) (lf 118759604641880) (lf 13624713411) (lf 13624713411)) (node (lf 1663147) (lf 990883188224344096) (lf 1663147) (lf 1663147)) (lf 3375473))) (node (node (node (lf 122887) (lf 810743599364210734) (lf 122887) (lf 122887)) (node (lf 1400995) (lf 1026916379263713326) (lf 1400995) (lf 1400995)) (node (lf 130305886822541) (lf 1153035863212032012) (lf 130305886822541) (lf 130305886822541)) (node (lf 2072827) (lf 990899681972748336) (lf 2072827) (lf 2072827))) (node (node (lf 9961593105863934074886) (lf 125353251864666) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 483379) (lf 9298122885732774887482) (lf 483379) (lf 483379)) (node (lf 48934106488855) (lf 7010483405318030360596) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293461) (lf 7969930296323065118788) (lf 3293461) (lf 3293461))) (node (node (lf 118207768879251) (lf 112157702848540) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227823600260169882) (lf 9298185951520720978006) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134705812644005) (lf 120958628315158) (lf 134705812644005) (lf 134705812644005)) (lf 3162439)) (node (node (lf 855771900802187414) (lf 1144026466142371916) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1026932878448541828) (lf 1044938474623098940) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8523751535) (lf 7674692299359418548256) (lf 8523751535) (lf 8523751535)) (lf 3473785))) (node (node (node (lf 598041) (lf 1026919680013271092) (lf 598041) (lf 598041)) (node (lf 12684927117) (lf 7896125296833490157620) (lf 12684927117) (lf 12684927117)) (node (lf 114912858267791) (lf 7674566188674247294990) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104664395965) (lf 972880885953790012) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5435957261) (lf 1144052852743716988) (lf 5435957261) (lf 5435957261)) (node (lf 11363716799950764670996) (lf 112157702914124) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1777753) (lf 846777894948012052) (lf 1777753) (lf 1777753)) (node (lf 3211553) (lf 140752254009424) (lf 3211553) (lf 3211553))) (node (node (lf 12416393367) (lf 117653784674332) (lf 12416393367) (lf 12416393367)) (node (lf 138551150198964) (lf 101164465807372) (lf 138551150198964) (lf 138551150198964)) (node (lf 135255501095078) (lf 1153009475872096282) (lf 135255501095078) (lf 135255501095078)) (lf 3391829)) (node (node (lf 12013838499) (lf 117658348290134) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 828743704692031500) (lf 4899528773) (lf 4899528773)) (node (lf 62129454063665) (lf 8560226086891635212320) (lf 62129454063665) (lf 62129454063665)) (lf 3473791))) (node (node (node (lf 1646761) (lf 102262098051077) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 9298122882434240004148) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716465226405969936) (lf 140749837549582) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1153061709118619838) (lf 120960776077400) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1543675923) (lf 927837185984806940) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 8412679181188222074958) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364451415) (lf 7305793440084505690132) (lf 69825364451415) (lf 69825364451415)) (lf 3244337)) (node (node (lf 102815008776339) (lf 837765198806204462) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015844126878) (lf 140754333990944) (lf 105015844126878) (lf 105015844126878)) (node (lf 909411) (lf 990895282449776666) (lf 909411) (lf 909411)) (lf 3211615)) (node (node (lf 12148088997) (lf 9297969756748374245422) (lf 12148088997) (lf 12148088997)) (node (lf 15638012101) (lf 828750301761896460) (lf 15638012101) (lf 15638012101)) (node (lf 2023635) (lf 828759099599880230) (lf 2023635) (lf 2023635)) (lf 5637373959))))) (node (node (node (node (node (lf 286731) (lf 9060433948) (lf 286731) (lf 286731)) (node (lf 11745435815) (lf 7896044228741662457902) (lf 11745435815) (lf 11745435815)) (node (lf 5302231115) (lf 990879888347234316) (lf 5302231115) (lf 5302231115)) (node (lf 1126035163149123762) (lf 120958628446246) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 2885787659) (lf 1135009369739460666) (lf 2885787659) (lf 2885787659)) (node (lf 97318524477583) (lf 9371972909123995729972) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432081) (lf 1153025967741452302) (lf 14027432081) (lf 14027432081)) (node (lf 3162371) (lf 17181671608) (lf 3162371) (lf 3162371))) (node (node (lf 10134659219) (lf 95665028186140) (lf 10134659219) (lf 10134659219)) (node (lf 170427658059798) (lf 113257214591054) (lf 170427658059798) (lf 170427658059798)) (node (lf 1576329145188270158) (lf 8560172037099036901396) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3424565)) (node (node (lf 102265185853578) (lf 95668115734574) (lf 102265185853578) (lf 102265185853578)) (node (lf 4228358193) (lf 846773493613166640) (lf 4228358193) (lf 4228358193)) (node (lf 811051) (lf 990900780007997466) (lf 811051) (lf 811051)) (lf 3514795))) (node (node (node (lf 1597603) (lf 10604290132) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 963865983540953134) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082829) (lf 120958628233228) (lf 114912724082829) (lf 114912724082829)) (node (lf 2089207) (lf 101166881685552) (lf 2089207) (lf 2089207))) (node (node (lf 81000833945388945089052676) (lf 7516880901) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703087) (lf 9298086856935755857978) (lf 7583703087) (lf 7583703087)) (node (lf 46734814781461) (lf 828747003763834900) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244301) (lf 882809986878046270) (lf 3244301) (lf 3244301))) (node (node (lf 46732801187861) (lf 963872580610506780) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550600218) (lf 139646433181780) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153042465383121056) (lf 828750302432985110) (lf 1153042465383121056) (lf 1153042465383121056)) (lf 3408193)) (node (node (lf 88521357615255) (lf 963872585442574394) (lf 88521357615255) (lf 88521357615255)) (node (lf 1613893) (lf 17181376611) (lf 1613893) (lf 1613893)) (node (lf 7584194637) (lf 8560081971703559094304) (lf 7584194637) (lf 7584194637)) (lf 3359091))) (node (node (node (lf 1237127) (lf 95663149137925) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 9371972905825460846638) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 140746884366348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 14020088513050675347516) (lf 1153035865627951152) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 113811198828687) (lf 139646433181703) (lf 113811198828687) (lf 113811198828687)) (node (lf 12148170899) (lf 1144016568389943354) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 720657310548230164) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277079) (lf 140752253911108) (lf 3277079) (lf 3277079))) (node (node (lf 963853893275631750) (lf 113255738097692) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33539064504349) (lf 125351842578522) (lf 33539064504349) (lf 33539064504349)) (node (lf 1062977070777794724) (lf 1153025968278323222) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3375437)) (node (node (lf 2214830105) (lf 113260301779022) (lf 2214830105) (lf 2214830105)) (node (lf 12027664485213765386246) (lf 140754334236734) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449731119) (lf 1153024869437767712) (lf 7449731119) (lf 7449731119)) (lf 3375485))) (node (node (node (lf 1384583) (lf 1144013269854748679) (lf 1384583) (lf 1384583)) (node (lf 1062952877965000868) (lf 927840485325258804) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 936862535504150670) (lf 828759097989267470) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9335178535360133824700) (lf 936853188446388286) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805715087) (lf 113260301500444) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447589) (lf 112157702963276) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384969) (lf 1044936278552674324) (lf 14564384969) (lf 14564384969)) (node (lf 3195173) (lf 1153049062452035672) (lf 3195173) (lf 3195173))) (node (node (lf 12416458905) (lf 125351037190172) (lf 12416458905) (lf 12416458905)) (node (lf 516143) (lf 846758100450377748) (lf 516143) (lf 516143)) (node (lf 7047258185) (lf 7674638252865355120666) (lf 7047258185) (lf 7047258185)) (lf 3178841)) (node (node (lf 55528894308389) (lf 138549069316186) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286981) (lf 666609716973174796) (lf 5973286981) (lf 5973286981)) (node (lf 958547) (lf 140752253616160) (lf 958547) (lf 958547)) (lf 95666437472284)))) (node (node (node (node (lf 1138821) (lf 9060614172) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 9297996778346138517550) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 990882087370522636) (lf 13758980291) (lf 13758980291)) (node (lf 958549) (lf 1153024869840420902) (lf 958549) (lf 958549))) (node (node (lf 11476770955) (lf 963882476215304197) (lf 11476770955) (lf 11476770955)) (node (lf 105015105904783) (lf 918836584202731578) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107603027) (lf 990900779202691086) (lf 6107603027) (lf 6107603027)) (node (lf 3416479) (lf 1153029269363392572) (lf 3416479) (lf 3416479))) (node (node (lf 10403111059) (lf 918833285130780700) (lf 10403111059) (lf 10403111059)) (node (lf 12416614568) (lf 9371972923417646891086) (lf 12416614568) (lf 12416614568)) (node (lf 17248788689) (lf 936830092662407188) (lf 17248788689) (lf 17248788689)) (lf 3408183)) (node (node (lf 18143888236557) (lf 918833290633904180) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926021685296) (lf 140749300326448) (lf 175926021685296) (lf 175926021685296)) (node (lf 1958125) (lf 1153040262198132762) (lf 1958125) (lf 1958125)) (lf 3457381))) (node (node (node (lf 172037) (lf 10604306522) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 1135002771931168814) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 846753702068322316) (lf 121510062301381) (lf 121510062301381)) (node (lf 25233883240) (lf 846773493277622320) (lf 25233883240) (lf 25233883240))) (node (node (lf 13758472331) (lf 139646433132549) (lf 13758472331) (lf 13758472331)) (node (lf 11879702697) (lf 1026922976333430842) (lf 11879702697) (lf 11879702697)) (node (lf 12544308436063486623764) (lf 990876590349172756) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3244303) (lf 1153040264614051902) (lf 3244303) (lf 3244303))) (node (node (lf 810731505810817156) (lf 1135009369000722460) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399648923) (lf 138546787516500) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 8560009908611962896406) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 105014166282391) (lf 1135009371282964538) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926090784102505085681668) (lf 882808887701962812) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16980484325) (lf 936849888300892192) (lf 16980484325) (lf 16980484325)) (lf 3506547))) (node (node (node (lf 139269) (lf 1026916381478387758) (lf 139269) (lf 139269)) (node (lf 11476967565) (lf 7527109350565335220276) (lf 11476967565) (lf 11476967565)) (node (lf 52232238784583) (lf 6124994650483552600078) (lf 52232238784583) (lf 52232238784583)) (node (lf 141304224719085) (lf 1044956071641022512) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1187857) (lf 1135032458745249799) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 1135009369001164858) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 990882087907393556) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195163) (lf 972886377472131142) (lf 3195163) (lf 3195163))) (node (node (lf 2214797335) (lf 1144027563506122780) (lf 2214797335) (lf 2214797335)) (node (lf 8389107765) (lf 139646433362010) (lf 8389107765) (lf 8389107765)) (node (lf 16577798343) (lf 828750302701420570) (lf 16577798343) (lf 16577798343)) (lf 3178833)) (node (node (lf 10805829777) (lf 10603937876) (lf 10805829777) (lf 10805829777)) (node (lf 13893181639) (lf 6493893502061884063756) (lf 13893181639) (lf 13893181639)) (node (lf 17114718415) (lf 7674728328156437577760) (lf 17114718415) (lf 17114718415)) (lf 3473789))) (node (node (node (lf 1384581) (lf 927843786880041018) (lf 1384581) (lf 1384581)) (node (lf 1062952877964951692) (lf 98962086985780) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1712209) (lf 1153018271159943182) (lf 1712209) (lf 1712209)) (node (lf 1720444884831944766) (lf 140750240546878) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 11879456909) (lf 125354929586204) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025301) (lf 1144026463994773580) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696389844703002650) (lf 7969840197942238478356) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227943)) (node (node (lf 32437539397651) (lf 125351842578460) (lf 32437539397651) (lf 32437539397651)) (node (lf 8523341883) (lf 101165405331482) (lf 8523341883) (lf 8523341883)) (node (lf 13282160193960214593576) (lf 846777895350665242) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3293529)) (node (node (lf 10773348927598900822020) (lf 1144039660281905252) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047159881) (lf 5903651734897633214476) (lf 7047159881) (lf 7047159881)) (node (lf 679987) (lf 1153018272636338212) (lf 679987) (lf 679987)) (lf 102263507337244)))) (node (node (node (node (lf 1204359) (lf 139647037456412) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 9371864819434403758126) (lf 7046766629) (lf 7046766629)) (node (lf 927853687049044106) (lf 7231916387398939181068) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389566517) (lf 891803991993270310) (lf 8389566517) (lf 8389566517))) (node (node (lf 13624270987) (lf 113255335444485) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 918836586081779770) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 972855591146553358) (lf 6107586627) (lf 6107586627)) (node (lf 3178761) (lf 972880879913992252) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 98962086723612) (lf 14161240211) (lf 14161240211)) (node (lf 101716906541208) (lf 117653784674388) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564335777) (lf 1044956069761974292) (lf 14564335777) (lf 14564335777)) (lf 3359035)) (node (node (lf 33537051025421) (lf 98966650437684) (lf 33537051025421) (lf 33537051025421)) (node (lf 1597507) (lf 103366442049596) (lf 1597507) (lf 1597507)) (node (lf 1958091) (lf 1153049058291286042) (lf 1958091) (lf 1958091)) (lf 3457387))) (node (node (node (lf 1220741) (lf 138549069406332) (lf 1220741) (lf 1220741)) (node (lf 3959775267) (lf 963865985285799982) (lf 3959775267) (lf 3959775267)) (node (lf 130306155323533) (lf 855760901323079692) (lf 130306155323533) (lf 130306155323533)) (node (lf 1040507) (lf 1153025970023153712) (lf 1040507) (lf 1040507))) (node (node (lf 9961448974183116652550) (lf 117656804786262) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 434227) (lf 963872580879171642) (lf 434227) (lf 434227)) (node (lf 48934106587159) (lf 6493974571253223391252) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195157) (lf 1153049060707205182) (lf 3195157) (lf 3195157))) (node (node (lf 98966248267908) (lf 963882476215304220) (lf 98966248267908) (lf 98966248267908)) (node (lf 9224227824150620029082) (lf 117655261102166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280612) (lf 828759098526138390) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260741)) (node (node (lf 105014032031887) (lf 1026932875830526028) (lf 105014032031887) (lf 105014032031887)) (node (lf 918844288368394372) (lf 120958896332860) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2072813) (lf 1044936279357980704) (lf 2072813) (lf 2072813)) (lf 3408249))) (node (node (node (lf 335889) (lf 837768495663366196) (lf 335889) (lf 335889)) (node (lf 12685025421) (lf 9297996781644673400884) (lf 12685025421) (lf 12685025421)) (node (lf 100949364644900102929465414) (lf 6125039686479826386958) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141304224653501) (lf 855787295641944124) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5435957263) (lf 138547391594608) (lf 5435957263) (lf 5435957263)) (node (lf 11363716799950764785700) (lf 8412643151291691417676) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1108004270019068054) (lf 7231916391796985692180) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3490077) (lf 972891875030270032) (lf 3490077) (lf 3490077))) (node (node (lf 5972959257) (lf 7516880924) (lf 5972959257) (lf 5972959257)) (node (lf 139100906021045) (lf 9372081021903331885156) (lf 139100906021045) (lf 139100906021045)) (node (lf 135255904026822) (lf 990879889286758426) (lf 135255904026822) (lf 135255904026822)) (lf 3342673)) (node (node (lf 2885984291) (lf 139648580960340) (lf 2885984291) (lf 2885984291)) (node (lf 14430101703) (lf 5903624713299868942348) (lf 14430101703) (lf 14430101703)) (node (lf 62129856913457) (lf 1153030366995988512) (lf 62129856913457) (lf 62129856913457)) (lf 3383707))) (node (node (node (lf 1646737) (lf 102263641817146) (lf 1646737) (lf 1646737)) (node (lf 34637904994319) (lf 1144013269855010868) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396576851988690042896) (lf 120958628249614) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141304358887615) (lf 120960239206480) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14027202705) (lf 810743593928343580) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759972) (lf 113257214541902) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980353229) (lf 7674701299961603538964) (lf 16980353229) (lf 16980353229)) (lf 3440943)) (node (node (lf 50031738707979) (lf 139646433361948) (lf 50031738707979) (lf 50031738707979)) (node (lf 140200551866543) (lf 101165807984672) (lf 140200551866543) (lf 140200551866543)) (node (lf 893027) (lf 140749837647898) (lf 893027) (lf 893027)) (lf 3473755)) (node (node (lf 12148056227) (lf 6862999539014284247086) (lf 12148056227) (lf 12148056227)) (node (lf 15638012103) (lf 693631314737446924) (lf 15638012103) (lf 15638012103)) (node (lf 2007251) (lf 1153024869706203172) (lf 2007251) (lf 2007251)) (lf 112159246352412)))) (node (node (node (node (lf 1335435) (lf 102265185689658) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 8412643134799017001006) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386380) (lf 846777894411141132) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980549861) (lf 855785096081817648) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155085) (lf 113258758275150) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 7896134307331279798330) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 828744804740546580) (lf 14430134419) (lf 14430134419)) (node (lf 3293449) (lf 140752253845564) (lf 3293449) (lf 3293449))) (node (node (lf 46731190509587) (lf 1144013269854748700) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638576050203) (lf 1144031961552699476) (lf 34638576050203) (lf 34638576050203)) (node (lf 120960776274080) (lf 7305604289999667413014) (lf 120960776274080) (lf 120960776274080)) (lf 3506491)) (node (node (lf 33537050976269) (lf 1144013272002838580) (lf 33537050976269) (lf 33537050976269)) (node (lf 14161584323) (lf 118759604838488) (lf 14161584323) (lf 14161584323)) (node (lf 1126030764565676202) (lf 828759099197227040) (lf 1126030764565676202) (lf 1126030764565676202)) (lf 3408241))) (node (node (node (lf 188423) (lf 837765197128482862) (lf 188423) (lf 188423)) (node (lf 1532075) (lf 95665028546606) (lf 1532075) (lf 1532075)) (node (lf 130306960629901) (lf 990910674673270796) (lf 130306960629901) (lf 130306960629901)) (node (lf 2089211) (lf 882802290296651824) (lf 2089211) (lf 2089211))) (node (node (lf 113810124972175) (lf 7516930053) (lf 113810124972175) (lf 113810124972175)) (node (lf 417827) (lf 9371909862027747311674) (lf 417827) (lf 417827)) (node (lf 52232641470487) (lf 7231844334202947633172) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326229) (lf 936856480941473860) (lf 3326229) (lf 3326229))) (node (node (lf 118208171548823) (lf 1135019264605519900) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548349) (lf 9371972927815693402198) (lf 1548349) (lf 1548349)) (node (lf 128108474179749) (lf 140749837615126) (lf 128108474179749) (lf 128108474179749)) (lf 3211591)) (node (node (lf 855771900802187406) (lf 113260301549646) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1026932878649892996) (lf 140750105632828) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7584211023) (lf 7969840204539308245024) (lf 7584211023) (lf 7584211023)) (lf 3506553))) (node (node (node (lf 598057) (lf 98964972896308) (lf 598057) (lf 598057)) (node (lf 15906349221) (lf 8412634130898297126964) (lf 15906349221) (lf 15906349221)) (node (lf 131405666967695) (lf 990879888481452046) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127525053) (lf 120958897029180) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3288604689) (lf 95668115193884) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447603) (lf 1135019264605585484) (lf 103916265447603) (lf 103916265447603)) (node (lf 5973401685) (lf 855785094202769428) (lf 5973401685) (lf 5973401685)) (node (lf 3244321) (lf 140751447769168) (lf 3244321) (lf 3244321))) (node (node (lf 14563877015) (lf 1026938369496236060) (lf 14563877015) (lf 14563877015)) (node (lf 1564735) (lf 846753702403866636) (lf 1564735) (lf 1564735)) (node (lf 135255903748262) (lf 990882088310046746) (lf 135255903748262) (lf 135255903748262)) (lf 3424597)) (node (node (lf 12013854883) (lf 1135024764445753430) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 6936642381429482881036) (lf 5436416071) (lf 5436416071)) (node (lf 13577312605488510992464) (lf 1153035864554209312) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506559))) (node (node (node (lf 7379454317793767374980) (lf 102263507779642) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 9371909858729212428340) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448525) (lf 990895281644470286) (lf 14027448525) (lf 14027448525)) (node (lf 1153061709118554302) (lf 1044953873154637912) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1812111379) (lf 95663149137948) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424645268) (lf 963883577471844430) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825364451407) (lf 7674728321559367811092) (lf 69825364451407) (lf 69825364451407)) (lf 3260721)) (node (node (lf 102815008776331) (lf 918829992099020846) (lf 102815008776331) (lf 102815008776331)) (node (lf 139650796044462) (lf 101166076420132) (lf 139650796044462) (lf 139650796044462)) (node (lf 1007727) (lf 1153024869035114522) (lf 1007727) (lf 1007727)) (lf 3244383)) (node (node (lf 15369412773) (lf 9371756733043346669614) (lf 15369412773) (lf 15369412773)) (node (lf 14564335817) (lf 6936696424625011425292) (lf 14564335817) (lf 14564335817)) (node (lf 2023603) (lf 990888686185218086) (lf 2023603) (lf 2023603)) (lf 9060384796))))))
set_option maxRecDepth 524288 in
private def p30671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3db279dc6411e753cae01b8f2a8417012410543d980960f6233ec63f0cf919fe31f867e8cf318fc33c46818c7e1a0219ec641067902ce01a80b2826b00dc09a4131806e04c2066c04501993c5e01b8f16828b011c0a24147808e051a0a4c0470291032602280c8819701140654133806e04ca0a1c047028504de01b8136840300e410043b980760ee21dbc03b076d0ef601d83bc877700ec1dd43bf80760efa19ac64106690cde32083368673190419c433b8c820cea333c63d0ccd199631e86648cc718f433146618c7a1982343c6352011006601c8018812f1a1c0064095812a025c2cf500f8492091c303900d893a127c014500b8746105c00e84a0a01318e431b8b509c27012c26a4c87990e09d470950079ada063c60e500599d206346bb5003986a33e40cc8dcaa0030fd41fd83a49a1f06340cc8bf49a1705ac186401980ce00641004c4d9a1e31342288d0a9fff005400b81829ffb3bb43c44ffb8c2616a4323c6350c8d3fe62058ef09ddf3bbc1c84ff784663e9a324c6350c913bf61198efc9feb332c0c98c0c9fe7332c60681931ab93fc624a84fd09dd1d363d2874c9aa313f43354bff97e22ffc0c98d5097e306340cc8bf09fdf1f4c7f6c693071d3fae26286069fd30ae416b478f8f1e1e943844fe78e060b5a7f2c2b706053f8e37c871c9e333c642f84fe1824e20427efcf130e491aae3d2878e817300f43e186ab01713f7601e80b88d371ecc34d80608dc71d5c0e587230dc53f6e23d8fbd9f7a01823b6c0610eda07a23c6c78d0f761f327ecc7670d831f0c3604fc582ce3f123d4c7cb0f5217c27ebc1cb1f973f2c3624fd58ed21ade3e286b69fa703f409d4f258c7e3c9279fc15f02851a9679f86a49fa30c143ed87118f761c423d5c7bb0f5617c2382c7cb0e091dae3d9876a9f9f1b6c7e6c7c30d553f2e3d986de9f6f3f2c7db8b389f9713f42808b089f931f143524fc782d23f16079807e9f8703d403f4fc18d4a1f14361476d8dce1a6234ec0610d3a1db27decfbd0d353efe3b58fbd8f661d4a7ddc045053d1ba63d986e89f7303ac03f47799dde0e3a339c16b00fd061e27e849509de1de43c3871f0fbe0c9c2c18672830b061c00e81849f6f13fc5804fb59de218542bc86449f6708540f447218e421cbc3bd467b8c7e189c2e4867a8cdf18ec1b7866e9f6308dc0f447658f761d927d7c0f700fd3c7631d81731e393eb639787209e9718ec1b78f4a9f570da47b04fa99e261f1a7d3c63b06c23d2a7d2c6410cc617e419a4fa384520c5a7d0c40d08813e7e1fe807e8d9b1f0c3664f9d8dc23e6e34e80609f331a543354f978b7a19aa7a6c3511d451e5e3cb858c8fab18a433c47c98c6a19ba347c68f0f911dce23885e28d2b18e43ea87d90d2a1a3c3e387731e9a15e43254f958c82199c2fc823f06753e4e122859e9f23190412283770ba21a042ff833c9f1f031c2344f8d8c8209141bb85d1066a17fc34047718fae1dc2338c6370ce1136632083790d01135626c85fd09a919b62e2863706e619b27c5c415082600a27c4c5cb07ae18ac2af4f87881a3d8a7c2c221043615123cac6950f2a1632348c6910ef13e0e2d68f8189fe18dc7bf86450f8e1a543ea872c9eff13fc20585c30c6e179c3358f1109d93df63e587729ef7104420780289ef319ac788cf110ee53dde01281829eeb181c7b9c09b0746045c0144f7186b216dc1334f6f850a0aca7b6c5010cd51d263d287489ed713dc2da86649ed311bc2344f678bc23d963e487cb0f3d1e76776879c9ec716e479a4f618b7a3d7e31b866c9ebb187c2d785449eb718dc1b4866c9eb3373467d819918713d5e063824506ea0a6a7aac24505353d4e2d98f349e8b3d143ea4f5181de0aca7a7c58d0eee1e943cb4f4d8c7213b42f386489e970af41914f4984660af4195466b8c6e19aa7a3c7711e8b1f5c3e346f98f4a1be27a1c0490b9a082a097c0351e7a04ba34ec79b0d390bfe01c821b03b2080217ac2f50bf20bfa7a0c6b71e7f1f1436e4f3d821a042c303405380ae014c04280a49e770b0c19a4f398bfe18142694ddd9b3e08646db45558aaa167a6e9c21d0436099a6e7cdcf1ba60f946ee4dcf87da0fa46e74f3787e20fcc2204f358c8208fc2cf4f3382d6100c7964f318b963cbe206859e9e4f08ec79340018012000425483ae9e5b012410f807e9e570424097437d86fa17441c04f2982ce0742793c5cd053137ae02583f700fd377e6f585dd1bbd0f3e1e783d1153d3c9632083809e470b9c1864f21816616e41334181865a060278fc0ed03a11b9e3e286e68e7b1f0c39e4485890a01fa78ec3290bde13ca78dc23f04da099c19d808d01de02ca38bc63d0b5e187c331464d9e3619343e386950e2e1e9c19185870be13c6e2bb857b0be20c8c78cc7ab0f761c6a78bc10702693c562e9846c9e271f5c38b4f118d1e1f62787c3d300513c3632083590b6e198a785c2c305f93c260de828903753c1e36287b30d5d1cb631b85c30cd51a4e349872c9e0b192c2bd83229e070ed40144f018c6e19ba77dc3250bd23bea77fc7d90e331f2c38c4efd85720c8a77dc3270af6191a77cc6370ee21dcc34a868f0f8e1f6432285750cd53bde35587c30e9d0c46320823f06690c3e1888079061d3bd630585ad0c8d3bce30886309de318e424784ec9ddf1c94776c7d70fa9) (ReplayFast.packedGroup 6 0x15d47af51358d3e1ed2899c2bd0f8944c606a80d31b4544be0b182e9062d44b60448fdc98b3038406b8c58a257058c17e51298dd61a62893c07b00fa0c5288cc0752231449603a8073062d448e24a848d164d44860ae8314a23f183c3088a76a23b403426b511b8bfe181426b511980e60c5288bc23304fd44563c287daa22707540f4510d847e4434786511182ca04da887c23f067144362fc833aa2173d14325510985960cea883cf450c9144160ad8148a2071adc36151018b96167a87fc08d030543f638382d8a1f718841ab82c30cc6164c19d50f98c3a43de15b90f5824e0b62573cef515cd43ce10b8f9aa1e3182c32450c38b56430a877c2b906820c92876c073056543ae122833ca1d3102421050e7824e12c2872c7710da9438e15a833a828b043c0a250e18b320cf286fc5b70cc543760f28536a1b7172c31583d70aad43662018572a1af0adc3d550d58b160caa869c3490f4d434630a8648a19f188433150cd8af6191a865c23b04d5432611d829aa18f08ec2cf50c58ba20ddc34050c3875a14e2860c1ff05f942fe1018308a037188c80d50bd8c8a3d1478050bba01e0cea845c67d0cfe17fc84550b988fe103482fc5cb20bd42de2d886230a8542d62c284eca1670d2c0c3c173030d42c63058644a063185c81850af83fe0bd2856c4df0959405e2d69016828705640a150ab83fe1512854c62b0ab1429e1618336a14b0b24105424984920ce2851c5610ab142861a9909f8c2e192284ec7850c61426e34f87c6a1331a6c35750978c163ec284ac59d04d5424e24a848f1635424615e8324a11f057c0a4508d8e1617c2845c59906693dd633b86751eea3cd2844c1670629421e1a8864aa10b0b0c17c5083865a061212fc25f0b3d42060ad814289871234261507f8d6e1a5a83ec1ff20f716cc2a550798af2191283bc3570ccd41d62e9859ea0e71e1438d5071891a12b2837c32d07013ef6161860688f33ef423c506d8d221f7c780506b8fb241a63478644a0cf16a43098644a0cb08fc79d506383ee099a830c48f0f71417e1eb8464a0bb189c2e486789df33be427685790b02416e3228f450cd5412e30e87aa8f7318543dc8ef909da1f6482550598e5e1d4a82bceed09da412e2c0866a9f0b155c2ae858f0b9a3e14825820aa0ab1584829c4dd0c59414634c87830add413e7a28646a09b1d8c3e8504b83b21512824c39b07b1411e32390459f520c923b0c7490ec13fc627b8ff0a087172431383f50806155a820c7ab0eea13b281fc5c90c4e157c2ab903d844215ca81dc221041540e60b1830ca06f0b840994d1b8952346a81acf7d09d940ce0e88524a0630d4c32344c389be130a817c5af0c3e19826ebc60d0a6934c66f08dd7097a34c2816c245053d40462d79010a057024c06450298d1e1eda813c10f02ba050a812c4830a49408e3c28774a043058c099501f848a0cd280ecf3d02653bf62d58efca03707fc17b50198fb23df45f850179e8e191a3dccf7d0d1e1ee280ac6890d59404e360868aa023187c2a14ff18b6a19827e9c09301953f1623f840d08c93ed62e887d49f6714d425687630f213ec62d686449e9316b47908f470c893c8e2e787d49e43125478ec40909d93c6e20584ec9e0b043c0a14efd875a14d2233c59708cd3bee04b868a9de3137c3164bf188123bc23ebc22506251f2e3208f1a8f8b18d432647c38c6a3c123ddc4091e39061e31d81868f7318d47da412f82c204ba3d9c0351e411ec631a8efa8f5f13fc39647ad83362fc23d3c63b1df91e9601f8fd28f4708a47e2479b8c6e3fc23ccc0311f611e2e0188fb286db0db47a4400187ce00023c3c2251e4506060468180864f18ec19345358a5214d2094c02f025107be01881ee83d700c40f541ed806207b20f4c03103d10ec601983b0875f00cc1d743b380660eca054c02d0151029601680a4814f00b405340ab805a02aa09dc03f027504b6017812c816f00f405b40bb807a02ea05ec03d01790816020820483e300c40f8412b805e04aa1e2c04307890f1e02183c68787010c1e143cb80860f2a1e4c04307911d763e5875c8eab1f2c3c5469f8fae1a7a386c7d70e1900363cd800c8e6f1e6c39b46f18f361bc2354c79b0d511bfe3cd86fe8d631e6c35847438f361d523a0c79b0e851cd63d987348ddf1ecc37746c58f661b1235cc7b30d711cbe3d987408e2b1cbc38a470b8e5e1c2a36cc72f0db11d8e3c387628e971e1c3a546d78f0e1b5a3cbc7a50f2d1e4e3d287a28f0b1eec3dc47078f761c1a3afc7bb0ebd1c8e39187848e771c8c39d47578e461d5a3a2c7230e891e0e3c187928e031e0c38046f38f061bca375c7830dd51a263e286888e671f1439946cf8f8a1b3a24dc7c30935025e3e180968ddb1f0c37645f18f6217c23acc7af0be11a863d685f08d3f1e9c2f8458d8f32163224dc7590935018635080608d331a7c03046978d320182345c69700c10036345800c8d1b1a3400646898d120032804c3ad0b561864210809f04da079429c43238c760c8a195c63b06550c9631d8324865318ec19446458c6a1912325c6350c953bd631a8ef489e318e427844f58c7213d2276c63909d913be31c84ee89e718e427945378a5214da29cc5290a713cfe0238f3e8fab18fc3ea4f4384363d0a7b8c23f1ee13d5e2e98f569ed718f47b54f6d8b86)) (q (ReplayFast.packedGroup 6 0x481e2dc826ca39718348e5520581ce40aa901c047008a070a900c3691e0242743ed51c3866a0cfc32447b9891e13fc3dc4907a3861ed2245c48b120d47fe0118200a3b70d5c867501789ea1a443ef8f6c9e43405c79050a5a09e19aa82fc6451e8e3c6a46fc5cf09b1122e245890b0b92189c46f500f8d1e4602764d0290c59237e26c88de91fb0f5c86d905b09b6157c79f82210046082a2b2c2170ac9122e481864f121216948f186450c8216f432789090f8e3bb46a88901214a17f43f487e71d921814807848b11fa1f3c3b887930b4a436c2b085df08de417c20284f302da476c19e50a58b7a1f1c7768d51120223f4764864107ae436c2e5862b0abe181c11090a4a0b70f5c31584d2a0a716cc13548fd8c9e24242d288fd20a616f482d51fda0d63db282dc64f1212478c82d505389fe240a764cec90bee17cc32789090b4a478c32287cd0f0a240c27e8f81120223f48fd83d720a6134a8fdc56121b53b263278ec9121147e62b1862c9d93240c83088fe9a373b2468d8ee4a3eb3eb43f08f5e91f70e1419a48f78c9e24223a5d1c90c59196e2e784648c9f478c3a5861f120a23fc8fa865b0d061944327890b120e16f42b185a30c5e1ef435587930a6a14dc2f085df074e0eb40f282a108de23ec8be84408cb747d48fd91f911f21d2c30f890511fe47d47b588fb075a16ac294862111ee17e48f1865b120618e424791fd0a7247943c451fd8fce07943e551fb8b6e19928fcc74b0c4223dc15c863b0c3e241447f91f51ed623ec1d685ab0a52478c481848f0d3e1e2429a8563120d47d63a5833f0c3e241431088f711fe47d41ac88f8a3eb478c8fa8906a3ef3d7c2c18322a3eb0ae431d85290ac6168c31787bd0f6e1aac38287a90a6a129c16c51f38e0e1e143d582d9094a18c23a5c74b120547be31791ed8f0a1e82855c62b0aad1d2e3a589070d06242c85588f90b6e16f41ac823f0cce0da427b850b1ebe23fc47d87d9091e10247be84ed09e613fc27e816d11fa240419d83d71e7142ae2db874b0d06242c48385bd06ca3d7c3ed878523c642ac8a6c5610c5d42ae3a586831216241c2de83651ebe1f6438c90ab0b16102447d84f70cce0cfc8a650ab8e961a0c48589070b7a0d947af87db0f0a1c1c8f190ab0cce0cfc1ad88f705720b5c31781e50ac647b28a6c32305720d6c47b50ab8e961a0c48589070b7a0d947af87d91efa1f7431b91e309ee23fc47d848f0b4e13cc190914d0f2e0d0429488f721562412190c58706421ea23a5c74b120d47b62a28904979b073427485248e973fc447d91e30b4e2f3438b8663120a16442b188ff12060eb424784090a6a1e443a58763083a12b4237847109be23f482f8900979b16dc7f888fb11fe240c31c848f081247bc5e68563120a150c2a283a703ca0cfc2d391e306b63c3412988f711f20ae416b87090e061d2434f841d0bba2e3a5e6d1ef120623fc247863923c62f348f646a18f2e1a828f7c56123c647bc78688f920ba242c1b2862f23e344547af51ef8b7a417448551ed86b63c3447b88f905721ea43db862ea04b073c81251eba28e0adc84651e98d561dda8f3c74b0f21479615b869ea29b16f41b2914c9fbf3f7c1c751e38c1e23fa8f0c561054217828efc22d062946ee2de856323763d7a7d0c47f1f41477605882b2a3b70d7c7af51c5a38a1f728ecc2c31e160bdc0b18130a3af169484351d58bfe0cea8e9c1ff0b66099a3aac7550f3d474689f87daa39f158c29b91cda39218ba8e5c5630a6947263aa87b6a1bb1aac86e51c78ac247163c985e0a3873bb433551c186de28021a4c6170692191a8dfc79d0cd546f62d990aaa3771e742ef413d8046007409e911ca3733cf48d44113828e044608981110c0d46de04580e50166454406491b5881a174c8c851b3878646c63a286b2a35f173414b51ad804606b4840444b81fa04b2221c44b0b22110a21fc43f085a167a371c0e10dc611da8d5c2c9048e0cea8d4c1610261469e2d98544a34b1b7c0e546f5840a0f243a286f49e5f0eec1db85b11e5d468e01680dd0d1546862c9859d088d467e011801f031146760b380e71f3d466e176813288d71d14365446788ce11aa8ccc5c90d011c0634c870105591596020803103aa081437686e50d1615940f550ed80f243b28cbc5dd1cf546562e8837b0cfd464e2c78597088d46462dc90c6a31f1c941c8518d82d60c528c5c6c10f4902e604480b8a3130acc111826ca30f043c79f5185820e04c27b3c5a51ecd460e03e82b2a30316948bfc617069e191a8bec5910b3a099a8bdc5b70c42199a8bcc427086e167a8bbc22b1bd545d621880f122e700840595171822a02341978188a2df1ae4357516d8a7e0eea8b5c1150c0d45a607e812aa2cf077410051658436082a8b1c53f0ae545862658146a2bf0424098515d81fe064c095515b811a02ca8acc0831fba029c8abcfc90d5945562d9859f049e15128a9c6eb0d9102ee04180ba82f7040c0bd813b0d8a1b428a8c08b01ca032a8a7c7251dda3d7a8a6c63b22961e5c3ee8f5ea29717b48a4cf5f1dfe0c8a787d00d223a134c0a08f0e9ecf3d9c32251019f1644028a3c2b705ad45160a7912d02061abc362813a9f3f00ec7cf514387d603847ed514186fe031c1c0513f8f0a18ba89ec173034144ee24a848d164944e61a1891ea26f) (ReplayFast.packedGroup 6 0x1694835532d8b4a413a7a0c1531e811bd61f886f4a50b058c942525b80ce496a92cc36924b1450e0ab9142a61b188c996530b80e6457a979c3eb261541c630a9070a59716949794fd782063f5a2c4c14f259504f6036813c8287041c0a143218b120c828a5c57d22953f0e0238fc2a4fb035c93e528181ae4a02938c15124e149e606b9278a4cb058c932519d845a4672976c22726193b3e1ab92ec882310447675163844e458a943c3fb250d4cde31490c4a227083c88951cb8b46472a928c18f24a1466e0b1919aa21b0d6488640bb81a202ea898c0d7226131660718c588f4b05343d2436d8c760db247cc48b11f14cd60b0915e98a300f4628521587e2485291fc0e5247d46663139198a0fb188c83e504987e241227a1c1d91e854cce2e980c7053d47d61b791f51e954ca61a082a726514cc61a782a71fde4602835d06b1ebd4c061639300a09f413c7af532f83323372996c1ff20fa10ec9034fe98c223fa2995d191085609a27eac1551fa94ca61b18fdf0f4d4c9e7d687d30c91433e1ad90cea64b13fc278532386ca05cc8fa8326a6431c84194531f8aea15ec8a4531d847640ea339c2290ce5156e2e6855aa6371ea43878302a6330fac071868aa62f16d4333522b868248aa98ac62b0ab94c4e01f81510d354c4622980bca61f08a48768314a61b14fc100530b88a611da77bc0d10106114c9408ef708ed4c26078843522b54c1e2c7859904cd4c1607580cc8133026c04c859ea607026c20b5301858a00a297fc22b0ae54bf607b8488a2cb07648b252618736498297dcc73065a31c2915c2b90f4e48ac16c4fc382b63f0a7dec6411f794be616282c71f154bde203841ca5eb3d942f152f3854e1782978d031056e426a4f0c9e1139613ec4f452ef82c2074214ec0d30d5e0dac05e4295853a166414a427f8b8209fa908c5af24214bb679d862125d7164c33352e98fb21c6484852e78b721102852c6ab0a713f4e0738fd29daf182c8524ecf815e090404e4c97992e3b5c2288ecea58b0f941cc844f253145a60a691689e5f0edc958839d08c91bd6824839b1e5d098613092c48193032c064844d04e21bd2972d28307b145ae08b916aa5c7020c06880a6a5c316c42a2400b801607aa96fc39925514b7622792a8a5b701e403a81d0a5b345e405952d780660f947cd52d587ea01fa93ec08924f91a9635280a6a5a7106423b52d1a13244b2967cf9b259b1b840e5512b81e244aa965c18d03954b2636d81caa58f10042d98572a583100c960426f8966489a132c2650b2609ba962c24f0b3d4b0e23583c6a58305a422f52bf835246da907d20f03954af60c992aca577486c10052b981da4ade21d80b2a56b05ac20184eaa56703b405952b187360fc41db52af81ba106c05352ad810a029a955c62924e94aa61ef83c29faf053c7eb813aa54f08b403f515981a2106c2299158a54b069c0a252a381064a860688fdca53f0fd41ec529d821e051a94dc08b01ca02ca93bc1b324ed4a6626083c2a52f089c6f543af88ee1d4c3a787351f9a0ebc0048fdc90773c1c8964839907620e403f52958b9e19fa949c3e508ed1ece04687b2a5230424935528f8022005c03f41dd83ba0b32946c00f002a01fa945cf3d02614a261ef844f08ed4a1e21d83b6a50b04cc17082ef0c0d4a0e2e58558811f023c048859ea503114c7ee516d87fa45b293fc27b016d49f62288fdc8d7700bc35d527b835a46da815c1b7205549e6041841b015149de0af814488bf00d4076807e88b7116c22f859ea4eb173c34047a786820d8c3d3527386f6082a8bdc3690ef23d7a230c35b22f50a3623084630b3d0a0e141828d0b3d49c625e813aa2c70ff48b1526f80ee01d41dd926d804e0802879c03102a200fc1f790f29fab04ac7ea84e4a4d705940985269845a08942a2526780e601dc2754f4183963d04095526585de0c5a931c03307ce3e6a930c3f9085e0eda5eac089016d1eb63d68bd503222f7a92fc6210c3e080292ec26704da03bc059514581a6451292dc04500c60a7c159525986c226c2055c41b01ba02aa92bc7930eed1aee7cd86bb02554956072808b0191462e8c5868aa4a700e401a826ca4a30364927c085014949361fd83baa30b05648c2524b86f61a02924c39920b144ae21a80b2a2530c3c895831483e344a40f8476d83aa1db2923c2890565491600a80630165490e1148314a48348a4098523f8116033291ed1ed0bc148ee363813aa47301ec91c51bb8b4646ea91cc07d062d48de28d85110cc148d60ad81af03a148ce0b08136a463054425d8fd982763f64272505989724162917c109026948b60c780d9010a0294352c6a5039548ae7898702a45300740595227829e04ea912c3290b1613ca7d9c22704d11fb62d583ad1f651fae3f587ed00fd1fa63f387e900fd488e0b18136a4431f6438c8324a43f05ac03f8229044a09a290ec6ed0d150aee30d853305ad047608e82bb05b1484630f8666a37b188c8de4c51807e4844628469d8d3a139282cc3eb089e0f0c82c847683bf077c166521b8b66150a8b0c15f22c148660128146a42f057c2659212a42b0e6c1dd521387ea13aa268c4cf09a2181a908c04118ca48448908c7ca423087c63e520f8dba1adc094520d820e05640a3520b8bfe17e42a1839b1f0948261648247066940ee2af903b0aad))) (q (q (ReplayFast.packedGroup 6 0x17829d2c785268949be4a7834d14d9495e9aa925e91f70d6411f85b70cce17e419a8375242219047b8826b05fe46dc79343ab86b20c3c11f85b70c820cec19c85f905960dd498b8667026a142c289850f075623ec15082b1051623d45ce8ef7811e02ca5ced3ad274923ee1d5826b25363bdc1c68cb91a9e065447a43ab9ade33746d5818d11e90b7611f83590b6e0c6416e850b09ee1944289850f075605b43c7922f11f60a848768fa3044609541598077173a007c7bb8201076e150c2b09257274a462292bc96d11f2250424785c10b4e102492b85e0a313337472e84a91cb12e761ac85b705ba142c27b86510a26143c1d588fb047e1e3c11182b300c609548c490ed1f460a840f2922f02da447c929817f1f9649bc19a81b5274a247c4b68941056e2e744b293bd0a6a14da9dec1f90c5644729d2c34d150a2984247840909e61dec349839325f7066c0ce8bdca4df05fc0be85ff06620b240e08c2119be31cc7358e67028e067c2298f0f129d3f2e1c78cdd1b56307c39481990e0e451c48f48fb847e09ac046915b2536033c8928fcb0306045447d4fcba45e0c649d281b525f649bc7118cd31b3e34dc27184df0336072c7e587a4a5f7387497d8cdd1cc236ac72e8e5b054e0aa401e9311005e054c7e69318a74b395c70f838d1b590eae88f823f06320cec19c82b5059604d41878385075643b48c481bb0272051c79c92b1277a14dc2b193a4a26b44d49a253bd8a8615849d253ad832a065c5ee53a58c5e0c1438687b4a3134a6c0749188875709ac94d83ab1dee49be15388f9069a27fa77bcd631c4638846698e271b3e319c0ca808909c63164738c1cb1f9e4a021d5ce1d1ade33746d582a7031a23e216ec2dd06b208fc2db86670bf20cd41d583848f1f4974046826c87570d6490890ed1f4608fc2db86670bf20cec9178537066a05fc0db83ab0ac61e3c13680ef1d0a08ac159478f84460954159926f01ee110a1d5d25d04460954159926f01ee31dc7388e83184e39dc1d683ab1ded14de5438973069a4eb216ecf7103ca08fc1ac85b70cce17e419d9211223e0c6491793bd0b464e9415388f913fe158c093834d0a6e1e3c16e53bd950e25cc523834d024e0a9c66a51e9a3d214e27c7c40d1f1d4eee1ce859ea773163c2cb8440a76f0e741de53b5862a0be29d9cb4b15d6183c247840909e61dd43c2862f0c62158426f85590c562cfa9d7c5b51f4114d630c85a30ac6123c1d68409275e14d29d8d345071e1a4c3e053afa3d213ca9d6c12719b94bae975833aa75717042f053a9a68a0adc9d3c7b70e0a0b629d2c30f1c4907ee2d8854303f615127bbc0211eed4e8e1ce83b6a6df0dd49b74c139826067470e53a180c21d5c23b539f8a8a15241f8839b0b620eda9cec07700f607429cdc4df0c614e5e2b081e50a894e4e6d28cd9031a35a29c3cd751b660634672498b99ca35d40c98c268a7f4e149c9853f06be08fc19a83390596262c9c389f50b6e060c2e6809b1e694e1e1af823f06720cd4832817f22ce2d5c5468979069a4e5a4c5c35f047e0ce419a9065131605fc9c391678bf216dc98b925d22ce01d411180b304d54e1e1b38a4ca247012c1ea8028973b448c26f8b9d0c62142c9c3539980fa13aa9c9d3852725495e92b84f2a72f049c30c8529056e0b64381868716a24e56247869ea7270d64342538b81e607429c3c7b517472e8c5d0869e973f39f467284a91ce12e7689184df0c622e7c5ce91348a7f0d7c9c3861f0b5e1a0c9c583592412484498b8513047e494c19a8339059605fc92e938d00520c1c29f520b84d64a6c14a4307847e494c19c817f066a0b2c904938d005217fc15a9065223e17349058f530ac20e842af8203271e0a1c0e081390c5e1ed43868306a723123c279538f84d64a6c864453f8c0a17fc905853f271e15341d08f52a71f40ec2cb83a4a71b011c02281c0894315c4111854487470e8c250538b8d0616bc1af864106b2262c80f824505960ce40c1809b271317342cf4fbb80923eea4c5c36713154e1e342938586be46629c1c639091e1ea29c0c31505f54dfe03c821f02620bea781c0c7037d07ee0fd8f02a6fb392466c84a91c793e3e2e98f8e8f7709141ba833c8b1b10242c687971f5a1ddc3dd50359aa2125427e90350fb14dee306934520e6424298bc4f7262d43762b1860d0b4647147b082a10fba437413353798c7a16dc2cf809b03054dde2e6862b0ab2157c116937587ee15ca389c30304fa1be43895063847a418a9b9c36106d22ad29b8c5cd052e47842ac536f848a3cea9b6c2a7238902fe05f8466a6d7184c9b39369a3da4d129b3c56325954d967768f131ebe160c7d353638b063d7a9b0c5a90c2614da9afc7e10d261f6c3888391029e0c129aec60b0e4e1c943478eed226e191a965c5c125954d6e01c806f006e01b418a82f4a6b307dc0f144878c620e4426e81c50a3d12162438484a6af08fc1335355803e46aa9a9c563267547162de85a31ec2158c8e253519562255c0b98b22a69f0d141198ffb269b3ea47d3534b868a191c3e38f1306ca3e9c2c1904ea6930fdc1ec53478c364d162b1862e803f007c0118182a68717042e28b30a68347bc2f0533f803e08f492e4fa58b6e08fc7d2533d86e64cee31790d3a22a3d821a4c3491f52434a991c343264542ee32090baa673) (ReplayFast.packedGroup 6 0xd840bb890902e629020bbc233054e3f7c191417586861a0c4ba83430d0624241a1868312d61a0c1b0836d06360c7415385c10e26080c1a1816d0c1e18ec247817502ee359c0f581c5039a073c1c9881112e21ca42e486270abe46f48bb8b5283d70d8431d8715016a445c37b87ab16a614b429590ed248603a4159820d03fa08ac5bf91bd006207ac46786eb0d191c560dd81bf027219d433b83050e2a1f04851862e96a71e143d5862f171215849f2436d8d060d843078c1506da0d843078b52a6b315848de42c5858a4d625a9d09126f61c6c78987850e4a18bc1c78561237a2d4a60ac60f0d0630541b6ca4906da0af49f14c158d0630541a1860f12120db49f38f13038a1c941c9453f891e1704119863b0b4e402429f85ed23e54f9e15e82330b820db438e871b0df21c443c2827f04fa0c1431780b5040604e42b081c127cb19d433b8558982b0d0c60a53e38e361c443c283030c5e4f8610193df8ac24f762e493db8c4e15629ebd3d727b30dec8cc53d78d062b3c30793d90f821a4c50793c327ae0d9c1c78393032224ba9ebc683158a2b3c30793d90f6e3df43c28a0f06ce4f0c247900927ae2a629ecc62f268a15848de8acaa7af1bdc3ba84f30b16102c13f8aa7016a4f562e792568af7026c2bd8683135e27c44ce82b906820d849e7871b06464f1424789e6a79f0d841a091c7071e0aac99482b90c1e4f3a9e2c3610682471c1c782ab27a64ca415c863b0c1e161c19085f123d61c3c3db870b27894f4e99483410572183c1b091c721220e3c38d82ab279f1c1c38887851fd24f1616c81250ac947ce31d87750ef61eac7d685870655471e1a082b90c761ca43938d650e32161c7d34d658c1e47ca2b2c62f0aca3f92395c3fb076d15ee04d8d65279e0a84341860f13e223cc1a18361278a4ec41c7857b0b0627b439591c723794f46247840b09e54f167ef8fa68a7f102429f53bf8c4e49d29acc23d26b14cae2c8859d04d9495e20692569acb1a0c31f809b1aca17444d789f106c223cc1a1932b13da4dec0b989e6a65708ec9dd85b9047641f40ff932aa77716cc83e93bb278d472610481e2a26b00e401a82649ad7183c1d693452392472a6b3c5290c760af489a4d6581364f1434189890d0627c434193bf054e4f3c479834313ce08cc3418173091e35941938d690cee1c7438f850f1ad61be43488d6704fe13cc22980b5080a11a44e453cf8d0626ba9e6c5c90ab14f2e1018558a79311a42028796a78b026c0c253bd80424ef21cfc39f27894f1e83e91bd278b0ff41db4ae98b4e168c57453c3959e0a9c50753c188fe103422353bf935e0d8c4c453bd804a062a860c62321812d4e5a982a714894ed68928f289e9f10fc6b9453f9e9e402217accf1185a06646e0409b8a7e026c34182f523320ddc1bc93ac882f067c6e0439d873a105a9d6c9f1054e262260ac975054e2422609c4f91cd10bd617a8bdb86ee46622a8c2031fc90bd68cc86770cea154419693ad17b64c3c876915f05ea07fc0fe9165056601dc2b9855897b70cc419683790cee08fc3418641182644647948cd517b6368465b88f3033e2fec9da8da497b70cb43208c1517b623ca66ac16322bd2f6e66a819d19b24ed45ed4c15865a1904479819b033238b460a93b5887e456a609d3b51c3a4ef4669810911e643fc60953bd8236066c17a82f912ea07940ff860911f625c29d6d1990aa20cb41bc8683245e0c3c9de8cdd11e634de1a6899c8aa346641bc86770cea08fc3418e23061e34dc876813727164eb419d93bf1972329c2a8819111e54efe71193bda77a23ca6a7c1951a9d4ef6093899ca75b0cfc1c787290e0e4eb487c899ca75b1e14388891d0c1e3f9431791898406428a711c23f05860d5419d4d378d060c3c6b18e27275a04dc09a9111230a019409e8e23231234da9d6ccd3275a4ed66cf85131c494eb60c688f2a6f3337c73481990a2636b29b4c35520c949be20584f48ee716fc3b9525788fe11a28f4c4bb12c507ee31181faa39f17fc34051898976277a8b3ccd91ad2064c60d443d885610f42cf50eb86ee43aa04dc53f01361a12852c619075a47a4804c48f075535ce6b98c25031e36ba7e5cd751b66063c6134b9da1da4e2a04dc23f06b216dc929809b0c1e3f2c27b8aef169e123c2048b9d05860cec3e5816d03ca07fc2798b550eee0eb42d590a4973b25dc545834d024e2e742a8c2cb026a15427e5c23f06b216dc23086670bf22e7619d8a8b12ee48bc575c34d024e15461878cdc860f1aac3a49008813716dc1ac823f01360b0c832862106764c5c0b6878f03ca07fc0fe860f060e4dbc2a8810905f20c54039915b04d60a2c14293b311f7168c8e745518b6e060c9bc808d051609aa183c23f05860cec3c781fd060e457c9da453796962bac1d5c40909e50c1e03990ed22b609aa16ed1570175026e1ac82dd061e16dc11f8641075648bc04d850b09ee1944289850f0f1e0c1c7bb85370aa20a8412a8b9d11e9154600f8f770f1e09ac04691b722b6060c03b807522d60edc10085430aa23c9a29bc1e5245e0c3c88f91891cb6458c1db8e6300ee17748ad8fca860f0d642db823f06ea05fc19a830722cd026e9178359061e447c2db823f2422199c29b85f90b460cd41ba8e5f0ac623ec15082af05163cd404d925724ba103493785bf26d2)) (q (ReplayFast.packedGroup 6 0xd9c1c7933106a224348de892a93ef080c1af8fe513ed2e6630a848f02da388c2d28645061e2b8c2878513047e2e640b68f910c2a169432287cd0f0a18bc3e9869311f20d445d185dd1b5b4e141c74ba38c7e17247a74b9982da1f4c34982a706ce0e3c998833f06a20ce41bc88e095af10642d286450fa61a4c3e387710f9e1e4c27984050b02102c5cc85c90c7e2b5c8c88ba19406436c5034b998b4a0a9c1b385e3071e0e4c1a886e295af17247b14a5b8136190c27c848f0c2a296c56b8ae38b4a19143e986930f8e1f3431a8643061e2e845d190d7056a2b8c1ae890d06a2397a571c16d047e43ac19e833b06be0de419f838f054e25ea56bc16d0c2a169432287cd0f0a2e6471193450c5e15848de8dad1415296e30a85a50c8a1f1c3b887cd091e18d480484f3080a16142058ad714b6435c5274ad78c2a169432287c70ee2123c279840b20121f343c293450c5e1f042b091bd15c6436c56b4a5b8f0a4d1486b8a5f14b6173c7a94dad8ba24d143e08ab90c521a046b3c37b13552e660b68e230c2a169432287cd0f0a1f3c3c9936725960a9c2e085610bc646f454a84711546436c3e08ab891b34d6454a45d582e60d0c5bf4175831e107a092c3ad0c3214a420485a70d561d243cb8efd0baa107204dc175013604945688977173223645454b998686183c15c812705b21c0c3b88f13169e123c0b9922491b323645cc8c7389ee118260ac36304660c9a5ccc09b02ea04945688aef12ee2d3c5c4c34302e61c343bd8fad16ff0d8484843218686183c15e8361071e1ca439387110f0a1c6418286310f823e9c84884e3046e08e40b783210276124400686c696a7479c8744a8986860d8c1198a1782e61c34390832691b305d434248d58c1e3bc2467c127274e1f02408c4f30b160c9a3e0c60f27351e9e24690ac8ebb16fc2a24755875a472a38ac3411fd11c4e04681888e1b05cc8044705835607422ecd16b0311175e03d80790ae5068e80490e50345151623885de8a7f16fc2b185a3075a11c48e587550bbd14de9909008852f087c14a427da12247cc38d84f30b0a1eaa092c27d061e05d409286850c1e0af41b08297067e19640bb85370a7e471c9e98127072205b416c81c5038e1c0c3858fcb0e1a1f0412e8df30392159229fc60f061e0d8429b8a85057a18ec247817321222e8478c4537923e4f3c38d8fa7278a123c4b64297824a0d8415e827d061e05d434285b70c1e026c14b823b0a6e13dc287853f06862e5472d854505420e3c39391c727062a122a2cb95057a183c1338e1d03ca177431787b70e0a4e0c7f48a848a7f0d8415e863b0c1e247c4b689410682471c24784090b4e2e5472d838f278a1764350453786c216dc30792110a6e079413382a10a7e0d0c9d8838f238e2a1a29fc361123e25cc1a093b08a6f183c47d8a870682397a14bc361061e0dfc72b8341227109f609281750d0a026c230851306b6188498b85450b6e18f430782bd06c214dc29f8297047609f415081ff0bae0d0c5d6838f27621c9c9c18b4a83ff07fc9e3802124b914fe1b082bd0c76183c11985c102ee0d0c4a0896d0bae169c247853f081246f40b686a10ae206f48908b98852f290c3278a17091e05cc14b453786c20af4307837f047614dc150828505164eec2eb834327622d2c0b993b28baf25046b589728a6f183c8e9826703ca23ec4b98b4b091e05cc8f985368a8b0e040c2836111ea0d0c6bc836d82e627a214bd1f3201109f611d920b271e3d0c133412582ea1a142db860f01360a5c1b68a59061e0adc092823b0e2609f42eb8715067e194c1298931024e4ea416c8acd0e1615143e0914c8e2b0db452c8931024e0d3466e92330e1348bc37bd1850379175e04d81750d0a1bdc32c8e2484fb08ec1b68a59056e16dc31e860f054209f4498812705b21c24385874d0f8218bc31885610bba175c26f8abf0b9a18ac86d859f0536155c5548405016a0f0422c471386be0db452c82b70c1e173413e8931024e0b64381870b0e1a1f04181862f0c62080c2b0855909be18ac55f46f78c1e0db452c827d0b6e099c5cb8b9503ca47ac2bdc48f158d09f61a68930824b026c0ba830f14b21a141bf8a1106ce0a9c2e08e1f04fa2b3430f84a10566033c07780f701e603a46108e6718e6020c6d68e6b03824a0478b8fcd19be4de436d812503950db6307862106b64c5c54d8931158e169c6b5848f08122b3483e91bd074e158431787bd0f6e1d247be875d084240240c984b0852f026c4d8817581361a0c2bd817506da1bdc54483410572183c31d830f06c2471c1c782a10e2629242e8823b06f60a5c3408b99040618a498d848d16811c4e1a091c706c20e441c780df0572183c3d3922b0e36049409387070e221e140e58fe9060a18bc31890f30dc11bde2bd93d90d06026c2bd817506da0d8437b89fd06824f3c38d8fa7278a123c52046f7857a4ca40bb834312390db652b93d90c1e2b3c50793c30b820d9c2e4862706da158431787c10d260e3c1a6892e86db283c1b382b70ab2080c7f287130e1e161c9c18ac484fb168c2b1923d268d05d60ba93d683d71be43c9827d231217820bad3d90d060db40ba83610c1e0af40f588d911aa292411983230e363c4c38887850e4a0c0c1828631071e0e441088103029e137c27082a5063b404c91341eb857a) (q (ReplayFast.packedGroup 6 0x404c09d50eb86f649d2839c34302e609f631d8361057a09f25bfd07316fd2fbe04c85d88f7f067c5f744af895e1d8c3df8630a1cb0d6490850c7a11a43da85fc359062141ce8398630a15b18c48f287b4a14717242ab50698b6e431a7f4c2a727553f7e1fd83be9f7b18a47784f9d8c3e16bc2a54f8f854e17042f14f4f807600e42a54ef18ba2492a56bc18d15ad3a6e1878e5e9103137c46a888109591c2e38587d29cf30d3c1a8891e9cd7138427192ce9ccf037c3e0862f0c623f5c1f7821909c60c240e580411f39395e7a390668c9b0d1431a8361057a19323e2c2bd0c2a1f126edc5870bda0c8a3e2c48d0f89374e10493709acf0d9c47c4ba38a660ec25ccc193180d27de1d692f6910315841d385428dff0fb423b46f188fe3e3a19cc24506ea0ce20bdc2c30f75045e0b693d08137026c32186850136045c378836111020d1430a89f70c921f4c34987c71e261f343c28711068a185415e817b0c5e2dfc18283030f8218c41c8838f02de054409d821303920ab437f86c693ef08cc1a28615269a1922440c615068a123c899487d8b8e1e5a378c11706c21bc23c1c62d0946472a378c09b022e18541a285a50c8e1f3438887850f8e3c4c3e986930851121e7898771091e05cc4084429857a2dfc7d3862f08521f041c8830502ee0c0c11b856d02de071c09d848704091a66024804b0abd15be2ce8268890f1bc43634429857a0d845bf87c107220e3c18282ab1fad05ee3e38f130f9a1e1438882bd16fe3e9c3e08631060a08e4271817a822f10a404d81171586185449683510c921f4c34987cd0f0a123c3e0863109c2138c8cc8abb0c521e14317856106a221f4440863506be19dc1c783910432037c34c8f9b0f061b1c2b787110a521eac1608559244e42fa211cdad0f9a192208bd19906f210a41bb898706f219dc1af809b17321f1c3e987710d26045c1c7834f06a22e8c24389b8822f026c33b83790c2a2e643e687850c62137431785610f821c4433a835f084626e408b899b27963f9208bc2a10b7208fc711835504d602bc0c18117021e135c4ee4487869e0d444fb442385460a9404d861517321f343c2863109c613843e087d30d261f1c3b887110f9e1d241af8643083216b46b3839109f2121c23784231cce39ac2049009245a107a6d6c2b71ac9359e1bc8b990f8e1dc41a783511747266c711816d201225a25ccc3790c2a19241a888f093ef25a448d8503891e140a447c6231f7915960b68e228a07388c0b684f3080a3d8a214c4290136140c2b2861513ee1f049a2862f0ac2223c3e68711270a17246d6488f8b4a223a4fbc5a50f6e1a3c447c64b06a224a22b2d3850c2a223c4fb87cd0fa61c1c38887850d261f049a2862f0c6215842718e9b071e0aac2b28e791f1a43141aa862914f127de2d28e9b0c95223e11f85a504e24dac15385c117324cc42b0888f0f9e1f343e987930f0a1a4c2f18631071e0e4c23784dd067e0d440e2851f122e4c344b3488f847e16e4325833f0b92189c2ac8f6322ca374c99591dd04cd1dfe2d985468a0710a4281809b0b4a185444787c1268a18bc2b086450f9a1c443bf8a91152a18a42e491990ab246f41af82031fca293a3bfd385013618542d286450f9a1c4431785610f824d143188ba313ee1f4c34987cf0e92138c2b6856b0c861dfc1a8838f055617742118e6b2332376c1bd835d108346f44d5477f813618542d286450f9a1c4431785610f824d143188ba30fa61a4c3e7874909c615b42b5877f1081159615b856505ad1dfe04d86150b4a19143e687110ac22e8c4fb85d10fa61a4c3af87cf0f261d24313855904060c0c18485ef007e296c3bf83931de24b3a3bfc2ab0bba0e343bf85051acd36b655b8ac10c5215648de82031fca29525d1c7d30d262e8a447c5a50c2a41a43db484187220e3c15585dd08460afc98991a4857f0c1418482bf0082487410245038852395c04d85a50c2a19143e687d30e221e1434987c10c5e18c42b5856d09c63a6c2818841270a0e3c15585dd1cd6399a420c88f266e2102281c09b1d3618542d286450fa61a4c2818dac9de311d406c85e30b02107a74dc33f06a23e342454e7993f646f451e45038ac2026c30a85a50c8a1f3438887cf0e920aac2ee84230a060d4473393851cd71dfc2824e679bb60d541878e830a1e39e2281d3850136185432287cf0e92108c15087cd0e221dfc7338503080e4bdc20f84a9013e39ac1aa830f09163e441bb922f19bd39ae11f8f8d04ca09ac8b2858f27b5399e6b3838d1bb60d54187848b06ee39aa6edce9b0a1e3a4a6b3cd670a26143c6ed4d679db6146c6f14423806600b4211477f8f021dfc6b38f9a9caf026c30a8b990ada15ac2b083670b820a9c2d286450f9e1f343e987930ebe1c443c286930bc618c41c7839301c2138c1a885c90c4e156410183030bde185452d81cb0dbe1a6c6b3d31300820c225ccd1ef25951a9604280d9031e1a92571c5b10a852b5e07f8153241d296e0178033096110a652d809b0c2a169432287cd0f0a123c31787c10c6215842b584e315ae2e642dc86150b4a19143e687850c5e15843e093450fa61a4c388848f0c7e190c5d189f70ba208ec6b391bd23220d745718429085a150c13585f30d020a142ac4d679ace46624fbca07141618a42e48559233246f44fb4ba3854e) (ReplayFast.packedGroup 6 0x274c4558a2d115213f40638b1b0c560f5c86d855f08ce11b420082210412120c20a807f09d23c3a082c3ef1fb1030e1b780031ec23d7c2e18af68007030c3ec871900060dbc2db81050c12183430786110cce198c3b793170a1e29744aa87671641297683e8f4b237a07fc1fe83430b32254c7978f7f12851dbe489876714dd04163f086930fb21c643ed87850e220dbc15e81050c5e18c418283030f8215841f782130ede46f452e83430ece42441c78391085205bc18ec0df063929763ed8711060a04e43c2863109ba1f043ec8f7d14ba14a49a2938312d129764b3895f1ff213541eb89488edf0af41b787db0e220c1409c81050f0a18c426e862f0ac21f0491280c30b6e1f647be80030ede1f6c388836f057a0c0c10187850c5e15843e092250fb21c6491683430ece3c649f5476f8c3e150c98b92b109aa297448a41058fb21c643ed878506de18bc2b08105237a1dbc3b38955268a255a3b7cb21268a2c8a082c7db0f0a18c431783ef057a0dbc38883050fb21c643b790910be2041425b8fd88edf0d0c1a089128a730d0416b40c38186126e1a2876e81874ff4061860d0c1e2caa061c7db0f0a1c441b782bd06064ff49f287e10d260d0c1c8838f01be084418287d90e324244081935f01861d9c9fc82cf06161f74355863b0c5e18c43d5856107de12dc24d84a30a714f964b8860d27c94ff69fc87db0f0a000c8de8f4b0ac20d0c317860f12b11d9e1a18766a7cb4d144ba4f4b8fc21a4c3ec871906de3d2c9f2838ea7f708f410553f9800619a418793f70d0a39929fbc3430682247286ac7191efa43528f0c5bd0bbd44de3db87b50d1e3bb489b4fd982a23f62185c041007e0c2a8e9d1bd23c2474a976c19b1945435686a84f483b3076497653f38c2218ba8fcc60d23f14f6e3c2914aa63f18f49ed522d92361e0c48c5019a03219c28fad3f309fe48b2867c41508d141fe2db90ce8533174c14c46f38ba643220eac1d50de521867d687e10e3e1a4424a84fd0ce2160427a40038006218419f836f0ede2cbc7b087d90e3242444ac81731649359683f812c8edf182c9f8400386b6000c3088861067e0dbc53989131ec21f6438c909102e629ba3b3c17321210a66063829880070dbc15e833f26ca1c941c7839101be452c38883030f0a18c418281510be212dc01f862f04260fbc78c886109ca1a743b780030de5126e272869d0ece001424d48cb89ba416a379c6f30409218619f836f057a183c9fb93650be2452c6b287890e4a1ed43888391071e18c43178305029e037c27084a30ac214e615e836f22961c44182803f0606084498f8f1927e214e434587010dda16f48fa8237040914e601888610a7246f4465431d807e053c45f831ca7ef183c19f836f057a4d942f88f19229635943da848f091a1c4431783030ac2080c1ad93eb93f64fac53c4a698b8629a29facf6112d2252c9f9c5c309fe19c252eca790e1a2972835c60f057a41aa9f3c5c527cd4fc615e92f786de4bda9f7ccf5199606440ce8cb322b62fa29f6c23b05314fae31585cd0ab14fa60cb8c0ca7cf170c51153e5845e0a848e943b58b623dec1da8028a0a708fc82953e38c56135a1dac3b508812206307888086371a3c83c831b0c9115de2478576a7b7174c83450ab8b9a42aa6e9c62b1ba54ece7a29066a0d7049c1a382d88aef4ecc2bb857d20d51d2e30783ad0e954f362b0820327994f5e2d28644a3b30b0c17e810923b1426e294909b20cd112601d803508913e1687e87cc9ba7150c9588f849acb0dbc15e863b1ac91e0e3c18f608487090c6e953cf8e321a3c86683228f8b0d2c3e253cb82ba051a99cc5bd2671472e11d91d28e97158c3a591caa78b2e9c8f253c386ae3cec2c991daa76718d43d487ab0fb21f3489b479b8f363c446a8530d8b7a354204cc099031119ae31c866b0fb64c343ec538f9dfe3d82440c48d1101452604692b29e330dc42e28233229121f62b1860f23a11e0e2b185290c6e183c3ee87db0d561e143c187aa8f2b171c20387948b17102c43e4585891e049c30782b902e60d1c9c784f30b16161478c8328a763031c0e053ab8b3209aa89bd1370c894ea61da83a4a3ef3bb478991f6a0ab436c82a905aa0f33df4347907927214e9e3e890a0a71f0ae430790fd0ee94de63148606a6e33c1c7ee536785c6181a81dc3d70c56172c81d534d9b5a1f327bccf7917e13ff67b08ffd0ea9399e15e83610c1e45dc38787270f6e399a9a5c3bf268f346477184a91d8d4cb67888ff989fe3fe2990cd95031a3462986c7ab216b3df485a45f18c6e17c297bd31f269547ae24691eaa29b183c8a651eba3d645de31d871922ed4a062e28f5ea49716f4996523d86a21922916cf111e3548961b2863705720d046b2c0c31aca452e38d914a8be3030c2f887ab1f5a452e3ed91f68187161c8a5409d8186027290ec1c1037a024c06651078b8a0dac1a891071ebd483e74c8e8f095233d2905c08301a202a28f9c63f0ba23e4a8f5c7b70f813d9e1538f66a30701dc8c151e7895239ca8eecde71a32066462244298c1e0d8421451c786f219f28d2c30f1d0d462611f833c895f123426f84aea1ef0d4426f90f6a2ef376c3d4514d891e193289cc62909b144ce1fc83be9ccf0e44733838ea1ef19248148630895f183c09384aea0e7183c2479072a027))))) (q (q (q (ReplayFast.packedGroup 6 0x3d7a47ec2a30f8e3bb447e90518b863d6a47ec6231609234e1518b3d0c46234c55187b911f9234e59e862320a2234c84e87cd1b5a43343789142a13b137c304909ca0a32cf431186090bee42e482d90db219a13742b08ec91b590a8e1518a47813641721fbc3f7044e15ca47ec04f1581234e0278ab891a3172c47e42a38c46428c8ce835f11a2234c59e860923d60dd45238973247a0d443e687d30f0a1a4c3178631071e138427182a7054a0a8c82851eb8c4627ba8e8d0091e8e36b28cec62323390c6e7af831b0fb146769b490a2a2ef4d741c84aa3809e2a8a8a1c04f13552cf631186211656450c311862113da2cf4522914d86ea4da259ec6230c4245345ab866d0fb61e14595860922ee4e6c59e51778c4618848a68b570cda1f6c3c289ed0c1217dc2f9863109ba135c9b481b51c4545363108623165617cc334809b229a2b2c8e389eca29b1884311804f1655450e0278acaa19b013c54a50c3a3a23e5a851c04f159942365978563165541d63e7905f8f264b2a7a4c66901353cae02789289e433d947c74e79830a3652200c401254d397620490349cb3125427d905e9bab13ec7a44d658816170c81a4ba986a2413a3d4c2b70c3a1ea25cbcfab16df0d448854b65893e06225a9c6831fe11db6107876c919f020c05b48af88324ac2433ce4b19b612a472048659baa37842548cca8c8b18443838785228e4e5c9f9417587de16b432287d30d261f1c3b887cf0e920e441c781c70392086434e84951e4213cc8a181748ee705847954759871639ba2bdc15501fe359204ec2450139108e0828759084615ec1ac8a588d0f2c6c1d68b528af7108c3ac833f061e04141ac82b70c1e24c487a870301362ea45d3857b0d3d11e631c848f115e1a7c9198137026a48bc5b78b7700e600740c780b316b9108e3ac833f0c1e026c2118479056e1a1c46789788d0f12cc31a877288f3183c54690f7123d108e3ac835d01360cfc307830f08462a34432886714fe247c31a8ba7247a3a1c3e687c70fa61e143b886930c5e18c427084e3150a13e4247869f056a11e467492331e2e04dc09a922f133e01cc00e8bcd0f7606ec23f80cc88f310642548e73087610bc6148e7b0332064c06e839527a2177410c847888471a1c15b875901360cfc307830f0c72123c2118979172e4f1438144238c72183c5d38422915f123c31c8127172e2d94846468781361d6419f830f0c1e2d444b68687247a2e9c9a647598eb2026c1878e65115e0d3c1a68978915f1d6473c8a8c8eb304143ac8a59115e08fc2db841901361c5c8868a8702da1e3c2d581e5214a2a125cbc34d21e91d6615b88af0832183c187809b0e2e1d641a68127172e2e5487a8cdd0e0644449198137026a48bc8f28e5d1b5601ec039801d1ade128c0c783bf0166308a3acc2b7020a026c4b687170c1e24c44b98529091e18e43ac869117fb40240b6910c915f22bc5fe8940915f0c3c4578a6117fb026c7b548af8c1e0d3415b81271cbe2e5c66e8b9521ea44449198137026a48bc3818e5d1b5601cc0a5801d1ade479435284a3115e4adc72c4b7f82da14d2457cc1f03222ff238dc24520e909f624a84fb1e3504763158bee820b013c001895b115e2ccc8518a77223e2c9c082834302e6125413e410586860d8415e804f0ece05cc38d8b7f0e0e1c443c2811d060a04149f948af8686000c02788b3115e0d8415e860b1f4e411438787270f6e0c141818391071e18bc0a7821103920fbc34e84b70c99428e3108003009e256c1a18361057a0d6c2db931716622c9c0bb817314624dec11d81ff16593c8627d8f208d7703f435d50918ac24fca7d3c3451f4d41ce25b8304a0d3125432650458c1618c43db8fa78e321a3c8668fa6a0530d149a290291ff53e961f48ba2882f066420b4f7586d64db27a7c0d725e53d2e06b9310827b019409e4efd8c32430a733c6290cf936b630a8fb0979318f48344b1b8c323bf2574c5a515d129be1ac8fa494bb01148ce48c79bd601fc0228466918b19047ba48c38c2e4bc2064c213019122fe03a85729157054c35d477d824e48aa2c3c62721450ca63ba877b0f563eb42c383288ee7137c246860f0f821edc3d48ba7179205ac9cc8312864301ec1904761a2ca4e7a282c761084112462d78f4e8853031c78a432180e6122211bc5a5208d05c61d38561202105be1198322809f000c04d905d009d030e2d38772809f013c1b0860f00060af40618b51169e0d1432493cf0f8e1c3c39387b71e2610a2061c04f000645348398978809f000c04d905d057a0d84001804f01360c84061860f0c76231c5a788c5063a0b3c9e9830f174e36b4744871b12da1414191906b02de05c43be82370e061a24248869e86430d0418e404f800641cc04d804f20ba0c82027c48f20e60d8430782bd009d0c8604d834106411dbe1a290450c91124e1a1834512f10c8683f891e863b41fc54240c38c1e47aa027d17704fa1c3c39387b71cce0c141c887c1009e3f5a001c0c30ede183c1b780031ebe15f43378f61057a0c74839938309fa1edc317856121b6258218ec0c30c1e0dbc0018f61057a22fc461896906860c848a593650be21c443c287250926123418283030c620e4410884e106391dbe061836f00063d7c2e18f61160e41cc9fa40c386de000c7af85bb0cda19bc7b080c31646) (ReplayFast.packedGroup 6 0x188459982ef054618241a88ba91ff507a62df8544822f045c0ba862103d227d2179c58f08c907a617982a283af08540eb81e8822f0a8c08b82f385de138a08bc1750c4217d4151862102ea2d642d182ef05e61e847f48a4d022e35ac57842f385de0f3a08bc62102ea0bbc30485f916a218bc3db8f7d0de21eec08b8b1485df0a8c2b181750ad2140c5778b310ac20bcc5a190db05de2c4a220c59d0881140e151856302ea2cc43f682a30ac605d45988b4f112e140c1518e570ad1225e2b482a30ac605d459885a90c6a14a483387cf0f8e1dc42e585cd1626292c9e88a3d02da388c56848758bee17cc274813f09ad1fb60278ad08beb013c569456982ea1884151856316b110e60d48fd285df0a8c2d490670f9e1d244fb846f075a05d4310809b0832188c2fb84f91d8e4edc1de83bf200214720bac1750546188430482ef13ce304c4f242f389be0bca177c1750546188417785c506e648ac7ba89f085df0bbc27e84ff02ea188421c89c913be2b544c4443986d20a8c304935305de13fc0ba89c70546182489b935305de13f40ba89db13b90c261a28365209d0bce1d68dad209a41c2175d0d323f105d6001817506121884151860906d24d4c5a641758612226c177862109fe13f43f6817505d6428c50a42eb85de13f427f86230c4217e42fb85f526de1eec122837505d60bcc0be817f0ad21bc44518b01114217348e4802922463dec1b483a50b3e10e4734456986ea091456c8ae51eae4ccc86d905b043a43620bac89b06121fb417784ff0c4210640ba8875144505d644b8175091e15a415148978832226c18487ed05de13f43108a3910eb4dbc1ba88968fdb05d417784fd09fe123c1518621141e2a9c55e86f1153215a630485f721b6416c2b084dd0fd9155e519850114390c2644d8af306120a8c0ba90670f8e1dc41b4922b0b0215949c844e3a0ce1f341e7c785079d0c2615190670f9a1e1417784fd09fe0c2450189db140d0c2615190670f9a1e1418483cf8c1218ba184c5f30b9a1a64151817520ce1f34304848f0ebe296c3e387710f0a1c4431b909b05de13f427f85f70ac2159c2b485570ab20da431882c1079e080c103922b09ba138c1848581027200fc09d939109ae1b1c0b68a9f10ea3e6c06380cf0376073403f4af382ea18245798f010f9a1f1c3c28eed06d218bc7af87c10ac2170c55b90db15413c0691e892895e718241518af31827158c8338ba9a27e1f323c6c7550f1a36b244bc369112d2bce44d8af326de28fa579ca3f05d618841ba866906d21a14737489b8546226c57982ef09fa13fc1518f750cda1f6c3c286211622276c5a04af38c420a8c7ba8b4c8a8b158c2a24175854642f40ba8af306a2226c47f4af395e605d415190bd05de3fec3e687c70f0a3bb43368a2909fa276c5134af382ea0a8c85e85a905de18248f58a1911374ecc3364175913642f40ba8369054616a430489bf0b862ea4474489b82ea0bbc44d8ad58ba6188c2fb85f320b60f5c86d84e7207a157a44dc9cf09fa27320bac369000605d485e82ef0c12226c55684fd155644dc4ed489b9e0218849b78375112f0bac6094175854642f42d48f0105de18241b4800326a6467456a889711362a74579936f081244dc19f89430c5e05d4318519d8b8613fc8278aad067e4dba85ec621054618248ce4f0185de0a8c31090bd164a13fc57c89d50de23c0451750bda17a0da491685bd13a547ae2e184ff14520dac827835112a542f630482a30b5242f48f59055245a0d7c1b59369140948b6151922ba7663d7a8f5c34506ca415482750bd80061bc417790bd06ea2ab427f8a9ca17b1bc41b482a30c124d4c57b82a30b520bbc30485c309fe413c1a891ea85df0bbc15185a90c1242f28f5d36912510bbe30491eb2402137433486230c4217dc2f9922b09a648543428e8905de346a915c2a30c120da48f5920109be4d4c3108b40a3d7188c3108609211a430c59751c380062b1282bc77120ad46761b49353165d42f61b490bca287000c55350cd80062b3a851ca23217228e284ec3d308c941562de85c514593c067ba8b2e9c5b3e5c88a91f89c1b0da47804c7f9c5a31fc13a8e0c9e4306148ad823f04d52cf6077915a947b08cc2c544b1891e0eb42584a2b8bee17cc26d4a1f86d24ce2482c7c71dda3eaa47ec5bd0ce1234e04d86789197045c711431b9e423ec2151cb3d0c4618242f982a3063628ac1b388cb165a234c55782bd1f4e1c3c3db8303279a18ba469c2a30c46232c596936906f22742465c2a30c460c6c5158b3d0c12441c4aa431b8c460a8c4e882a30c4617cc18d8ef116590c6e001914d155d0a8e18d87c71dda1f343c288cb05462cf431188d320c21ee427e88fd13b619b451a48d386361f1c77688cb0546188c46948fd8cda287a469c66d14790c6e46582a3167a188c30488d311fa48f4495890512ce17141b8831b0aed23f62dc8b3d0c4618242fa823f1e6248f44a487b912cd234e6d6923d1275232e59e862311a6091446588fd06ea182491e88ee91fb2cf430485f92385232e3118b3d0546234c3e687850f8e1dc477688fd1196276c304939b1669276e30485f720a9271626e86309197418427e909d0c1217e42fb87bb0c62232c4ed48fd8c462cf415188d30f8e3bb43b885f911fa1ee44e287bb213b05b41b493910b02)) (q (ReplayFast.packedGroup 6 0x13c6b592f110fd22b62488011114a18341b493531151129e2548ec4862722b430780110c6e01b401b8035007601bc6108ca910c60c4c6618c2317ba2d7425384a92159330e4568c21195201bc036831310c600dc01d8cdf198600dc01d8b9f083639dc28a8e8699bf22b46108ca900de01b4189886319be106c01b8fe119c6143c6744cdf806e00ec661cfe119c132a61618568980b0da41c74bdf998630140c98d549733169432548898a1619e2413c34527ed20766628b991aad004697b8011111107565ef8cbb031e32a2008d2f703aa0044007818883ab4bdc0ea881d232a209a40ed195009e20720ead2f701360752610c04f11091af6027820f90f2124444241d583aa0dec41341d590e209c40368037006a00e403782bd06c20c546108df119be35c473688ad068a41143058fa702aa1c3c8ae83030d7a083c0ea4e6d80de01c424888a9114a15cc2b18e6ca5ef2f6c8ab52f186b24bc2979c7b5094e1a7a8abc8b125e6108a444c8b1009e2222467c08301a2455c46752f38ad204141618888a5ab0d9496a44918c3e1242978c23b0b6e494a96ac3451ebe3d1486852cb809201142ce8597053d4b0e416850110454a9e41184ff105d3e967cf907c801714cc0058fa49d7f05f416587ba9d77035c96b47b9a222045c94547a98c7a19041ae42a3822e243430487a9125e0d3c49290d10f9a1e14317856105461ea44978ebf124e249486d89230f7224a23d4c2a3022e2434304861f124a24ac3d48ebb0c5d1ea629489290f6e18dc24787a89d7f0a8c31b8117121a182475f892f0c3e2494495848d09be14a48564ebf8546045c321835d121a0d3c3348685061e3992151c9310be60a8c4924ebb8ac624b275cceb91d7e114475d4eb988aa114c75c52a18106455c95052a5866a062294bd2c30f4949be1cc83c2a45b03fc7a04f9b87be3e6a915c3e31f3540ae074902aa3d7063c95651d3845a3e7a7dfc3eb08ee3efc27251d182063f628e4c0030fe11aee0a686ba8e9f03b40b481d0817311dc05c874ea33b056c9525157a2ae02928a5c083014940ae144902aa27f03b489ec1670e0944260b3938a82bb057492150f58082084c34b50eb8362074286ac0e725dd434e196835c86db0db447a50c7831a21ba2fac5f5166543060828930a147041455a4fb985d2488a7c2c68f1ff53b6e0ad81d09117055434e4887963e2bec27d8b2690eb045c43a831691070ffc7dc486190c21f6243dc5a51f0121de305910690e70ff4797486f9f0a191a434c5f30bee406a3a5c8730e9621bc44588768e97221c025804509ba119c85e85150a12220c434902f0e9621ea445d09b11163b4699687ae910f012c0228887214642f4437887310ee1ee484d888a99333b6c64c84511da142f623f8466a147221c025804510d2426c44590a310de119c28a85091dd20114025886f08ce145c2848515008e21dc27e8c9b1a92379c8a291d110e5428e441886900c601a42268471091242f48518edea17b146440f938d06be182c99c50a380960114766cc9508aa3b3264ecedf1daa114464e509b8b92189c34c5071881640d25d4c3f507fe11921c3c60b0b4a16f45d49071070e4d02838c60b26752ea62d2860b1752192a836c3531145413601c9296a0970fd48b084cb004a0f6281ec3691fc940c62118b30a05316cc0fc933ea037011c02584daa02b185c87a870b24793f4e80a8fdc9f2b16e47d04d4b897212f46a54f67871a0e2c7464f0180964b52224c59d0b26112277cc5b70ccd395e0da918698570c3c7374af38c72123c30e90c695df0d647b54ae58b6e0d647ca4ad982da1e6a56ac68f214121867be884a8b070664615432b89fa125443090d506561f642c1867094971f1c3b883aa947b12549374a158e0e452a509c48f209527de20a80c508d9276e1b78f609147169432348a18b56184c323466f8d221f7c33742c98abe15641d09348848f0b24123833c9137045c17e82f9044a422244bc49509fa3be2425c40b26490b6e30e812705b5211e09a922f22111fb62d690308edb0d9c998476186aa388c16190c119aa406a311c79323a513c683684f08c4317bc2f3834525ed17860de80930381124e249893106a22b4a2b4c11700de00e401b806d270115162af83f70ab1086e10d937e838f189c2e485870ec215620bac561216d045e08b905d038e05d404d4503809e26a2239c04f159d0bbe0278abc855301043b642a38b92234a0ebc3452089071e17781c70a062ab20e3c545054616a417786090ad20d1432587cd0f0a4d1408b81c70be63bc44e941c78c42151415182ef059e18240e38a050b8e2ac42b18f66838f16a431a8529068a192c3e78a3d145a14a431a85a9068a192c3e78a3d1096211c3e886d70f261aac20585630b7e07a49b085e10bbe1e5c50981e505420aac15481d708e608bc2dc82690dce027c34b88ff038e44f2310c54505de045c15185f30a06269454e90eb140a4dac55845038a8a045c15186090be6140c778902913a5140e2d4934f145a0d14281864a8ad3304c55845458c42151451782a30c461824597908d0b460f3a2a2c6210be6045c77889d489eb17bc27a4503a74a1f32177c2ef022e274c271c37926d10bbe15186090b46158c17783cfa3de3fa2177c2ef022e18842f990c5145d0bbe151856309c5045e08b817512b6) (ReplayFast.packedGroup 6 0xe5c1db4181821e06d40c04491818e174c1ba902c8853003c2e9862b07ae157c21489f704123e2c806814109b5111628089d8869303648f543178a0238b2181c7850e224fcc9f08302861b03d497742d384ee09d470842a598da318c1398c8484f333d40cc8c30841f0084012818883b71d646dc407182a239f2037c117058e0bf2036c151027501ae38f8fad0d221f4c27985790c9500ee2db826504d6076c1004039871a31c413a8e02806f316c6cd82751b3d00d63b38721075500ae1ec92e50a9a11a2009c0d708a202f2008cff71f523bd2007c0110056004c007884e802700dc008802b107e0af401a8013068a16a430990470fde1f9a007c00f007641f2015c367007200dc01d800f20fa21e4009935b067e3fec3e986930f9a1e1438887c70c2614a43f18635005615a415a8305060618bc318869f071e054410883ef096e0b4c152869c8073004c007834506c6182c2b482b5264e05ba01bcca9001d004e007803b20fa01bc0388573041e01bc0088013041616c49ee88dc801f00dc2b0800f100a16c401c803b00d601b444885490a8e22342f9858f11a501b6007806b1126158c01bc00f006e01ac4494037806e003c3bf820f00da2254035c01100d601bc159820f10b61fa2036d075230100de008800f09221dfc107885510a2211442186170b7e216c1ae8444801f00dc248800f0b62026c44c4037a0ba2012007c8050022003c42884710b7e083c42a85ad0efe004c03780370f9e1e4c2ef85610d7900de2d6917e801f003c01ac35f23322012007c317006e083c46b85ad100a1dfc01a803b069221fc007845310620de461b841b1d4d003e007806b00221244066806d100a0de4418406d806a00ec641841b17a100de035807109221064244800f00220334036806f006e0c3463a4037862e083c46b85ad0efe185c31a806b00e2124420c8489106200dc13b827910121e543e38fb090130044035806f05662e2a01bc20f11ae16b403580710922106424488050efe00dc01a834910fe0de44068c331d5a33dc0cc8eab0a26372218bc06b00e2124420c848908e20044035806f062e0acc1538e20862f01b4037831689231244402c5b122ad12463bf8491100a083c008801300de0a9c42a91810f9a1e14105909127b91246418919906f2124443f48058efe083c008806d00d601bc159880510aa235c404830d06ce387c1bc9329110920261078835100b1dfc1a786170c6a0044035806f056611340368317101221445c288c106ce0e3c4028729092a435a404c77f069e46043e98693071e0d7c9df477f841e004401c803b10c620f442f85a50b820a9c305936b268221742b0877e8fd30d7489a477d892a13ca35ec20b27b91a1e2db86608923013c45444499d72322c646844f1911083e2488687114a124434388bd1012112444884910022213c321806b007201bc1598f711512083a343c491002201b4035806f00e21af43f485730d0e112442146878022214442688490ac6168c01b803b0a6a1a1c1d681931a0d11262db801100d600d401c806f09ee112442c46bd802201ac03782b30c1a1af4153877c8b1b18e42c6477d807220345ee8f7110be21fc3be88a88d7b1af424885b100de01c42b9889d20ba236a44ec5631ca91af62d88683013622c22d8c89d0b621af45ee88b48d7b0044035806f0566227401c8f708b630044035806f0566227435e85b100723dd44648f71041d232635e8f75113a12449948bdd10b922d635e887f10be215c1a3880c913b16c446b86bd054e2272456c1931ad922762d888d70d7a22744668373238922762d888d70d7a00e401d85b30a96151c3048561267921c608b8f0a90af0ae478c47ef82e6213235ec01110a20044035806f056600442d88855109a16f4036806b006a00e403780710b6e3dc43f48269107e08bc99144458b72169401a80390076099499582a1088a11bc97a93d68b6321c43f785b10d7a004442b883f06de4ce22d8c6090c2a184c2d888a490e31fbc42dc01100d600d401c806f0b7208fc42cc2b304d11fbe3f7885786d6182c99c86bc8fdf1af4008884310ae212235ec8a90d7a1fba402c0110026227481d88b48fdf1fbc42d834f056e405440247ef86d21854008806d00d601bc0388577056e20f488387ea8d7b185400886bd195220fc88387ee8d7b185435d45b1807200ec2d8854a8d770d149f844a39dda1c0a189c03f0d750b4e0368037007601bc25284a3062a3382008c6bd00220c4c321866900da00ec037868510b20b4c2dc85b3112623241d683151ce50b4e42c80110cd20c4c321868504761af43058637006a00e4134925305420cfc16988c91ff61f4c3498c0485a701b401b8039007601bc2a3907d0ac20c5c42f8ce90c5e2e9c7398df505a64bca42cc23b00220c4c30585bd0b4a2164929833f06d2413a42cc3130c1616e42d98c130d7a0044189889110af24146d646bd8626004401c803b11520e1c2b085630efe2292189c8ad25e222b424883131842215c35e806f00da0c5c01b807110f221c443f85730fde158c0938ce690af124400880350072217442c823b0b7209a4978885f05422d7442b4c21915a2f761ad935a96bb0d948e248ad802200d411d8313112a16e401c826911ae16f41509207067e45ea35ec00300210c4e18988ad16ba4bc435e4b5d915a))) (q (q (ReplayFast.packedGroup 6 0x317462c4c9f82a6327a697ccd9245a35a262ec0e318b932de65b85dd199134962378d2f0bba3492695c3a107b1151e2a38fcd01750c4e6e783131a5534ce02180411a65313e020803d189d3a166f982171d093a9e024821d00fd0a7e1228377053d39b60aa8e80992b03740688c948317024c0db818a9a4f054c0a68d2698c701146314da39ada30741a48e4098d7034406e8c6a983331bc93e8e4297f72fec06c80e118312fee5fd80dd1b4538b64468f149b4f1a1433a81bc9a4b368c6d38d2507da0c4a64fc14f193d387e02280e500fd31668988c5918d53846111822905f53826732838d1b71317606a8c5c9c07426c03f4dfd80960fc403f4df1820648c26f5c63f028e19d40884dcb9de203326e4c043245534be66483131a5d370e3d2910322d136ee0828ac6907f114493e91b1107d315e020803d18ad084e109821904223822109cdfd042638a26cfce0b042238aa6cdc28521d911ae0af88c6879312f4938846b0791092612480288f5b07540ce87ac9b2f0c140a8863097ff182c1a78ec90c952f5e0ca819717ad07565ff81d49b17063c0c68be88e3f115438f4d6b87be113c38f4c91993a114c2278c90915b22b460e4d67842a4262683c00312ed33de02789428b8f0e3472d42e38586171c49782e3126222f6341907e85c70b0c49685c7125e341c2fc8f610fb61e143ca892b0b5e249430787c10c5e249c2b08f5d1ba60b8c98b45c78586171c4988d07056a24942bb89288c07182c31745c785861fc42e38923117a173c496860311f217046b346038c16180c8da823b124233347d8892b0f9a1e143ca45c78b8e0b0c49685bf1ace23e41bd88e28b8f0b0c2ff8cf711f249d4491892d0b8e359e2d282a70c164dac9a09359125533de2ff8ef119ed341e1b08d6705860d8468385ff06d23bc44984d5587363ce2683c36119ef0b0c4714ceb82e21f72673c37903ae28120b8c5a70f261d2420e81710bbd338e30e90e699c322147b14cdf8b9e3e1a200c16701ea1002666c5b30b3d330e08b9366997b17345e44ca9821243fa007c045001d32361ef9298991705540ab8cb89913114493e91b10789321621d915a9907045c83b457586a2415c3e38574865705cc1954c7589fa2fc2638cdcb19f206346c048c582e626b21b6c36d136102fe05f88c498c703a403f4a698b7a29a2335c2b70cd5316e024822100fd120e0cf819d198d1206241848100fd11b62c8858f008a012c2364c018c32187454346fb89fa13fc4a245838b0630046dd819f1979160e2c1819b0df530de1b988f8985f30bc67981991b8530ce2ff8334984735b46c585dd1b2d30862c9858f1f75306e946928f0311305615b8a5888f31c0c18784789827045c161835725d52f861a6917a8b07160c675432784660dc419349dba5d2276a5eec19b18191bf6165817d066d1bee65e819d17c11ba6113822d05f502de1b28f5f1dfe43ba003c0d50dfa1bec3748fcd0f16001c05b4bd984764fea5e8c229044a09925c5c431076d093e078824f170b023c96c4b5d81ba4af23cec3691dde38322c0c79d03d115f62c0857d20812a262c88597085a023c95945758c9615d47cc42978ce60a5a52dc3792115284e0de9141037527de11182f6864b17bc19247e383ca1f8a4ecc17311b907ae11983450b820a9c2d281eb0e3a1f3c0b785e9114523ee1b1834511ad23761a28c151f5a01ac3e985e70c91236e78392a291af16941538fef0c950e9620783a491a700b40188033005e333c5ec843b1999232627d8f988f870d141b28f5f0fb21c6434786490bd21f0a18dc471063505de1b181768a0b00b401984090b4e141446448d186d247d2466c1cd039e01fa464c48f14b5220e3258f4704f9003e0078882918f003c78048c5801e231a1dac00f0769230e007912283f7003c0fd4485801e1212460c00f1f8522f600792f8916b003c9804673801e19ca458c00f243d22a60079100914b003c787489d801e42ea44cc00f22392256007900c9127003c4624891801e3dca3d1c00f0f4522360078f8a910b003c7bd487f801e3cb243cc00f1e65218e0078dea8f97003c3e54029801e00a203fc00f00fd217e60d8e45083638f242ed3f30fd21ed242dc63f26f1216692f86628b5b003c1ff8fae863716b418d472180861c8242ac6391425002e10b800a855300c415441e98b4607a2428c66911a5086e08b821a8e37190438d484f807a3aea164c5970591213630b906c8f4f183c3d348498cd2291a04ec17f013912c630c84b0908b185483c48438b5642923acc14d0eb11176075845c907f0f74937483d89ee4eba41ac11721090bde08b82f685fb045c17e42f9822e0be2312c1170c4920c60d49204901b184485648098c6a230a064c3e3019115de30a857683ff16cc0ff48058c56234229cc2b90a711fbe08b91d88b0b18e42c2458b8c72162a3f4c61123c91f9e30890d6824b18e409247e38c1a23ea3dcc60d26a51e5630693448eff012492d4767801e100c1158fc68eb303f4094472181c23e6a1a4c41b06911c7e0a680fd0982002491d46bd86ae48422d8c1570c6100ae007804b07b23e2c01542fb822e0bea2bcc08b2565100600784008ad313047eb43c382ca1ee2004c6b10e823f7400483c282c7058c81b4549844a0bb48ff919a8a8f00b4068868a88bb117406544b78832) (ReplayFast.packedGroup 6 0x1bd48cc91b5236e092c04d8095054e389204acce7145d01e628a850b00f209342dc818b015e049404a82c921b2189c2e4919905c60c4c29d853d22fa4b9a189c63f22d636845f742e39ea23e341bd8184859309342dc850b0a2a161c64f90490881025612686830a32062c05885b90cd20b2420184eb2332057c04a809b137e27344ea89cf0b4a182c72c42c98a2a142c12682c905c64b9c90a858685c709342dc818b0b3a2ea2164d1990cee1454285854303160934057863f059217dc2fc82e3199a4b9c11e83fb076a13ac0af811885c709342dc859d193d0b2690d842b22a90a160ca8d56849b062c28a824d24ce0a12126c07924ce062c31f82c921b2172412642c9a4ce062c2c39173253d0a1694d85cf1cc509362d98ef683f345f4234418b824a142c28a818b0b724f0422191a104da0fec8b185548317062c0b2879883170494933807903161a0c28c85150a1619a426e82f5050a026c4ac89350592093419181f917f64ac4463846b10be05ac2e38e29062509363058951049a250a164c6810bfe0c440eb8924850b01e426e8561256a436404d89590b4a2ffc8578912849b37544a941f988ce196c923858e831717441598416824b1a0c092818b04c6466433b867521a6045c758418b8a86049493385190a2a142c0c585b92342111c9e0844307f622c40fc8ec50c4e466414282c883f3110c223840f077616e48d0863f04d2458c2a081f9110a45ac33a8e06831701e409286830316100c86c9199065a093483e90d284bf026c4ea81d7134909368cc85c90c4e4ac41db855f004e49cc9de418b824a062c76293d90499062e092818b049b06141969198831704949338519049a1efc092825f05c601e431f818a849b1464092825f05c601e4933863f02be122c0c5c24d0315097e1fd825f02be13aa03cc07d00f1062e34185150c7e176c2d986250c4e466477884d922d6062c23483d88bb709a45ec93dc8a8701a403284ea8917174433b85cf24390b8e341863f0b22165c17186250c4e13645f742e38b2e16448de854321a617cc340425f8a321454092926707f63f7c95883b727463ddc32d91bd0b661a0c869820f23e64872092d2670d06146428a850b0c7e1374092825704a2098c5eb856108064ad42758627213617248cc816502be097c7988d2f1b9602541aa8f910916316433482e2891737646d285db09152f5e092825f04c609445d4c50b0c7e466433b843d1f2a327a3ccd04309d5097e092826324ce18fc05985c9011d049634181250be6045c31285b304be14f41ae823f218a3b14134425f8d06049428581170bf217cc28c851504bd0e8e1098d330d35097e31f83c306ba4624862837906be3b1412f41258c4e049203cc07909d5049628a850b024a16e48d09193088e4f042218681081e0fec2758c9f22da0b246cd826885c7026c5eb8980824b172431f86830d0234ac6f5835d024a100c275807921b24f1c83e93bb004e4ac498e41258d060d74340835f0c7e0f0c28c85150a160cfc8de8fdf05c60e8c1918bfb0ade300c5d48ca509d605ac092432386463b121d1c2cf04a609341738cc317f6300c60583a3194a072c07d86dd1f921adc0948d031a1a02ac5f242e38d060d7431f83c30a321454285833f0cd235cc1718ef104761e642cf825918063294607c09b11d11e6611d8591193d0b8e34085190a2a142c7628bfb180632948de835f0d0614642858125047305ac9cc918c824b0b3c60582fb1d0a072c15a82e30dba04947e486e704721e640528c0e9ae718fc126868306ba402c6614d2b8d020d7c34185190a1618fc18c8355218a1364695830f1b6632946b988f89d8b460c87684ea9d6318fc04c868087b3410c1ec85869a5f0944131859f011e097420783c31d620d72687c38b1cd10c8e14293dc824b2ba4191871d1f5a1f4c325896b127e25c40928958994b343c657818f17c92f5e1538d2e8f7f174433b85cf253a48723d6c5a5110507563d681d517ae1efc6524ebb86860d444d74e9d869e24ba669ccd3071a3372710c22b18c5122e1538e2084bf0c3c12f8d730915398e86780b29b5f06745fa4c079b82301c0cb8d569ae723cc99888e084bf4e4c12f85dd1ae50b4e16982a49a4b34946d74e298bba379204cd16b065a02621ecd3dd07b2009c1054de59cc60e347144da186f2060a621cc431bc935ee97380b28b8f171c6d74ced99da06346bd4d179bca3a740cd8d169a4f36842ee8dbc8b1f164484a44178b1e4eaa17ac41705ea06740cd8be4882f331420b8c0699930de40e04c439d3a06746214c9fa0861552605cc9f1a4d097e75d8cc91816064c6ad424d849a097a6f5c15f1bd534ae0b2901c812b19dc31f81bb06f6025406645558c7e4f742c38d2b0aa9111e2dc84469d77343c68b4d2fa72634ba758c8b505f5396e94e81c09c0f381c7588e5b1b5d3ac61c58e248adf16442b74eab82be4a72601ce5b1bb12fee5fd8c029a4f349c65c4bfb81be2fea601cbfb01c6036c6014e079c663ac42ee8eaa99ff0c047034593805e00cc67f44418b26110275cc0e1007e053c96b92cc9b9703940458dcb22a1396e6d285dd1bc9369e072808b22a203346d38ef086270c4c65b4c4f807e313a710d3ad17fe25ea692ce5b071a3882189cdcf1bba34941894d33807e34ca62cc0df18b132de65b8cc098bb)) (q (ReplayFast.packedGroup 6 0x2044520877b144507ae1b8864b03d6220e82e866901362aaa0f5c1eb166e05cc3058361057a1dba0f5d3d90b4a172431381eb1105276659b89d9146d220e51985d51f52421a325c3710c9a192c5618aa504fa0d445b7464ba7b216941a88f2d110628243258f3386ce0a9c7f74f2d9406182c1b382a71e230d447f788a28c9b182c7d381d70c9a0af41b0870f20e52dbe34887d121e123267888f9686e323241b88abf16762d141a58b431e5a28f678985d486e328f459c8fb71602170c55e836f06e219c251eca3d166e2aec57f834b1b4128f62d28003156e3e0454f48c991922dbc58a8ad316a21dee3bd8a3c96df124c0828aa915a216944418ac68f8b0d843e248c99192000c5538acf0a023e5c3ec8f7d04fa2b12464cf33119216942de8b6f1aa23db455048c9954a2b0c1a888c89e670d941a590b31cc22c1c2e187c29cc339847b04a3d89f628f2796c7c7173123262e188c883d70d8c0f54f198bfe0c4278ac2a7071d20461a18177857a05da192c32510210c0e15b83029e1f125427d8f0f1e35235e1b188d6841308244544ad995b2388a787c691274d3c2e1a68611228d02e606b80b89e031f6c3ec90b510a93bfe4828b989deb3a646a184bb1d45128e7d584a31a050ca631d8328947b05cc51e43719dfe1752193c371271e0c9a777c0c70de53bae2d48613209d3b3624a80348ef71dec7d685d49b17362c7fa4bdd833e2f72765ccf51b8e06346bf4ec985c619640ea4d6399a606346b14ec5a00e36a275bc01d0166308a758c2a717c1398e1ac910e8ba7031c2e94e2786b23be26dac365244219c22e9c5d3055e4322617d1851e110a06140837e9813389c6da4483890630ba5f3ce631d3d120e2418c0903362f9a72dce5b037d151e01e85469cc3169488545418a8238da220c3230881389e7138e609a5312ec25c8d289c4f0e34713412982aa04a21c4cf671c620e2471b4d639ac60e346b74ea19f9e44b2742c3bf077a01f493644bd9dc6352425e8ed29ce3102c80b4e639bce066c68c4e2f81e2456a45fc077117d241e483862e9c5316f47bc4e098cda2812703c66d141137ae4d289ab075a26826f1c6151145377e11e80289ab3000c0278b309a0f04145684b6196f6063c5b04cc79a0e24b261accf91b02064c61a4cb186d63bbc3364bf797ee331c60481931ab12fde5fb8cb1031e2f9a5fbc199031a2fda687cd0f1b6537561b282b927b63bca687cd0f1c4937168e18b509b83011402584669b5f0de47334da783820cb40dd416f86c605ba6d0cf7f0c921f1c77687ae9b371a547064a3f8cda28fa6b9c2330b19347668e8ce89ab717345f74c8799363b4c76e845111b50a06140828b0b3d3196643827304ee31926a6c3df252d32261ef8c889a6733ec61c81931b0522b64568cda9a5f420c53781849a57253c00189229a1b02246864d2787320f741e34d1d833230a2340c68119b5344608192269a1b0384738421d843a3dba60ac2bd1829058e0858162888b13fc2224d03869a43e2428c62910a1112e0a6844a980f03b46034b8b87f22e2a544c59b1511339e20793a891270cc44494ccd81a6072a661c617218d32967f884888af700bc2bd422b84563e925b4c353202921be30b886e88d72da42358b7a8a8315047564c9f80fe22d43744c9d83824e34087802899270cb41bf4c5981be0384722425f84be114c5e948db988a346464d8d4911b61e920edc1db1c55176631e83590bb115be3d286c31f92482a179cc590ade0bca648d1c9102d32361b591c092cb259437d89470a0225724b2c96512da13ec4a74c6ba2a2495494d840d263d3176149828f087931662b782690b32119261ecc3d1b11314e6a68d5b0bba354a235c18d16e503e607c846a855f0ac4157807e850b314c1428cc5032232ba142cc5303360a12629ccf11b8206346be4c499c5e3a842ee8e92859b364468a818d1bc507865dc819116e507760ee82cd03c2099a61ecd690bba364a61dd1bf0bc52f4e6258bd30326314a611cde7188a063c6ca4c07a45246a240ec81d1d9501e603c905c85930b246d44c0399223b3464e4bff86ba097417d4bfb81ae038c6374be9a2b606ea5f2c0db01ba391a33fc67f0cf92f6606d8c6a84f309e46e34447888e09322aacff31b1615546594bd786f2471c33fc67f0bfe43825e7c44f19192ea62d292f5114522c60ce819b17d1217e0a98ce8903b115464947bf822606ea3cccd951a32064c62246fd9fc6445a235cfb300fd0bf645a82fc888f11ac0cc84468deb037407180d7179d1a060cc8c1c8cb723a402788e28c4b06340cd8d7e864716e4128859e854b093461182a5031a0c8a2edc193032a30c22e3c5b904d515560cc8bf88a83177475b453b98b23172245ce091c5511ae60e8c490bba30f208cc5ff0231111e66d8d1d0bba3442220c0b304c6023a1eccedd1ca21774775432399b6177468e42e3994a2072169cd191bce06346ca42a5984609340c68d10812b0b4c15280951c650b2666d818d1ad9097e6868c3b03263622126cddf1b5109266038249185a063c6be4249832236ba11cc22d2319062e6938dc4824b482437e8248812b09ec6ff40798cd213740c5824d0a161464341807902ca457c888918509d6388c1fd8f951b4e06ec12f40798d06142c0c5824d0c7e19a426e80790b9e495c7e28f950472) (q (ReplayFast.packedGroup 6 0x4f9c83893e714d6288c7588b10801b07ac006914d03d614040068231046a29fc58188bb11720d4430b840b21e21f343e387d10fa61c1c3c287710dae1a4c68180db02da1eec15a82d705b24fcc3188121031a0fbc10b83950d3a0aac5a14235846a09f434887d10933428454584978c164f5a11aca6d06a643c43e687850f822bea118c5010d2a15d453290a10f8e3bb41b48f6115fd0036280868503d61eb432581eb11aa102c9b483550ec2388c1af816d0356271445d88b914762cfc1a885290b523fec3e787cd0f8e162c3888771046a08c427985ef092e126400686c7060a489c6e349c589f63d3246acb0306a24da41aa87611c462c3c0da86131ff61f343c289c51de91eb628088d50f5a29fc5a191810f9a1c1c6818b1e8f5b27645368a8b06a21eb24eccf0f144a1db458948d58a0215d434a8a651436185c883450183d6140446a914d11aa2d44520836b169a1d843dc8b4891ab2ce458489d906ea0914541834d16a20da446a49d995062d4458485c30c4329045a88eb1169914060f586210a024534521876116964dac5a7450183d61a1431089d906a24da41aa876106be3a8c52785010fb23e1459a49d986a24da43b0835f06ea281a310c621150a0adc5b48b268c431a1450e8a3306be293c3ec868f0c42428453c462186a214044ec8621150127664ec8a4f8b863d7a519c369185528765838a6710c3185c482923c8f3b21847db8e0c89df1eec0b68b01092a3edc27786910fbe3832325c3511b424da43b0835f06ea192c50d879d15f9281e50e8b050f3b171477544ed88160adc706879d0fb61f643838f7d09da179c16c818d1095036e27985ef27e63bcc16b82d907de085c090869d0392068406d839493b32b543ec48d59eda1f6c38885c322f63f941508203235d22065cc8ae68f63026c57047a781362bea0fdc56103f518862de85a51dad0a6e2e6829a8b334a6c8ad80731cb507ae0f5879f069728cc18b81eb06962afc2cc907f14a62aac2518aba8b3316dc55d8aab0b32281c378931f0476104c20a84a314a611841ad93c70a262ae43d8835f21b9166655d836b054e3dd43368ab90fc21a4c2578a5318e611841ad91bd20fa143c0ff859910e512be1a6838e86971e9c83f8881069629642578ab486970d2c310488194aa12bc55647a7949e22043d3834ba63e101427e90350b7a0d2c55848818c421e9e04d8ab48c4313f43108a0d156217143368f790f4e31cc54b46218b6e125427e85bd0c421f6c3ec875f0f0a3df478e87a7022e31cc5478a0111023dd454a47a789fa12543ec8f7d1e3a1f6c3af88d513b220f41d387a6949f2b1c5618fab0fb61e143e08aac93b3293c50084df191a4a0488a8ef291ab2ac45028e0914a20dac15387e1069a3fb23d8d3b10f623c0a464c4fd1c511d56917915b13b11aae93390248b1b29dc9948a30862f07ac3cf8a33062e2b44519858d0d561d547688a9e8eab28cc18b858d1aca2a92355c58d1556359454e458d956e2a8455685010697183c26f9200862f28cc0f5831715522afc55a848d158e13ec78d87750ebe1e143d383a709be23548fc856120222b3218bca33062e0d2c54f8aab09fe23247fc434b892a13f42de8d510fb23df478d85bd1aa21f6c3c287c115390c5e51981eb0b1a2adc55085b51eda1f6c3af8785155a137c18b834b158116360f58a330b7a2a843558aab1522101c29f8ab90b1a1f747d546ab8b7a3db43ee87db0d561e1454c8407155a1d542c68ac095331f045474a3383d604143cfc68320b91cb627f86910fbe1cb23b2c7750e0e41aa27ac5c302e6102c27f84f48b1b11c40b8418786860d940c344c381362cc21a5c61f11010c9e1a1832686531634177c5e5065107ae1a582ef166e07aa24dc5a7054e170424a83671fd24d043d0879f0bd21c443c28f7d060a18cc25d8f1c83d70d2c17781eb15a6126c3788a99157a2b1424a84fd1e3a1a443ef8abd158a13f4706449b86960bbc5698a0f09360bbc0f5834b157a0dac55985c50b963f141e08ac509fa19c43ed87650985126e5078ad306d62af455985c515322b1427e901885df0d2c0f5849b0cd228cc8ca86f105de026c89d8b2515be00d60b980349467126c1a58343146528f66e38c31031e35fa177c2ef163928ce4248a2f02ee2cba4ecd3ef17ba09e2441cc451d3e067c68c449b8696000c2fa403586c200d2103c1cd119a0abc10393ec8697126c9ec834b0c16220c55890f71575220e30593d70f9a1f4c3c2869311060d449cd88098f9228121a5c34b0cd220248ca864d21e2026c3e38a3d162d20261a5864d0c16276445187c71e2605dc2ea8a328f8b0d840b98ecc8c5b182c316449b893620245a18ad10f8a2cc2404c49b020a2afc24985a503d62e6456387cd0f8e1f4c24a87850ee21a4c5b786f115360eac404860b0f2a18bc9ac8acc9013124c52c8c1506ba20245db8cc3177e144c5bc4b6f94221f261b38f14893719bc24d8abb06d22b0c325c35109fa192a3d8c10f031119be2d28b968aeb13f424a85748c4318843368a068c43354470344f5868619bc27a8db48bdb0d446cd406b8c420d9403587b11e8e0c92194c5eb0bda0ca4279469586a23682325c6950f910dc67a290f083d70dc40f5864b166f4174334809b1565192e3258b1116821dec5a6464ba7b2192c4088a388c97) (ReplayFast.packedGroup 6 0x3a6c2e792ab0c5218fc285850f09f2370492b81b7037203140ea8899047a10fa36bca2f009e283a239c473165d1716506804f1459162e34186d700323ef4334858b0b9244e42e246d78d061b5a3dfc66705ea17e43ddc08d25491db6187876c8f5b0c3c9c346f5869a1bd23bfc0ef1ded1b5e3bf86d7036a46623d5c3eb0d391e76187879b869a397a3bfc6d71e2e0c3c090919906f20d743b6c34d0eab35bc66e818d1b551bd66b18daa8daf048400c862923320de433b835d069a04f436b86f5011a1d544448e9a8eab18a45b284d68deb18a409e834d06ba09f6187827c8daf06ec6e581d4827b04dc09a911102791aae31488df0d550486341919906f2048400c86ab9f7a19a42c585c58aae026c53a8a5111ae29ca2c5c09b13f104868cc83790d060c3c1ae834d0a26397a00cc1210b8a00642c581ea8ce308fc2db84170b1e167a325c19319e118d62f991c68c432f5c0f545c580321a0c090459999d235dc0c98c288b170d6452d45659bb219646de455f861e36ca104c6b12545006600c82088aaf0d0c1a88a56803300641a545018326344a277c2b906ca47dc8c744b580062aca257cff71f5243c224dc1eb02420de434192948933000c56144838006283a089c5c11ae5006600c811285b32f6437a8c24843b33946d98199184d044e1ac823f0b6e211c089871714de44345778375035605b43c782d904390ce68ad8e2f24ce149210ec1e5061e104c12a848a82270d6411f884702260ce40fb821d06ea407c2fc93170b320da42c1421d867207dc0be8359047e044c42385b7090613dc98b90e505ea17e405890bf06be0b647b882a1043a43b48c18f5103c613ac0338ce10a3e16ec2188f5f0fb61f843c28693061e12bc5cf8a730f2a29c2241c78f05b21664241858306d6126216cd165061e0d7c0db82d904aa302401b84998aae13f427f8a1a85b30c3c13582a105b209f4392834d1dda29a47af433986b208fc08988470b6e19047318ae506720cec1af84f70ca2144c15a85ff1d9248fc0dd87bf027201cc77b85bb08173f447af41f786b2144c0d58ef90bf242fa089c30f06b21e9c089911f081618e404d888714ee2c7c1a682b7092a2e548204019824207ac0fb8018882b1a6c34586af0dda02f41028c6083ef0d5c08b93170586190411f85b71e1a388c23087cb02fa143c0fb8dc11151006609081eb00320d64537910d15de06ac355875488270c3c089827d069a298453b8843150d09f660f932f1b55044e2118b2680730b8c1969002803316dc11f83590c82172c2cf80191d7e0dd49659209115100662db823f06b2190479885cb0b3e105492e81e5080a0c3c8b280190ca2143c28988471b8200e413e849b253602cc12a846700ea01cc60492b11cb613f41af81132022104c24c411380e6190445f854f2052044c446817d0375104e80892bb082605b48d5449b86b208fc2db86411e62172c2cf841524ba10141358ec90906088c876918302da05f494e84fd18c622a40e0902906be104c24cca3721ba28d2209c66d0fb23df4279848f21263dd458c427d8c72026c53b8b1f069a3c2c24a8b950fd21c0a01cc23f108e459418781f306d209f43ed87e10e0e1a4c1b8929b04aa00dc4fd8d03145100de01b803919a6066c70e437184d60a8416cc39325f60e3a0f9c09b164d00662e585b71e6a1054209835915ca3be4908817d0be6006401492830abe07cc9ba42ab86a21f22090c121001b07ac006820905b21a149b487611c460d7c1ba81ab055611bc23f8371093229248dd8a448933171433687dd0f2612645a08b4d1cba2bb224ccae91f1d0dc65a28b59149a2d5c5a88af10ac6126a16cc2090d0a00340f5936906aa388c0d582ab08fe0d4427c8e9e855714947118355252221c441a81fd231909f67b08a3e841308240f5827d061e1a141558a7d0c220d3415b83691cca39bc19683751aee28e43368cb10fb6063487e42ab861e3a2427e8b4d150616f4155862084fb0824118c42316650826342820906a200340f5827d0aea182c16c823114f50b6618781eb001a09f430b90a1112e1f1c77691071f5628dc155c36906ea39ba13ec35104fa3bfc540427d86a2218413e8371147d08c61b4924a84131a1416c863509321f341048b43092a2a2c1878ba70fcd08260f5800d0d0a12643e9869306a20c3c744820904621f244ff425986ce0e3a104c35104123992118c30f174e0aac11842098b9608fc3208ebf06ea3d5c248877f04b20822155c61705561f3216ccb4f150a21343e6830f174e3a2459d8617055718d43c282b70f5612d4779427d86a21244378820311021f34388903c846b292c3f6423194fe1db451d412181b607aa006c1eb001a036e1bc9198801b07ac280800d01b60dd40909369046104860f580db001a140409082c30f7605b411a879d160108d606d81eb0a02003409082c30f7605b47db84951ce20b0c2774121801a14047db82351602048453e42358a0200347db81eb01b6359424a8a6b162216f4986879b02da1eec15a8f0115f1036e006850103d6036c11a8b1516b22d1413e87750f0a1d843ca8b56846b4f9c7db8235160228e41b586710fb23df42b2884a846b4f9c56c40db801a140406d8231962a2a345a2827d0eea1c1c6818b3281b7003428080db160229f47db8121869a13b206dc501001a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17668028db88b1b00dc2454583a6121592104c50704121e022b8c625032a35722b2c279116230340cf8cca8abf064465945579a3236540ca8e9e84db09b45ef453b96d62dd40c68b7c84f7319471b8e0104f631ba253cca1031a347a250cd23031e2fb2241cd8f031e31021e9d1d507a5110e1f583ed1cfd10ae362806c873b10ac1ce441599fe34f2209c483149907d605781f502390f560788b8487a7135c103860511390f4672f8d75032e309a1ddc36906ce0cde0828a10866715940cd8d4e865f3c5c91781ba83c70944131859e806f078c919803685170fac6f840c589aa012c44c40ad87a60314146823d01590a060018aac824b0cdc6aa8124843b06ac0d383f709ad081e2f985f709ad07de06b809988a644b2038cc2d0c9635f201bc1e3061e006404c868500e2146401b8e5f19ca06546ba81ab0352069c73484d503ee081c2c641df9a2a129c770411d910a4b9a038c03703c6146c28c811d01321a14329865703be006425981cd039e13541878070840f012c1e885cd040d01c669e8e771aea339473e803f00e21e94081802f07d63f643608b9f242a37f4250820d263238920efc04703c6146c0d681df08ce00641e688cd041a1134187811d0a3200dc73b8d7519ca39f463b802f02aa0fac01e80d725a1077e187811d006e262c04c803703c6006434281af043a06b40a086530f52146c12b83590b1a0a540ef84d1061e39dc741828b066504760f180990d0a146400c81a709aa04741e68037009606ac0e681f70ba6163410ec30f1cd104760f181a70032176428c84d50f52146c01b80990d0a194c32b81f7043a4ac48c9811c843b17640f180990d0a07dc107851b006e110c981830f01321a140f181ab006e32f410e41f580964ac41f8839b1bfa0eec1da857103e908762c68e6883c7006443081e3006e1eb20f1d22f043a078c28a803700320bd41978713002e0a02197c01903c6145410e803705ea38bc19781b50c56135c2fb931707a90cbe0f1821d006e0bd411f817d1c5e10dc04c87bf0d0908769178019043a0cb486986570ca61ea404c862b1ab60dfa10ec1e30a2a006401b938d065e0c3c140821c865f026419790bf0d0907d60fa92e087ef181424f87ba83c700dc28f81e3061e444410e437189923faa0f1c019006e147c888809906e2078c12b828483c7147c27384e901de3a9c12b915b0496096c12a86851df248442f985f910d24bfc0f183f70f7e22140da92e7242a28aa1fbc025249a157a1b8c0370a3e44443d6830f082a06dc0da855707aa006401b80990bb2484477c8a2b0b06006428f921522220dc429d8c0b09660bfc1fb82131a2e104c01f8d2519a60fb48c545d9803202341ea86530c5617622f0c28b1039160e7b8917d260e2f241bf455fa77215622abc0370abd105601b8d0e87ab02643424371a5da350215ac02f006232d2145c44f08a6323a0eec1dd0fa23b641f48ebc84db09b45f1818f195909b60cc818d17e507e623b81dd87d6212a0c5d0c91e860a5208cd30703f102b644a88a5023200a2047c105155100de04c80190f3a09b494d85130d0a142c32c80370282023c0da808d0312482485f8c9d07aa3ce2047c0990d0a00dc78b8019027e050409c86510caa196431e850f0a161e7413685132536155c0df80ad06ea07040ee863d253606fc0e092450032062c814862b0b9a181c0478894838303bc1458ef6831708ec13382ff1e4d02b6342837f235608fc19d8f3903164ac42a59011209a02b4461418b86fe08fc19d8f3925620ad418786850c7a4a6c0c5877f0b760f5c20585e0831714ec7b88c091ac6104c8b283f718ae37746e7818b0986070427f86f51501062e6298cb7032a062a0e0cfdb191636c201bc0190c560064136879d248a0264285929b0a2606ec0e086850cb20dc41ba915b01de3dc48b29125019e01d403b808d0a1e22640e990290ae6084c62781bb245e302c00c84d52562302469284130b060fb420a845318ce00dc4268700882b0fb47ed85dd006e10522f0c7a7098611c43d845839bca36da209c02f0066334c65f4371a48a0a06315808d0f9109b604c80190a261a142858659050209b40a08f171d9206d40bf9209217e230c79c433386d21e9a136c28101321a1432c826d047e211a136c79d01321a1428580190502195432c85131d9205fc2c1835f066618ac00c84d50096135c44c849d205209b40f280990d0a3b240b6863d0032104c1eb93030b3e16ec187914f06e1160e26a804b24123c6444c428181321a1432c851305023c5c76481b50b064dcc1b4809a8b1b0da4683809b0b1a2ad2140c0990d0a194432a86590a16144c00c886101321a1400c863d1d9218ac8cf84d50096135c3e48bef11221784140841690c318ac09e479d81321e72426cc670bba31ea425c3e507da3b0a3f6d1651e863d523e8c3e707de3b023e5c02f006634123e4d19f113205040c4479d89ee1a12205c36908151db630b93388d5749a490a458b8b1632ec0aa8dbe8b17055c0a98cee8acb329c0c88cb88aaf155c67685648aaf155c0c8819b1955155e6a98195198104861a6855681331a0c00c858b0d560064314858b11be173c95581210c7e1f2409e876d0f5a1e74329865701311db631485cf0c7e19543288bef0cb218a409e876c8f930064314858b11be04841ae834d027a) (ReplayFast.packedGroup 6 0x18bc1ba8ebf013a16fc2b0824286a70d441a990f10f8e1dc44eb88cb13950d4e1a989f290130d4444c42ab91220aac42688090a4a19a49ec881c90130aac404889091031bd4868484d91220aac06d88098cd2303c29246d7912e185c30989130ec22552192d3d712ed0aae448866905560c9429286d70cd2026c4e78aad164607ac47d8fbd14510c9644884e306491b5e04d8b24864b0aac44886690a4a026c4e742ab912219a41558809064a07ac2928fbd110e1b5c04d88111565202627183258cd2220429242ab912219a4155832503d614947de809b109a125c3e387d31e261a4c1a885d510112136558935111ba28b2192c2ab112219a475d852521e221c43e381730ee23c4c9c283248557224415584e389c60062155c8910cd213e4292884d23ae1f4c34988df266e026c155898091bf182c334809b0b4a273472c85c91f0e26fa46bc35121e11f86501804f14310e4e3f086930fb61e1431785dd07251cb646b872d1391235e4ea8ff91391235675d8da100d6268a281c503139d234e9eb906721422d1c3b08a80916342dc5a5466f916219bc4f248b18cde22c22f7c36f186d179e1b484091c1a13c43ed87d90e221e147be8f1d0bce17bc900862f060a0fbc8e848b9820a26c21ded3c70779226645c8eff113101ee09a8137004a01ec1db48c3860a4744318449989322d3a45dc7df1ec122664fa85bd113122e64f989e513e222c62ba89dc91530d0c4ed406b82e601aa452ce6112d624fc72e8962913b0d944d4489993ce277c72e89ba91231a14292488980062492443c09b165d220e6ac8ab09103026c4ea487181362692430c09b12b1213634286690136274a1a9c99f13ae27d41a98127056e169443742438c56090c46190aa909723841a788f284b73d943ae41c184b6070240ec09b11fe24944ab88fb12b11f461b288e28f9316f42e1894a8f7f0d4469b47bb91f6248a3d6c09b12b51e9e04d89d689df0d04277406b868a01aa14bc07d052d1dfe28a877e8aff0344950439d86823752048c091073915f62bf857c852f019c14b477f87fe32921e4c3e107911d567a4868481ef03dc1ff86728e1306b40a146f59d7623cc1a288e28c9712a40964625803207422ecc01700ca04c20f0c1e116f5163688c88348ae31b04036448389063782280cc3f0a0236322afc2e91a1d0fde20b82650b1e3d4c10043cd9d9615c42af8cca8667373467d818d1b05087610e8a3c85b347c43184247a5362fa2104c71700750066187801883eb139c26a40ada21a3c3453781b5040d00de1998754803307d401b801905b2091c2c680ad1d0e06a422684b309ee45247448e6f18fa30a41b48208815b07d401b82d90b1a091c91980191d0e480c2db863d096613dc288850d015a06b46288467079a4ac4466820d19d231f47398e7b1d0200bc0aa80d707ed02b690181c3015a13522c6c2470b1a06a40d38019006e07d42db82d914de399c3128661040e145c2ec4625806e07d416c8a6f0b1a091c0d480191cce18922c6c0371d0e091c01b81f500320b64733858d035a29bc312c5110bb33a247378c7d1cf60da4229808e8b1b00dc0fa824724660b642cc81c3253613dc7434247806e0b64384824703b50b6601b905d05b10f4e01780331a110b660fa803705b2073409b8019036206ac0d784b30b323a1c886837f0b6e18f427b851103820f4a16cc1f5006e16345778359221a0b6459e848a8b1b07d401b863d00321634314813d0efe17643ce8e650e2645ac32e8e868b1b00dc00c84b306fe09c42c688610bb21e7467481b5036e34fc63e8e870f4a4c243638e7b0d623d2a2c6c0371d110b669178564843b08749f48d5c843b06440ce8bf8831f36e46bb818f185107d601b81f51e2e08742c681a705b2095c2cc42d985b207d42c681af034e443a16cc0370c4907d601b8e8703ea08742c686f504ae006401b82d9035212cc27c841919d234fc614856f18f907d637a858d0032192c0fa850d047e1ea237ad2330b1b163410e8037048d1636430801883eb00dc0fa888285b300dc2cc42478efe1e7412b8e64843b087401b8e86843b006401b858d0966144410e8247034e1dcc0d48c2905b233a469f8e891cf631f43d2808308a64dc2123c21d006e1664919858c843b1634288850d003200dc10e81cf0966097491982470352452464288d318a21bd471582151be9091e2c69233043a0974288850d006e091c0d68c511d1235dc7158ce91d0239ec63e8df5005e39b41f58bfb0112114c6b38fdc8deb33a47408e7b1ce639b42548bfb0f550fde25487aa848f1634286821d06ba006401b83f703864624123808b0f4d0fde28884b303620f4e73d8e8917f635dc69f86f518f908762c6821d035e069c887864a843b163401b864b07a607d410e87731105087601b92330aad07d600c81cf039a00dc919823f043a145c2ab81ab02fa4524904833507ee17e42ff901b03ea136a1e9c64b0b1a006428684d507a606ac0bf817d2412230a1e9c0190b1a192c286823f07a5087611f83d3035630cc10e464b8242192a3d4c3d3035605fc90483350f4f17fc06243d389aa012c1e9479d9a3a36e22c6c58d0f3a434c01b81da8f3b006401b88610bb11dfe6dc819b19d118961ae86248deb040c229912d0d5e1b1403687a51d024444674464b806e3992312c1211cc9)) (q (ReplayFast.packedGroup 6 0x24ea117c22f0cda1f743ec87931efa3e3c8048956865323444a5422f92b6210c4b94037806a023c00c88bd006d07061ab8a5a806f00d400c808f09ee00dc83f87b1022607043078105152e0da43dc88d92675044e1ad863d1c464dbc04e86710226456a0e0c105151d00de1178035048e023c00c907f06b616dc1a584f70c7a026c19481bf06fe08ec1d5929b038206ec133813f230a07f418a8036875700641ad907f0b6e3b2461790ca865310240b6820f20124f1c3bb86910fbe11e433685c504760c1c0018ac8845f00d41238019011e13dc2c686550cb20ca411d81ff21464dcc117935102e64374557422f8b16428c44185bd045d0ca6194837f037f06f40df918525363b22194c01902da083c9e3858b06524154441822f881218e49b98f5f0fba1f647be83ab0bd61e5c11790dd020a2aba194c40914622ad49a1823306860ca22c6c08f006a13d683f801888f3402434887df1f550bbe1eb84d4848f00d400c808f09ee388c00c835726de18f49b481b5013a19c41238113a616163204ed0ed261e16ea01ac08f013a13d4281865b09ee00d44d0804f136500d63418113091e00d4341811309ee41fc4c6861d1a060adc23c41138812274c4d285a702e60d0c17785e3022626022f1cfb50f8a27322c5c5a70b562ca227ac08f013a13dc0d1c6830b05027604781a30cb613d40c284f7013a143c32c85030b1626e44d685e713a5162e2c58365068605cc1c08d788b1726844d288c91da2269c4d183d70c7a162a04ec4f5013a26a44e7907f244a265a04ec4f709ea178c04e89b9135a179e386836506861a4450b87df26c502760c2809d09ee2684204852508de49642de8ffd1ec233ac4d545e393a626942de8173016e41fc4c9409d86ca05cc04e44f591ea13dc3d384f48b1713542338143236e3b2227ac9bd13d2275c4d8870d0eca41fc4cf41a3811e13dc0d184f50a1e1eb432c88e511e223a447688c91da223ac2f188e6894f10242de88fd206a1f647be8bf10bcd0d4e3bc8f6084fb108c4ad41a3811e13dc0d184a70caa19643d8823f136626e413e884715d6263a13ec23f26d21d841af90dd136d068e04784f706a613d432a850f0cb2068c11f827d108e273c575899684fb08fc9b4876106be279486e89e28347196432a823f0346274c76889c704fa266c4238127069a33cc27e85e313b909f64e98e230ec21fbc0b689eb03ca210a0d1c4090b7a40d42f6858b1da217b40d1834d132a178c4c841a3847e17b4423863d04fa027c2f785e31322049c5b381a315e605b487145ef938226540938cdd0b96449477b458b847e211c4c98829104a2734308834d0b1617bc27f89bf0bc70f5c2f145ef9d263a5c86184750ada1eaa2f6c23f26d2388c3b0835f02da17b48048691117517b686e89d08bc708fc31e84671e7246dc85f833b205619c22ddd15f1069160e1ac843289eb023c253c35909ee10ce9aa85b7047e44343c78859084b01d41118f2086a7023c3d389e90a4a275c4f9835306ae108a1a9c71706a62dfc4f74353843a0f34895907f003a04d2192c58307990aae0b989a480230d14008426d9212240447c91e320d2240a122c9610c9a24b2049c093260907ee67b8922831f25440278926827b09b409e8bf682ff26bc02789d4827b12ec25c84a71a51023e04782ab0a1e4172047c08f027a25ac0c7813d011e13e4592860f16a22d3400c8dc506d216ec3dc933b02fa05fc0fd8b48831f023c09e89e682f704145664175888a270a09ec08f0556143c237817509f210bc0bd896912a625b42d285bd092e1f3c3e387931dda178c8f08f610ac2158c4b3862b216e04f41c5886482f70aac287808f09f210d4217817b061e1e74917818e82f711fc237860b02f609143e38eed1f5641445834245a7ae234c24c417b969e2c2c2d285bf27ae1f3c3c985df0ac2158c4584175811e0aac0ba847f02f625a44ae895312da251c2d2861523f905ee006866f13d105d6047817502f625a42de87c312520da44529339069e184c48b82438ec2259a0bdc175011e25b20bac175001a20220bac00d13d2023e047817512f20aac27c847f12b23b444a64175811e0aac23784f908fe1094219843502f61f24121906109fe4b540ba89228487255c43d894282f7256c4bb894f11ea18542d285bf064a1f3c3e687c70f261c1c3b885e31f1e4f44150890b02da08ec8658269067e07948a3891f02f643020bac6411286252c30a93390bde09149c4408f8556023c27c847f02ea17d48a184f51da22aca0bac2ab09f210d423f842f011e143c2378243003216ec0b683530bda13fc57c8b1106d2183c8dd933b02ea2c322f6cde9188e06741aa8ea286a72ccc58a8b5927a2183c3ba878506a516ee711801886a71e54317817516ad090e39689f4813b0e046c1408f855611bc27c842f08fe023c04e88d50032045c2f684ff00d62a942d284971f021f3c3c991e10ac2158c5718aa315e9027604782ab09f210cc212847f06a219046d090f10f8e3bb47d58f5b0cda16ec7c98a20811f0aac27c843508fe143c04e84930486182c32487c70ee2428c9e8808e813b10d4212842f08de0d4c006835111ae1f3c3e687c70f261e143b8809d16622c4c9e8824382da362c0c78fb9147902763058019022e16947c7809d119618bc3ca856115c62c3a04eca3115f6) (ReplayFast.packedGroup 6 0x420204cc00b230a34ea005c139001636a472880991c8e14247298e4b0976029c01a8045002a0c9c895882d183a07ac0ce8da71c61029e0058e510132391c2848e4b1ca612ec01a8327100502660538099001639442ec8034814f029c6378099001636a494881651ca635b42299145096613049098e42814f02640058da901c239445c98045014e46dc94d80e5006a444421d929102ca388c7208e531ada02ac0f58eb90ad208344638e428157002c72880a701324a6c21d8e410066011401a9111022e2e4c9358f3d01f605940728da9029e12cc27384c902764a3c72186c7041a1c82053c0450132002c7288c1d014e02ac76240a7808a02640058da901c211bc0a781cb0dba3f240b592af014e390420c92b11c86394c2928569252235b20b5c00b1ca202146b680aba52200d204cc00b1b520384728814f17222e3c66d80fd0132307434081cb1e821b6c36e86c11f921adc9138759091a0adc30e869f0eb6452c6378045006a137405584ac8133336c07e800b1b5203845c88b8f075e392c72983710b122b5c0c686db1fae15a47a08fcd097e390c15b861d07ea1a7c3ad84ad1d720834715816b1c3e02621b8ce531ada0dc425984c11c8638ac0b5921286e3002c7288e531b5203840a7813917261e9436386cb0d821d0c35887230db6072c0cd8e3108ea390c2208c6f08a63d2c283836b1c6e45c4841832d003207ac08b8370888346dc94d80e50b7209440db842d08820a342e6921c88eb35ac2789288875f002c23784dd0a49002e23a8e47075e35b40818e510a1a394c72584bb07d63f6403686c30d8e3f24358800b19b6219c27a8c1d257210ec04592b1183113d65f28193249d002e728850d1c96394c25d83af1ada040c03686c70d6211d47238161001630745f284f501ce026604c8c6e89eb0fac0a8803f097601b436091a3041a1b1c3a184f5083639046fe8e430a0b113c1e444f5841a4a2423e8e430ada218c72a400b9ca2143472583af1ada040c72984bb08ea391c5c98161026e045c8dc91a9003a01b436387410d861ccc36486eb25664ae420c8e41258a390c2a78e551c56002c1768dee874300841d08d7a89e331bc20c929a875f0ebc7284449a2d61c4a1d7d33519b60ebc72084751c8e14347298e4b09760fac2248c6f17f61c7c3d28e430d8e4ac43a184191e9d112607381a91e5238aa1d7c3a7266a0ebc433850d1ca10ebe99a8cdb029a11d472384f1172613d41d792bf183a2f94728850d1ca6112472543af88ea391c27a84f107ca31bc5fd83ae89eb113421c8c6f08a6394a278c4190836452460e44afa3224a6a253c1bd037648fc147829322f111e65c98143236e1a0223ac5111ca10ef60b380ed19b611d46b680ff1ca2394c288850d03a2391c725801902aa0fac16783bd025a37c435a8d3b1f9a06b46378bfb01310ef643392b7087600841de44759ca22e4c95f8c6f01da394c9848e4708a62fec04692b92292106466d8f290a1a069c72588671a760554224c4bb1f7d08b61168862888b108c53b440b889231342548c968757256c4a886d712a50e4e00c85130a1a13540f5862121f600321b9c62103fd0d6e0888f3e869700d4290433995de160a194c5b107210c9e0238e1286430d8c37e816e860f0d146f142ef8d0646520ffc1ff001909b601a851e848f06ac7114241868a12ba117c64f045e12cc136422f91f223dc8f1890111fe08bc35d890a845f1724428422386d20b620ffc01918260d2a0f9c2411bbd06fe90892148013035c2288008819b06ec0de837b019905f61b0893082eb085c6fb411393c205d44f0844509fa2702049c9bf09f62732047c88d213a00a2008cadd00222ac201bc5bf0b821f8201ac08f006a00dc056868309ee044c4a9852501263caa089c68309e902b601b808f09ee02b44b689690b7a254c49c860f06d23ff499d82d912ce158426f85af0c3e374c4ae40ad806e00d404784f70032091c24c858d0cb207cc0568281047607fc0018a9315820da47fe40ad893200641bf8369037e05b410793c7022622a40564113955a0c9c51440ad95262b0450483731ff900de047879f006d024e8ca83791b5e2f5c94a817d01260c840a38cc8806f02b401b808f022613dc66385bd1112088c464818f1ef213fc69583690c1e47ec99d422380062482089c0ad006e4302056c037006a023c27b80ad0ca2195428786590f5a044c111893d126a243c2de848f0c3a3b4415b866b081624cc27e813905de24da111c113061e08fc1118307091e08bc1ad8328845f123c11f822f0c1e14142de82b706d23eac205933b05b21f6c01f856d10aa2e6c19c8b76845f08bc1adc3d707550c1e4ab891306d218443dc933b12aa15846e9422388f2129c111860f047e10242de88c90a0a0d6c400830706d23eac4af933b05b205c42b684751cd60e4a253c91b1192245223cc95706d2254427e84a68757135479c846703660cea19cc4751cd5088e4b084fd044508be4688910844718741b482b7091e15f480c40ad806e00d404784f7045e088c4a0893d126a243c247861d0b7a19ac27e80ad126d088e117840904fa16dc0568a6f047e44341ac833906be0dd4292878f04d605b427890ed0446120437d435b8fba3d6a117c35723b64f0c87d871726de16841af816d0fde193c29281e508de08bc4a0893d2376))) (q (q (ReplayFast.packedGroup 6 0x10d49224367808a011c0dd846f1c46206c1b3910d0a1e2b921b3c01b069a20cc032806300ce01a441b91810b4a185c3e787931f1e20640b5924b10710d8e26a800c86430f0c17c430786f20c5a164c06500c6005c00a8045008e019c03481831992306a14fc5bd1875091628a83268467012c0238ee51a963b52060c52100c60304330846d0efd05ae1bb816a8183019403480c08313012c02384bc82d74b2c61091f2818321a4275401b82d6204c0c4823300361a0c648401b8182012c02382450a2e135440187ff02d6204c403801b205e202c0338069101e15cc2b184df1dcd0916403801b0096011423380bf0ff1006e060816b1026012c00d8045008e01a4288850d09ee119c3ff85d909aa0edc3fc880309f6102a0c4c1890182018c03281d1048a0dec1ba8c90848b03040b58813045e091428986832422203c40b8f751015091611780c100c605ac409804b002a006c022804700ce01a438b8f6b10160ee43ff85d901661fdc1d6880f05660a9c71e8c1719ae38fc69c8e3918d214440688d6b1c750306122818906be05ac409863d00c6019c40780c10566426c40b8c910f7219c4405924509ee4842060c189018232441ba87e4848b08cc84d8c90846705ac1ac8812831308cc0328063002e005414f81d10312480a119c7e5053e426c40b816b10260124403823309221fe427f880f048a144c5374233900e0a7c031909b102e08bc1b5804b008a019c40782b3054e38dc71a851b09fe08ca14fd38d0fc909162de806300d20194033816b10263b3c3f58611120e158c872880a838f0da4734416b8fca426c4078643038e08bc342816a8467119c3fc41c7838e1fc4403880f0b4a426c40b804909223e043fc41c7901e426c40b8fab0fb21a3c18387fe8183012402285d1053e03043f2416b80c6019c13882a702d503060328063008a011c0338069183606ea05fc5e1193102d686d84031f12088431585cb0d323f1427490d9090202fc03f846508ce21cc2c880c1100a45942fb854a804f0d9c1174011838e036c2e780b50faa3ef401386690466171404d8010846742e405a41c781b6009c23940b5804e036c24d824508e5009e0e380270cd202d48ca809b06c205ba05ac5cf038e009c11982a7016909fe2068478846708cc1af866904fe3c8c24d822e84ff026c0b742338cd24aac94a809b0c9a289a0b7c2bd068a1694305864d1f4e411c38787b70c5e15ac46140b5868a169431d85c104660d8c13f86470bca17a4190816f016a1c743c987971f1e10147b4427f8466170431d87cf0f8e1be43c98f1304fe3e3c6ed80b508de4f22013c027093621244ac4027804e0b2419385cf1f7a009c42882c925560dc45748b2b145e42341e7c60d079d0b2627484e7059112de08b88b50c0d08f62dc823d0b3d009e7de85cf038e21440bb8341207642e401393c714e905de0bb8a2e88f316e42cf43718b9e495c0d88370838f036c25b8479022e19a4313905d1de2026c2d28a050c161704153936b155e4d042b081c6896f036c59b447981b6006449780db23320d7c00c890d08eb460418187cc888309c404a88311a1d0ef62d393f323da1d721d7c3af024224ba1d7c121069e0d14486437188fe09b21adc43b180d0b267c490db117e316a14ec35726aa16dc9b48e231ffe224a088d081220a18a4088418186b613348474099820e02640a3416b856600220a4d1b3225904e600c822e8157041c8d44099899a131c942400b81a63a8466640099ca2002c69d8b930132392c2868509230a36a47298e4719b603840178153029204e41648681033605ac087808d1c623144637818108a602ac71b84cd098e132c72183df00121e0428381db053a1a6c8b88183041a21d4303416b836611e209cc1490132392c2868da9001634ec8c28cdb02a6142472380e11ca6072c36d86e10e7a1d0c09c84e70996390c22792df25ba4a2425b8e408273052409c88ea82930264725800b1a76057c259814902730264725850d0a12391c0058d3b230a336c0558c6f24ee0b246d480e102a6072c37087431ca605ac04580e5027211344b29195247d05ae0058d3b0132392c28685091c8e461466d80ab18de49dc1648da901c235b40a981cb0dba3f240af8c1d1b461a941fd841924320eda09cd29b256e10649498e40815736a4729800b1a76057c055929d1ad902ae0a9818d1a1902660058d3b008e137401a85111ca6026425984b91c8648340058d3b233a35b472383eb1ca6056c26e8b9319b600bc0aa80ff01563074076927b18a231bc5fd8453225a1abc35c869b041a05ac6fe8867025502ae017800b1a7646746b68e531c8e056c5f281930156073c0d68c5118de114c89691590d5e390434d820d1bf902ae00591051a7502660058d3b008e137401a815b0132069c78240998156002c69d804709ba00d42888099183a391c729800b1a76056c09c8c6f01ce06b40e8413988a615fa04ccd6d001634ec02384dd006a144472383eb1ca62e4c93d8c5118de2fec229808901723f7435786b30ed61d5c391847b0a0e169c2de809919b600bc0aa869b09ca183c2b693408157002c69d804709ba00d42888e4707d6394c5c980ab24f631bc22981391ada02e420c92b3003a46a40b5c3bd1c5504e6087808d034e060a055c00b1a76011c26e8035013222b4053c10f034e) (ReplayFast.packedGroup 6 0x2d4c7b585f306b22494994822f1de20c7a1dacc7306cd0e762d18563079d0dc61b384f706e20e7423089130032264a1cec2cf1112006400189a486e313dc2de85b519060dc41da839d00322f844c944058f7225521dcc35f06210ed61b884f70b6a320c1be839d8b6a08fc1ac895506d243721bec2a1003227443f18f7086e313dc872436786ce1f6c3c2837d06e22b7c56e83590f2a2b6c38b834b21c90df61b387d90e322a3c14085d512690d9e56e83671f562b821b8cadd06ce2b847d587d90d1e1694843893486cf26cc82e868315be2b7431385c9233213641af816f151d0bbe306836506820ae4277839d10ae47dc1be81570e4a1ed40f3838f27e6037c2b3870085030dc45148281164e273c17783b916490a061b3828086e30d9c1b88281164d0dc613883b5139d0d9e4a98371164e101451483670ec22c847ba8b2286e30dc41b3440592a6273c00c936f06aa0062200d36918550ee659185c90c4e466426c835f02de2ab21dac3b501b62ab21dacb23145220444a9437d85720d941a08a150a710a7608b936920fe0de414e4371a6d20de44e743678032273a193c9770f1a25ca175c2eb12b6137419389250f3e075c4ac432785d6256c4ab862909ba4cdc11783270ac2158c4aa879f2332161c4ac84c5111e244c1abc35f08e90c9e4ab879f0c66256482f87bc85d713741b482eb11120c9c3da8eed1ebe170c05a8942864f3bcc3168913064e2562175c36909ba15841b38f5f0fb61e14779891312ae0bac8de8954864f255c1ab832686cf170c86d8942864f0bac4aa40b587ae02d2192c8f1063e23cc19387c71dda0c947d588f4863f0d8c470832511ea16dc18f88f106ce199c90888e90bf223bc43e92251ec2238c1b5c35f217d0d9e19288f506c623841ac88e3244a23a218fc8e911da123c27b88e506c6238430e832511ea23c41a5858311c60ae418f833f0fa217c218fc36311c20ae42d3832511ea16f424784090c3a18dc38b88ef0f0614a429a831f0d410d8e83f834b08c10d5e1ab86bd0e2e0d2e28785130a1609b2193c64320ce23bc1938761110223a2193c64311c2212c84f402980524642192c84911d1005600a84b684db00541364317802a0d2a0f9c01503e5023e00a808e815b00540564035802a00d207bc01501ed0bf600a8400824b0054092411d802a0472166c01511990b2600a85d2855f005415740f9802a03e2159c015193d091600a82fc8457005471641d5802a33820e0c0150901062600a91d282d700542d6413d802a10a2060c0150ecd01fe00a822a80d300541da4067802a1212032c0151169018e00a8672809f005422f404b802a4b02024c0151f3d011e00a8894808b00543d14029802a221200dc0150051005e03f8015808e00543418015009e005c0328063027a20cc03c9032802b005400d804f105a006408b80450096005c23380470c7a030200ac0470c7a0114025801708ce013c00d8063002a019c02488230032045c034413d8036006483f804680930124022804b002e006c00c8117008e18f4233804f0183018c00a806700d30c5c1ab931726de02cc159867080930114025801708ce013c032806300ce01a441c92c3002e012c0228049192e137c4154049809e150a023c0450096005c233804f00360194031806700d2011c84d800d104620dc41c887b105d011e022804b002e119c44f8c03003620cc027806500c601240238067062e0034664830702d60c54289920305661104429404f8096011c26a804f1ffe0194033806300d2013c84d8839003617640608823002e012c0228c030a16146495382cc8183005c6e0404f80c6013c033806500d2380a027c327009e04143a5404f864e013c28c850d00361764023804b002e011400c84b300ce0b0c84482f905f60974643404f808a011c0dd85d900ca018c0338069062a306c00d8019008a011c6d38834802f005c0c48245009e03042848326809f005c28b8326802f019403181c103a204f40c48065002e013c2308132809f0194033806300d2013c0e08839105a20bc27e80150036005c0c182cd027b0704416801b0096005c00a80470a2244ac28481830bb204f20e0c18903aa006c00c81eb2786143c767404f8312006c02780190d0607040f5404f8312075400b801503061a0c33f882b009e207a0c4c2c9106e0624032806700c601a484d88390b7a00540228047105e21ec411847f0166208472e882d048a176427c88da8593075400d806500c6019c034801924064da460d4189906607540258047271a145c288851b09aa062445b4233864a2f9a0eac1d51ffe08cc0ea801b00ca018c03380690032045c60d82c9065a0d8c2449317001a0c9c12285090bb22f9a1b1c01b0032045c025804708da0d9c28785090cc60d8a1b3c0150036018c0258045217a02cc032801702620bd2119c1d500ca018c38241d580360194031804b008e075428b85110a3613541b981d083ab006c0258015008a011c0ea912b0a1e14240dd84d5105a120c1198d31097612820eac5d900360b8c92281d508fe426c00d806500c6019c0348367106e20bc41c869510450d9e0228047037507560ea8065002e1184098836a83ab18f41b3801b00ca005c099801903aa16dc1b582e304a20df41ea436b83aa006c00a912b0cb215521b3c35f06cd075600d81d5050a)) (q (ReplayFast.packedGroup 6 0x62443f8bbd17060fbc02080c916c603540448efa819314b422e80c917610a7e0538b71041a01745c3852d035e06b45d68b6301aa09dc5ea86af0dde08145c1821f17290a7626e825b806a2eda0f6d18516cd06060cc818d16be2dc49848bb682bb063419241578a5a14ac0a380fb012e4b2202ec15d1729016e1f3852b0a5212a41d9405581c2072a028c52b0966132c5d883e3078d01360268b79029e2db40a98b67172a055c5da814b16b60262026c04d014e2db40a6933516cd01365ca8b7100ba2d9c187814d16da05545da80ff00aa0144026805b16b614b42958529059e045c0c081af035a2eb45b180890d121a3435686eb17aa49fc0f68271170645945c0405d80ba2d6c295825b0e7e0a745b6920d1e2e12cc08b82e1078e13445d8429d82a209f65da8519177d096e02d86e7244614b429482cf05da07b45c0424385ba482a118c2af047616e42e38267016207f400b41e98f0a180a0b8c3790649030e15c81fb018605c40f4823112b60c9c12d8561237a108a118c5bf0b4e3e0c305838704620c242b18917048624a20f4c97912d6169c2df84ff053e1ebc3ee87930fb61c44203874d08ae0f040f489710bbe1584153822f237a156c1b485511239096e2d3825b1b5905c615c81fb018621244ac860b080e16fc2d38fb10f9e1d243a68793083e177c2b085870782116418d88ce81871e7c001c00303f60ae417580c3015a0d2c76f8717053a13fc29f896681870bac908817101863eac2c0827c818718f420385a705463eac3ee87490f26107c061809f054219c20b8d2111df2045c0b842eb85761c5c1754003800619743298117057210647438edd223248e424442eb92e614fc4ad42db86b20a8a0b8c3652376255491289188007000c32f81710a1248dc01a4171800619643cf81fb05723b7c14e81711e1a43020b8c53f080e16fc7d58ed10fba05c44b3429d850213fc4ad4003853a000c16d429d83f60a7416dc2bb0d0d0a7619f8fab0fba1f6c3c981e904fa16bc1b18e270c8a243213ece27125502b628480ac83f707ec13e894d129e0d8c1b8891083f709f44a682b90b4e07ec14e891105b60d7c1bb822f1f1e0c0c3d042db8cd20aec537427d8b4e0b6c4a782eb0b8209f411742eb86ae158c175894886af0ae430585a723de177a175c5a705b6253c2b091bd12220d5c8cc42db8c1616f41c38fab04620c242b187dd1222248c4a48355047e188a15cc2db08e2251c23882eb128a0df44a787c70ee20ae4204877d064a05b41ca919517ae1eec1174395864a253c04d919906be0de40b7892285d711c41be82b90c86106423782eb072a026c4a1439589f21472175c47106fa253c52382ea86fb241416dd097057311c44a682db12220ae41b8cfab0fb61c1c3c293f30ac2158c4a4861f234e079438a89231e1a0d1e1a58e26857311c415d894f057207ea16dc47106c6253215dc6830f59079e0f3897285733c3431a833884fb189c778832484633eac80787d8815b144405641e7806225b2080d355040100c601881012062117c13e4101888a12dc118852f180216a41a786470f9a123c29486390fcd00c6211836700622ad41dc8445056e0dc459985ab081222cc30d834f10de22843e787cd0f8e1f4c3a487070ee21a4c16b82bb0202079c210841d07da037459885dd072a066445540318772111416d8533068e1d6c0188ae11282021e2478ce280630d1c3ad874707720b6c299844503ce14c401882b90c36102425b848f21d2338c258837d095a107406e82d507de205434b8fc9249e0294043853685b70b6c1a3c4450572186c1a384b68203040407f84f2868f14a431c939485b711143c482db1dfa12da16dc70305722b844a0834705b50ef605a905a877312dc1dc8941003226f21dcc44516361e443b183ad091e338c13e437d891e0eb4258815509590dc618f81a3053a2cc218fc1a30922255a0d1c35906fa068c341871683470d8c1be831f12aa00641e781a2863f0d8c1be866906e2006418f81a286e314a414086391226158c1b883bd10ba250c24a86831e4625421bec36306fa0ee41a58a6f084a0ce21dcc37d0a5e12f41b185b706b23be457285f9217e0ee4212c01906ea08bc7ba895a877308fc3c79355084a08021bec36306b212fc1a592111df229c459689550bf20d341dc837d06a512fe1b183590e2e0ce400c8954897b10641b844b792b600644eb44a1881a1c6a248c01913a5121630786110c1a29c2241d111246600d2240c0ed1e5111b683f91a4873f0e7c11781eb12f90ebe3e0902318e90e7e1d78a0f073e1e7c508439f873e28247688a04873f28341d78a0f0966280c5d0862b21720f5c7c480b514022814269839f08da45947fe8f9d141511d60d6826c875f11d43348a0d070e15842b18a0b075e11e61dd8e6088eb28145238a10875f190c8de83ae88db0eec502835f0cd2026c33d446580320d341a1898c88bf1064205836308be2bbc04d837088bf102c187801907020db40c292591ae1102e205836308320dc425184418032000c4c6440b881617e485f811706be187c1ac823f083216dc86e83711ec21f6c38380191a06266221ac127196510a654a922514bd0ed69128ac286e30dc41b383b5063d102e1ac9316863f0c7c00c89d7079f0c3c00c868315de0a040c282ab1aed0c7e4ad89130d06) (q (ReplayFast.packedGroup 6 0x6409581fb241e4ac423340c9859e429c0f581288183143474f40a985fa3992051d04b1d2102860538d7e812f448403a8f28810300d474f405ba30a0f32029c509006901165e180e101be034c74a8e3119024a6c2dc84270496116c141923e80033a5461880dd02ce03cc0008ea5045a06240608e911d1e3a6420d802da4923a8a000c7371d2a30c406e8045045200046fb805b1d3243cc8908d42800330c474a8045045200b40298000805b1cdc35486b11d2a30c406e804507b6059c748802d07f63a3c20d8399076214bc2a48cf5257a0202016ce91045200b467a805385da40e2016ce990d623a5461880dd005a059c0aa8dc900a602066bf8081012d014e3548c310bb6014a04bd38b03524a8c6404081889a114421c8c8080031cdc35480dd19ea0fd41f88e991d1e106c00080a880b70f6c1fa83fb1d223a3c1cc841b1745014616382f6809b144474f4041a2ea2e2a007c051014201045d78b5b00b62ed41fd800f005e2d9c0b283c3002718ac275400f9766004c5bc80e100b62ed40208baf001e2db4026852b01922d7c5dd808116ce03f40cc81cb0db61b8439e86c10e862f3c9138bb10966028a040c0970101032604080c900822ebc0728c85176d028e82492b1089a106437f80a2819302045d9800f16da2d8c04b8b6701fa03240418b5f176e2ecc0208baf001e2db421d92b1176203a42608bba812f016c9488bb481032ecc0078b6d16e2040c0408b6301120322040cb71012e02040428b5f01ca010407b8bae812f004c5bc800f16da040c0208baf007e14b429580970d4649445af80e5011603de95b8bb681d314ac6a6405b80b6004c5bc40c981ae01045d7800f16da00fc026852d0a561a2406486c3089a114409d8bb109664122064c52d0a563f4a02dc4dd038a096a020c52b0a5201040288bb507ce016c1d88b6708322edc0648bb308362d7c603803481930144050cbb700bb144401a404180ba0f945d983e700822ed202ec05d16f202845da810901d22d9c019873b01422ed40078b6d007e013403080c9170e084410c8215172a2e0c5de8b8110f20bb489240c9801e2db401f804d0e7600cc030820d01422ed40748b6702ca1ccc0b58bb301922d8c6318403177a43d410b8b8317020a1c8b240c981422ed40748b6702ca01745bc87350d4e1cc439e803301ee2ec406480ef16be0d249488b7081ef14ac0a440e980661cec02e8b7901422ed439986dd0e621b0439e800f16da00fc026852d0a5603f404b87a50966043c03080e9020e2d8c5c3808316be03bc5ca80f700c62ecc1fa8bb1029311441e2410f80ba2de4084c0df01c22e1c5d980f7172903a60078b6d0f4a12cc01f804d00c2041c5c380e9175a40ac2c48b7081d303a40078b6d06022e545c1828710f245945de82171701041e10c80a3972a4ad45de40a1853a017605180a1020e2ed42548b6700ba48ca083c7350d4e145c5d9810701ce03b45b1927916bd041e28b8bb302d2028c398873d0066003c5b680c917624b145dd40c98e76003c5b6803f009a0fd4463820d00c2038c5c380631729028e1f283e917662ef417e8b9481431cec35f87330ea21cc439e8033001e2db401f852d0a5603245b380fd22d2112c04b82cf010200640838b7102122d7c04180a301422d8c21c844d078a2ec422e847717650426064873b0d7e003c5b68b6722d2112c16780191e3e059c5ca410796ce2d6c0c9808916be46dc5b140c98e621b04019800f16da00fc0268b5b0a5a14ac0b091a901f6042404b8b71011202145b18b5f01ce46dc0d8813b17762eb4260830109762ec45ca8b83176a087c463405d859e1ce4375852d0a5207bc5c082ed1729003e02e800f01562d9a007c05d014e2dc40078baf006614b429580ff019206b45b1803d0112025c398805b04f9032602e800f175e013488284b301921cfc3b48d271762132c5da83e709521392064c05d014e2dc407f800f175e00cc296852b0a521ccc02d8bb509962ec402183dd0d120ec4044808508322d8c2bc8b5e80bb096c028cbb70a162efa020c515177d003e0078013976e144c5df400f8026003c0a18b6716e205745bc4013801e409c5ca400f80ba2e1c00780a7036a004a007c00f1775004e0648b78801f2dc40078bb300262ed41f58041176201440d68b6308a622bc05c4051801e004c1364041801e2ecc0098bb507d601745c380e30a56113c25c814908ea2d8a009c01316e201040f64013801e2ecc02e8b870a56043c72b8eab03662eec8b08bad09662d8c5d8827725ba46c4009404180822de402e8b8700a2022414f405181fe01045bc818d005e003c5d9804d0a5a14ac02a86db012e010c90b8bb08083003c5d9805d170e14b429580a7035e06b45b88bad17762d8c6448277007a02245d88f4b22c21ab407d81070d1200bc5b3400f80822ed4007851716f1003e13981ed05722ec4021805d170e037c0208bb502be0134017818103961b6c39e86ed1776003c0a3929d02ae00945b88b8b010a2d7a007c15f0a5612cc02883c707962ef402f8455040a2d8c5c18221001d0ae69308bb684e7050c5b3818106490106020829c840b14b4102827304ea2eb40dc8b62853f2d8c0dc80c987162eb2020c3f900ba2e1c026852d0a56056c46080a701ea08345b8829f220a42040a184b3003a03ec5b3802f172a) (ReplayFast.packedGroup 6 0x262a024c25f1b21001e08d809f17a6262c04f811b186a067c03882e30326059c02681d100320b3c1738d5f000e490c6b4400782ce03441508277042a001c1568d950a360122026c09f05c6059c06880f301ea44948b382cf05ce09dc6af8215000e0ab4024d1df1879011617180e71e52262a021c4bb1b2100b622d923e801f44940e840018002003c0228dc6801f00040078c8101ae00b2007c00100b2033c0248e990086350c0128bc3001e4afc0458d7f1dea3a7c95b920f23a1003e0008c3101ba00b2000c04900863bd400780491d32010c6a1802519ea03f40298fd900ae0834732800f00a601343a980491d32010c6a1802519ea03f49078e9f00da1b1c01a81670a223a8c74a805b1902039c0008dfd03520e4a02dc0491d32009467a80431a861c7c7a788af1d2100065e18a5d236e3a9400082190011015e007805300923a640218d43004a33d407e814d005e00fc02d405380923a640128052809b003c0248e99004a0134029c3eb07de3a5475280a9046501360218d43004a33d40248e99005e4c4c1068e9f1cca422401a400f80923a640218d43004a33d407e802f1782003c0298057095612940268e9107c2017c35c931302520adc42e87e9042e3f9a02fc02519ea010c6a1814d0dbe017c0e58dc680bf3a7c02f85111d29017e0248e99009a3a4401280431a8633d407e85051d4501360248e99004a33d402980571d3e483c0218d4325621064217843b1d2a30c41f5805f00c235fc02686a70ea64b8c23b8c81089a10e2026c0491d32010c6a1802519ea00bc026931280c303f495e8fc100d9017e024808080af010c6a180251b8633d2029c04900863bd2026c20d21123992024c0431a86009467a80fd029a2f0400780c11b8e0114024804d1e82072c36d86dd0d821adc3d287590966123430e82b723ca399438192b505ae085c752404d80a6013474840538182009475182331d2a09e4024805f1b8e01140218d4319ea03f40a6844f098235ac09d8c810d8e4a6c3a192d2809b0094060827907ea013407780631cc9013602480090422086470785531d4901260608dc7008a010c6a1802519ea0534017803f00923204029823304f20f3474a804d1d461a6c22986af27423f6c05e8419054e2cf471840538182371c02280431a86009467a814d005e00fc02992ce80930124029c04d01463a52026c0c11b8e01140218d43004a33d40a683df07da0f947488ea51d1e0e6c02681cb0db61b043d284b300a50136060802504f24a1c5f340498182371c02280431a86009467a814d005e00fc967868b079a01243608019036e1e949b484b303d501260128bc3236e09e2012c013004a00b60268e94804b004c01280991afe033c0738c81010a3a640218d4302063a8c77a8453107601b2012c0851d320fac0218d43007e00940a8802d1862468c36080991afe040c024402d804a004c74f8e990086350c0a880991afe040c1ad8e8f005a320442786c700933bd4036402d813201840098043178646dc0d8910f1dea07ac0c740259d3e3a640098161041a015c0248c3106b63a3c03d8419004a3a94431802d1d2101ee60380128093083400981610142106420d8e8f00f6399402482ed02ea3a92050c0571d320fac0218d43013235fc08180a108fa3bd421587528143015c74c80431a8602646bf8103002605847518ef500da15b43638ea50e86399411692891d21026699a8012810b03040094061802603040218207002605845e1862b2515016e2b8868a804b086410b8e3104aa37da009cea3062e371c02281650086350c6e38bc302624a441e18025003a03ec6bf80131d2215a4260821d244e3a7c89586c7250e3a543a092c51d1d004e1fa801280a74ad4732404380c23a6490b80851b8e01140308e9900b6057c02180a11d22014c74a83df028e026401281cb0dc61b6c20c873d0e563a3c1cc83c480b7010c0428eab00b50186042805589ba0c5a022c0d9008a30c2021c4b3014202146e380531d2a149407084cb1d22010c1ef80ab19ea00bc0a980552742018420c8745017101560428dc7015633d40a980530a4a132c74884e702be3a54259820d002e032402a808500a614948c3805a819302146e380ab19ea054c029852509963a4474a84b300aa016c2b281b501de0e2202ac3df014202146e380550dc61b6c20c873d01734b7c9548e8f072e1caa055c053010a14942668bc30785014e04280528147142474f409982be02146e38bc302a6399404c8cf481430214050805380a63a7a050c085089a3a8c74a8525089e028a042c0ab01823a640268e9507d63a8c04280a11902114c06481a7003235fc74f80b9083241fc27c40a1810a33d45e1927b014103260428cf502b6074407680a18bb60282042c0c1019212cc74c804d1d2a0fac67a80a71afe03fc7ea920f0a3a0214618843b01d1021606080c909663a640268e9507d633d40538d7f01fe3f5490780dd010a4ab420c80e9a56203a4751804d1d2a3a4422780c9018206b40d7812508ce3a341b08922810b029c6bf8085018203242598e99009a3a541f58cf501fe3f5490786a30d9a03a40d7812502f23a347338365218103a604b8e64819344148ce80c11d4606b40d7920d1d3e14446bf8cf501fe3a640aa8c811d2a0fac06b8453225a02e435786b308321ae43ab847b0192))))) (q (q (q (ReplayFast.packedGroup 6 0x22c04781051219025e1eb80b508ce13540248034811f246c04b87d90d1e023a04bc08b1f56247a047c08f012e125c48e409781160d2c48b891f09ee243c4898fab0fb23df45fe408f8116247c48d808f121a025c48e85b721ca08fc1ac8e27123217e41b590dc812f182c48d808b143e247a047c105011741747a48912810b24fc06189748103118400c831f05020aac73c407b88c2006420c85b70cca0d64042808100f645249da8281055635d203dc07b1bcd02062db8665010a097412b863d08c200648db808100f61064817808b198a317c6d282b51b32048c093803d01aa08540478dd122663f7c293408f875a0ea40f8408b810a020420c8461003240bc9ce874f269502162db866506b2118400c81850f32020620c84612466020203dc41908c2071403d8081a45e04dc09a80731d6d01ee2db866506b2118400c8185264101c683f8208807300e417a404d8bee0132032c63f0221018600c87be80bf0554325405d8c8219c202dc075052d014e284805c808f13fc276404386463bda01fc83f1da500a66c1819519f5009661c819f19f5008e7578d471d5a360c1458eb4802b16e431f93d5002a00448db401586964f02003c007004a00548db8bc50c8218fc92c4015800e00a412b803f0092014c00a8b7b07162e3200ac043000e00a400c803f009200949b48461011604fc0a0801500be016c3028023008d017e23086290d0a148202dc0070052006401f80250092095c08b860705be343a00ac04908c24a6c04584c722c2133400a8ce7081e40041d284310a4640fc3424053800e00fc01480190092009412b855f18e100fe0038029004a06f401f804304ba37e404580e504ae38cc6a28bc50032045c16781cd00a6016c02f402380460b14098821b062a2ffa02dc4b3178a01340238cf903a61e948a9878a807f00fc01281bd003211840e680431f7a016c18a821f0d0a386c1808d4880b7001c072808b003200940de802908c24da401f804300a63ef40e2825d067e027c17d811b034a1b643e990f100b30da42fa40538bfe181403284db09ae145c028403f804a001c00c9369247e014c01f804280a700940de80070052094494d85b9178a0a34029405187360e82014c007004a443c01491b718d63aec5dc4029800e009488780590052016c028863f07762f1202dc00700b200a491f8049004a443c23185cf0776014e02184d50a323aca028d29b247e103400c81170b72022c072823d04c211fc0e68fa11f8a010c6fe808f0d560142014c061000e4a6c02480290b36016a014d29b0b7200640298117011612bc014840f00e23cf4315804280e30064163824505f207f48444061800e4a6c2ca859700b249ec02dc1cd003216e41188f3703ea010a02cc0250dee0a12029d063050e0b1201fd2ab07750096003808b01ca016c00c81b103721184711805306fe001c94d802500b606c400c85b905120a3c01f8267050a0bb46d981911cbd00fe003802500b606c494d81b900c2031c2538c5d05120a4400c825d007e0164696818d19460ba469e405980320b3c02c8da51ba237646cc83e501c60aa40a68db305d2331202cc18d00320b3c02c9113199e0ba46f940598dca1b0402c403f9bda37fc69a8d9d1c2a386410a80df007e053c96b86c700b301642598d1080c3001c02d81b10032078423582e91749016e79291b6804b001c04580e516e646dc00c81b103721184012805380220332012c00716e646dc0d88d57037234840a7803f0032388c94d837f14263c241488c5d094e35a462c8d61058a361408e8d89042203ec96b80590d8e09ba003c007004a018400c805300e2092202cc05b00b1014e0308007004a039c38481b11b0234840b083011aea014c6b04061800e4354012800704920184038c2e91ae90186012800700c200748108d7480c3001c09a800701f600940a180612222001a030cd211b1a147c075845d0196361c22683c8804b001c01282491f7200947e5405b893607fa02cc30703fd0096012800701ce05848754057918a2792012c0570092001c02c8057004a2d840a1805b1e2d015e02c8057000e018410f912e80c301640128fcb000e039c0b0851903a2006408b82e5008601842fd860109ad01860b0804d00bf18ac303405987a2001c12480e700ae087c0b18f2924ca0064176912880af001c02b805902c2017c03082ed24860992030c3d100bf001c02c805705d2012420a8e6880b70b9408b846102b21a14021804d10b50166003805704920ba47e5405780ae0c3c7e5405780ae001a012c007184631140cb802500ae0ba4743405782c2039c312404d8bfa4a2a022c40318b5001e00382e301ce01240268045036230d4180898b02ce014c608819319a10136651819317d5010e00c8e2303d5001e6578bf50236027c1718193000e039c0218c35009a3484180898b1ac2059c029d12710fd013608d809f000e0b8c024c0e7035a3b6a021c2e303620112003c11b013e0b8c0c98bd3000e013402b8d2100a64a8c02185010a2e0122021c1930236027c171804d000e015c69080430326046c04f82e3009a001c02b8d2102ce067c03887871abe2f4c06887a50d8e43cc8ef8d9280af06bc04b40438326010a029c1930236027c02686af0d8a1e94259805300861402029c11b013e0b8c88c8f290a320dca026c11b013e) (ReplayFast.packedGroup 6 0x48cc29040cb82e6140a064c6690c1646641af837906f6417404d816f073e0a9c788892a81870f5c05a903b08ce13548d6826c818308a44fb40bda0fe0c3a05dc40512ad02e61b1830e815f24ac3dc892c81530c3c1af9369010f0da40be40478152006433480af008e117c4d6922513a5011e00c80a9008e20f41d380af0b6a128405c89870cda1f6c3af808713a502e620580a8815f006433480ae808f00640548669008e02be22f899a808f0d3402380190cd2117c4e340a98032018405480af133a011c4e440af8152018400c90f10d2a1f1c7768fab138d02a600c90b9015201ac2ba8877134e260c32091b4815300644ef8187135e19042e5823f04fd02163b2900880eb00644d589990b0a2742038d1cd1bad003e0b3800e80a30064045404f801e00649c5939d25b6013c01d813700a201c402e859880d32d3c0188b5480bb00646974051826e00ec00c81d1273a4b6c027800f271603d407380090b323a1c67480c11cf631f4614850d1cda434c7448e811cde114c1f582770486151c20d8d9f043208547398e8b03b237d201dc513001e3a0c289800f007639a400c938b001e4e7496d804f03a2039c07a80510a32144c01d805d0ee601a405384b31a7a339473b8c271c4a1e9436386b118ee114c13b80ba80d300640a28ce51cee31dc6138e7d1a7a114c95180fd09763c1c036405d80320174034898b0266042c2e584690b3a0cf492c8e6880d30064089405d93163c5c099810d27c500ee00c851300a24e7496d804f001e4e2c02e80190a264b6c8378685242200ea028c019273a4b6c027800f2716417403485130d060144869919880a3014472f406980324174289939d25b6013c007805d826e262a028c0130241003e00c800e809748241fb403380ea456c14283248037211c27c8325050a05b400d898112f626144c4897f091e08d200dcc7f0036066c62f8d9d04ea369200dccd919a209d46254005802600148d5823f067617fc165802b012a06c402e801b1c46006404585170a324434019811900d100ce286851900663a1a00dc0ed047e16e405781d50a2e099c00d8f430a1a012c028855c80bb001411f833b0bf2017486f85131df1017611f802b012a06bc3d480051c4600641bc833b0bf2004c32085ff025e01742dc8267006602147988964810b3a0c21d85131a3602a2034c0bd0109017611f802b012a06bc3d480051c4600641bc801300ba1d54054405d847e1ea47118019047e0cec2fc86410bfe04bc07680b309f202a4010809f268d00ce0b387d6805708fc002833b059618142fc8e232356004c96d802b006616e405781d50876099c00d92bb00ba030a019c0050056144c88684f8805708fc002833b0c0a17fc1659081002603b40e8816909ae4e7496d8641236e3ca42fc8e23025e46ac572802b04024d5c2dc83bf0172146c08c80331d0500ae11f8005067617e400986411c4617fc09780ed03a205a457286050596420426b939d25b6025479491ab0b66099c015851b049e0324057843100364aec02ec54d19cd00ae2d991b706be147403480b31dee008433b8f43076e00ac1c2822b017e044c0ef805c80d302bc0344005812a004c07681ab000a08fc3d9913f195220d40658513018648443424005812a06ac00980cb0a263ddc28d80ed03a205a40a5913f195220d49ce91490b72106491a823f0f66190495f808d0cd23e3466f86770cea1a0c8b2843d0626313c061853d040e4b940198c79000a3932019cb9f0125001606a80cd005e00cc00287cb0b26340482c8cfc819b03540ee821307461d4c0668275019e1c0404d80931891033670281f908a2114c70b40cb802603b404a81ab03a205a411f8641229203342e480ca819f09d4117834d06a227f2049c0930501032e320823f0026452404a81ab01da07440b480cd0f663d0c06540cda2f210fc28e40cb802602540d583850c824afc7934095802603b411f8641221e4da4188808d257e1ecc165818b0fda060c00c822f04f6004c8878641257e03b411f87b303164da404683110596060c00c822f0fda144c04a40c989f23a1a025c2270095030e96d8100817b0d3c00040b9864a0184000405d94c62bdc57c876d15f5004e05c80c9106a08fc06185ff06760cd405e805d019606ac34280131b720e3400440cb8172032441a80bd00ba163c20b90530d0a00242458e8925de0c3407388bf08d239ec63e8e8b08a617744e340c984ca414c11f80c30bfe0cec19a80bd00ba1a1406482270ae6436418b81ab2739032606580bd047e017434280c30bfe0cec05c841720a6099406086851d12122c17f80a71a7e3a1c286808b1d02032485491e8819702f411f805d0d0a02e406185ff06761dcc24540c3818602e405e805d082e414c13286410a8a0bfc71182c306421a1499a831681930d3c34280008187414c1328417017220d417f854481830004614819f19d102e65e89089017a2f4402e8685017102f631380388173463418b4039882e02e41bc826520a63e348b28039273a4b6c2b993dc8073105c33c80b9047e0d2c132837906be3e348b2826b0c8200e41e1826d064a4f7c6218227258d00e633c834b00720c9205cd1cf062102ae25a85f481530eac4ac40a39e7644f419d40a18a52186c15b931a813f1cac1db83f90a39026601a8526811f0f5c05a84d48117)) (q (ReplayFast.packedGroup 6 0xf400f8003003602e4000808b090a017c05e8ce880bf2e9c16882d5270637d43db8e8523ce18c202ec02b06c6006c00c84330056006c1b1807a80af00ac01883630006006c18f807b008900ae01883630006006c1ac802b06ce01140408483003220a44c989a5104a274403982ee808b022c49289550ff61ff403282ee80570d642db804500560d8c045801f0062017400d92251da20ebc1518923031e025c330402b803e01141b18359000601d42d5802b00ad01161ac803106c6000c214805f06c600644c78031244a011202fc08b12421fcc3fa805f05dd00c600f800306c6079c018801913dd017e43e8faa80bb02b400d846c808b0d8c00c801f008e268201ec01b06c60332015c3ad0c32158c038401f807a006c19c818520fe01a4001805f0906007c02e8077047600ac0428091006a0a942eb88bf008a0e048d74091951232f2042c25700f711940004077803641fc2418281007a0ce400f8077024e110418e407787060614659836d113a33ea034c0ad00bf00f400d83390036118401e80030502017402f801f00f626d200fc01f12d9017e22f8f2a80bb0a0403483b5150100f601e8363003225b201ec00306c600644b3806512d1007e02f891680070d8c00d902f090613dc38b83590006006402e803d003e26c44eb89e9133e0db4042401f803640bc27b8483003e1c5c1ac800300ba006401e8073134a128c4c64073803216f4039828113260aac05b4073803201cc5c4899680e700641b28127070233ea01ec01906ce26844c789b502e610d2001c01b0e2e0d6481784f701160c940018367128248944904003803e006c81780ad09ee187c38b800300e601dc9588467253600f48d382f307fa43b4710403d803e006c81787170c3e13dc056800300e600f41174077803e006c81787170c3e13dc056800300e608bc83d803d84a60a9c01e40738476031c23392b1243641ec1298553053100ae2aa800f0b31007e00f802b003640bc27b807300af006402b89d3137226b44cd808513c901ce4968957244a022a02fc281244a24a2015c01b06b21c5a00fc01b205e120c30f87170b5e2cc45458977003201741ac836d024e329c9348d0b001e00d200dc01b057600ac00d801f002a22e200fc01b0136068c00d801e80570d8c00c401b86961184187802b00be006c9088637002a01cc4b7895712d2331c294848f06d208fc423880d0142217426e84df040615845cf8961037e4c52039c34b08c20c3c015805f0f3500ae1a58461003600ac4cd401b80360d2c02f9211002a118477c80770546117c039407788c20c3c77c86090bf217dc2f985b70b7a4844572823f217e48bc1af90dd1ec21f6c11187070f0a137403b80bb0f822e7c4af81bf09a501de230922f0b6e484422f878f03ca3a147858b9f14e101ce30482a3003226ac2d185631bd601c2032c3690f71017e1b18015020a017c00c865306960194713892c80cb194c1a58e2700be006432b8653067e00ac7d587db06d21ee4322892a80bf0d2c00a805f061e0e040e3405f8ca60d1a01ec34b001100ee0e781cd1ad206b47268c6d007a002428d85191c8a392406b845303ee1abc359875708de13741f5851d08f61ae47248cd9005e055407f869b00ca38f49be805f02560b3c01d4065841a005c1fe856d1c9d018600a868480a30d44192403986aa000201bd0cd16b100ce16280c480570d8c028401f802a130a00dc105002b19a400a801b10e2006c334809b002a1a0c0bf8361057a182c1a2864d03ae3e9c38787270f6e0c146cb830b071e0e44317821901be0fbc34e91d1046e229a00dc683002219a404d801523320d7c1bd801b15662ac4305839f054e169401b9331073a4d0452893590191006e3348683002a026c8cc837b06be007c00d834310c1007e0b782410b89006e2398177156500568cc83790cea19dc1a58683002a006c1968325003e0c3c0308e5e803f0cc4196837906ee18fc08b916b003e00e419080cf04da460c87692fd0182070200fc01f03a9006e00a801b04da05c41bc83770cee0d7c1a586830c7e00ac0198988805711bc31f802b13e200ce1a8823f1c460c3c0398e5f04c60f52015c2a70b8200ac01982591c460182019c7290606388c4ce402b8c160d445d4401b82e200541bc83770cea0d2c31f866901360f0c4e98981050a0b8c1538257272500561bb8379173a0054196802a802b006c1bc801525b6422428c867500ca0c94027815b09ae0d2c33480331d05019600d9233002a0de428c851b0cee0d2c2fb80650c0a4b6c844939d0c7e0c944c58077047e0cea03bc1e304ba098c048854b0ae635d45cf8e7d1cee3a0c69e84431be1006e1bc92db211219d431f8117003500ce04d8092802b19d400a8379022e4b6c844863f003746e41aa8834802b146c03b923306f24e7434180150cee146c79785190cea00e41a59105003639f47418b9f1a7a12ec4a8401b8cea1a0c00a803906ee19dc1a5804f21da034400d8033131501de1bb80c280e73f2c192403386ee08fc31f826307aa3bdc03b807301da09b406184ea80370d2c341801501a20de41bb823f0056004c8d5929b108e006c019820a81a30de41bb823f065a00ac009929b1c5e04648b2801a819f0b0c1aa8e23064200ac0098e2f04d900e61bb830f22324c3c1aa8e2322b600e2066d1110906) (ReplayFast.packedGroup 6 0xc640658324808b182c020c003008201840328092808303343b08069064a01043838d03012d010604983690fb63d84001403f80ae02ba01bc13906aa00dc09c803f00061d84032805e807f08bc00a8085003200e61aa8037805602ba00acbdb006e08bc001803901b600543858496802b0054057835512f6340c4c04039806e08bc33484e3012500de015804f000619a4049803f0c163ccc45140118c020132001c003010e01040228037000600540089195009e28841208aa4806f01140158059009e19a401c80370006011c558935111b9016601c80370006255c34a8b30809f189c8e34047806e274c51691951661011601b89d2808300dc5984039850200de0018037010e026c82e89f2806f00f4001803712ee00e400c4037810e000a012c0250001000e0158047006e010402c8003008a01d2020c04700b201d403b85c3000601041b4804f1d6a3a2418b81ab1c460c3a02cc0370c52035c8e38046808301c4020807709fe01d4023919906f2035a020c037008201d4023802b019e0116022808e809f1374111860f00b101160228369035e1002020c011008d00de01b8047008201d427180ac808319a4023800d015900de020807500f601cc1b7803700e20cac0564041808e004403b807300f6012c3bd8070807f19a402880928063113422a904b1ce900a692780a51aee020c8158c7c804b0074200804a803b00746e681910336360c67d8cd51cdd007600e81671cdd007600e8025067e013c8328255006200a403787128063014419f801d009e41941a1938b1d6a466405c80a109fe02dc0068bc7009a0ef2012cc39004a06740cb8dcd266a360a00ec33f1cde0e246e68167003a00c4027802505da0992018c01d1cde0cfc05f803e803b007419f83891b9a39bc004805123321204832804b01720d0c75a80a109fe02dc03982a71dde0e7a00ece6f067e0e246e68167009e022c737833f071237340b3804f06820cfc04a8040802740ac00940058a32016c00280010186016c002801d01a200f40b481cf059a21fc112930700620dfc0d893ec803b139c9ce801d0095001602d8005047e03cc03192390586028a02dc03d02d2016c07980631f46139c1aa804b001a442202dd089047200f428c850d0a2e0c3c1aa92db00620d7c025800d07b2035c683806b093100c628c850d1d664b6c03e803d0a1a05a41dd80a9059200c402d40d181e6449c0314093807a024a01fc03f009502fe9b4804a816b014487840af80a20002043c3690c16014489b935d072218c40e284dd010d01ae30580510c921f4c34987cd0f0a1c4443b806b073e1a542598329027a2a74435886d0aee18bc31880af180a0b0410c84e10392404c15f403980a200ac01c8d0681670d548de817a815f01448bb409f8032012a043c02b062d01461a8834f010e022c19f805126de08bc3b0809f0cda1f64347906712ce0d441a7808701160cfc028936f045e027c33687d90d1e419c711816d0ec221144aa409f867e0144043834f06a2022c3b0936f045e027c4b9936b12ed027e04383510c4e00548e38324810f0d44025c03d020a010605a804b008224b2025c92d009600f4498404b9dfe02d2020c3450c160104045803d010e02e499d9359015d010616780d0807f2f44025402193d200646dd824726d1007600681eb0a32296a007c799007e1e6416980ed016600842ab825d04ae002494d8d95193637ec06a8215003a3b8c007804107b60f9c1db8ec6808334647718155005e4a6c64d8c510d1615ec7e69347225a010495880be801f0b3c0078e86803b1e642ab825700120b4c12e80ed016637ec10a929b1936035468c802f1b2a3ba400e802118a2145c3958edd1d8e0f940fb86af0d3605346a493cb1d0d00fe25980d905a603b405980210aae097412b80092536314404f83d31d8e346464d8dfb01aa085406e8d49007e3b8c9a383e7111500fe6ca84b305a6145c265803f1db903763d2814d0d8e4b5c9318edd0a2e3b8a06ccc070a42148c0b280f124810346068834f0169006e7338521034e006c6ca4037857a01ca001c003006d02ae00180aa81af000c23940d18006209a067c00321990336001817e8193000c2fa40c580063712061c0030de903060018412801b000c00640bd80062ffa05dc00321a502e60018492816f000c55340b5800624ba056c00312e902860018ac4812f000c4ea4093800627d2048c00312f102160018a4c8103000c569407b80062d0203bc003162101d60018b5880e7000c567407180062d32034c0031339018600189ec80bf000c522405d80062b2a02cc003165d015e001835c8077000c27c401ba30a3ba40d68c9b0966006c02b851d01ae114c0fb84cb0d5e1acc769872f0eae0f7c96e883f08ee0e5c7638419013d006e75980590036145c28d81ad02da073402782cf1dc6326c68c879901fe055412b804100764d1c06a8277025a45bc5ea401b8a3605b42ab81cf246a01645eb867d0bfe226c00d405981523a1a02bc02b1db9011e00189f0808b023c05a8f8921b604fc1368221038100f600a905c806310e4003402b8006018200fc00300b1004600180108037000c00c808b06ba00044138e9c80071e7c1b1801f006200ac00180470116006c7b58ff1244a0b6a001c02b09ee00c41b1800300360c7c04080448057015c1b1805d0056))) (q (q (ReplayFast.packedGroup 5 0xb3419f8e11052a09ec01b80c108f20cda007d05d001a00c43158517039e073400c805300361804302849d093e004444d800f0f32019c2138437008607cc37485cd005a157420884cf0065006e006801b09ad00c682e800d0a2e0064029801b0a2e4f8c88d84d5093e0fcc10d82cc803706bc00d402980ba1ee40404027878646e418b4025888e000a011c00b0095004e005803e800f0104003850d0a2614442598d831a8e3abc0118ead020601b4361803b1f9210640098cfb09522d74754843b1871004e28980251f7239ba003c0390386002c003804a8017013401c80190026009c005804e8027004c02b803901b6013400c800b061e19041388ebf005631f44678c29005200c437991b50562456a018c271003225942598031039a04cc67480a71a7e1e9436386b11e9639ec0298e8680530134005801300560c3c01c801904e231f44678c29047e443c12b829a8027015c01c80db0016013400c830f005201240098027018e011a027c30f00a900a601c804d0032002c1878029009e009c02ac02b1cdd013e02b803901b6002c0268019061e4ec4023c965005600c618b84e709d20abc0ed402980ae00e406d804d0032002c187823f03520cf40098027018e259488d85190a1a3a1a009c047001700e4026800b1e2e0c3c02b83190032004c01481ab02c204cc07d802b1aee31f469f808902f21b4436986c50d6207dc73d85171d0212ec036402980260134197800a8027013400581b10056444418b400b86be013402c808b0072036c1ba8037001606c4001802b009e1704308805505b1002e01c805900ae004c026830f063200a40dd805f00b6015c026830f00560c5c6dc803110be002a02fc04d061e017a014c1af00b600a402fcc7d069631da02dcd77069635d2014c08900520d2c28d8e7703ee1ab4367817901fe3392014c08919d234fc07f81790da21b4c36286b10f4a07dc25d8e7b0a2e3a02009c029036e004a014c04d01760c3c01c81ab036a302c1ba803700b20134045830f005636e46748c7d00020b540698ccd1bea1b748b28fc91c1609d40048255005230a202cc04d003200e202bc02b009a0c3c744404fa6620242009c32d0c8246dc009404d80560d54001804d06aa08fc79d8e2300720dd404e404d847e3cec004804d06ea00e2026c015070a0a9c01b404780561002022c003019200fc01580af008a15842b180b2808b032405a81e90f9901060de8038807f027c01cc003007200fc00a80470846275a01fc02b008200fc01cc0450072010400185a50c1642c43e687850c5e1e542b08840808f01040288efe807300e40204045808201141b082bd0ede) (ReplayFast.packedGroup 4 0xd54002800100260ba4022800f001a021c00f83530c1e465c99d4005800a002c01c8009007a005c1bf803b001e1bc4010848f0036006406488d1016d008606280870041006e0058005001200e40f58017035e00f401d803f0a1a446c44d833f0832003c0d881ab06be0714259848702e61b546918cb318aa15bc0d04017801600f400b801f0033021c0224017800a00242868eaf001a3ab41f58cfb005e0554005803903d600f40e78bcd096600ec00784a9023e3aa421d8d331872029c0d48c9509aa351c6288dfd041a404a007d0a3010e02aa004c005001600e40f5803520ba003c273803b001a2f3400b83bb055e00240ed838b0472093200bc03f001a0ccc7ac820f0e2602340588115002e0acc7088540801f002c01c81eb000a00ec2dc803509ce00345e6800f0aaa15940db8c9304760abc07c8024801f002c01c803f03d6001401a84e7007600345e6842d087602c483e837f0462003c8b880bd10fe4dda007c53b0b9a4642002c00d0a4614740028e86801b00e40078317003201e40064019801e0c5c00c811700a613a4315802d252247745f3825d1c5e45c400d800b00ce112437485950ab100b61698bcb0785006e1ff929123ba2f9c8b880f110fe0bea007c517003241740068031001e06ac05381a92236135499a83f31136)) (q (ReplayFast.packedGroup 2 0xe40f5800d179a003c004915f0022002c0b98d950a1a4f8a005c3190041001e1bf83bb000d00268c2800480030014000800b007207ac0098117001a2f34004800f8c7e18a4945400980a2004c19f801f003a00a41bf91cb237a0ac403f4001800a004c08b80010c7e005401c81eb0c52009a000c0130002) (q (ReplayFast.packedGroup 1 0xc6401f803903d6045c5e6800f22be002c04c85230076139c2dc81bb0082001c11d8f09052608c417882e904d22eac21f400b800a000418c803f022e) (ReplayFast.packedGroup 0 0x11800300560024002800d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30671 : (runProg 6 (evenMask 217) (s30671,get4 s30671 0) p30671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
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
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h28 h32 h46 h60 h64 h78 h86 h91 h96 h106 h109 h111 h112 h115 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u48 := (R u112 Z2454 112)
  have u51 := (R u115 Z2613 115)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u113 := (R u121 (R u117 (R u115 Z2544 115) 117) 121)
  have good : Claims4 f s30671 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4015 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z914,Z5223,Z914,Z914⟩,⟨(R u68 Z1863 68),Z6784,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z2940 121),(R Z7577 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z175,(R Z4407 u120 120),Z175,Z175⟩,⟨Z1157,(R (R Z5393 u109 109) u120 120),Z1157,Z1157⟩,⟨(R u112 Z2061 112),(R Z7000 u64 64),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3263 u111 111),(R (R Z7726 u28 28) u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4775 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u27 Z1358 27),Z5723,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2418,Z7147,Z2418,Z2418⟩,Z3550⟩,⟨⟨(R Z646 u78 78),(R (R Z4927 u15 15) u106 106),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6361,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2728 53),(R Z7366 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4076 u15 15),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R Z5264 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1949 u46 46),(R Z6830 u28 28),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2979 121),(R Z7637 u28 28),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z230,Z4546,Z230,Z230⟩,⟨Z1182,(R Z5534 u109 109),Z1182,Z1182⟩,⟨(R (R Z2131 u106 106) u109 109),Z7046,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z3359,(R Z7766 u111 111),Z3359,Z3359⟩⟩,⟨⟨Z452,(R Z4814 u78 78),Z452,Z452⟩,⟨Z1464,(R (R Z5762 u106 106) u109 109),Z1464,Z1464⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z7184 u46 46),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3596⟩,⟨⟨(R Z676 u46 46),(R Z4967 u15 15),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1698 65),(R (R Z6517 u28 28) u46 46),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2753,Z7424,Z2753,Z2753⟩,Z3828⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4205,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5290 u109 109),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1971,(R Z6877 u64 64),Z1971,Z1971⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7666 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z317,(R (R Z4634 u109 109) u120 120),Z317,Z317⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z5560 u109 109),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2207,Z7076,Z2207,Z2207⟩,⟨Z3422,Z7806,Z3422,Z3422⟩⟩,⟨⟨Z532,(R Z4848 u78 78),Z532,Z532⟩,⟨(R u32 Z1501 32),(R Z5812 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2606,(R Z7253 u46 46),Z2606,Z2606⟩,Z3645⟩,⟨⟨(R Z756 u111 111),(R Z5003 u15 15),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1765,(R Z6567 u64 64),Z1765,Z1765⟩,⟨(R u53 Z2810 53),(R Z7449 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3864⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4305,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1121 86),Z5362,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2016,Z6959,Z2016,Z2016⟩,⟨Z3205,(R (R Z7694 u28 28) u111 111),Z3205,Z3205⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4735 u15 15) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1317,(R Z5671 u106 106),Z1317,Z1317⟩,⟨(R u60 Z2256 60),(R Z7120 u28 28),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3472,(R (R Z7843 u46 46) u111 111),Z3472,Z3472⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4872 u78 78) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z6016 u46 46),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2666,(R Z7328 u46 46),Z2666,Z2666⟩,Z3712⟩,⟨⟨(R u65 Z854 65),(R Z5028 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1827 4),Z6739,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2881 u64 64),(R Z7482 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4026 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u115 Z956 115),(R Z5227 u109 109),(R u115 Z956 115),(R u115 Z956 115)⟩,⟨(R u53 Z1879 53),(R Z6790 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2946,(R Z7586 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z186 1),Z4418,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1163,(R Z5413 u120 120),Z1163,Z1163⟩,⟨(R Z2079 u120 120),Z7009,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3319,(R (R (R Z7731 u28 28) u64 64) u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),(R Z4782 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z5730 u109 109),(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨(R u112 Z2491 112),(R Z7151 u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3568⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4935 u15 15),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1609 32),Z6457,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u53 Z2734 53),(R Z7384 u46 46),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4083 u15 15) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R (R Z5269 u106 106) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1955,(R (R Z6838 u28 28) u64 64),Z1955,Z1955⟩,⟨(R u121 Z3037 121),(R Z7641 u28 28),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z251 u22 22),(R (R Z4574 u106 106) u120 120),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u32 Z1200 32),Z5541,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2151,Z7058,Z2151,Z2151⟩,⟨Z3376,(R Z7775 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z461,(R (R Z4818 u78 78) u109 109),Z461,Z461⟩,⟨Z1472,(R (R Z5775 u106 106) u120 120),Z1472,Z1472⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7195,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3616⟩,⟨⟨Z733,(R (R Z4971 u15 15) u109 109),Z733,Z733⟩,⟨Z1723,(R (R Z6531 u28 28) u64 64),Z1723,Z1723⟩,⟨(R u53 Z2758 53),(R Z7433 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4214 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5308 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,(R Z6883 u64 64),Z1975,Z1975⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7678 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z328,(R Z4678 u120 120),Z328,Z328⟩,⟨(R u121 Z1279 121),(R Z5573 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,Z7080,Z2223,Z2223⟩,⟨Z3428,(R (R Z7816 u64 64) u111 111),Z3428,Z3428⟩⟩,⟨⟨(R Z544 u91 91),(R Z4853 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1507,(R Z5826 u109 109),Z1507,Z1507⟩,⟨(R Z2610 u113 113),(R (R Z7289 u46 46) u64 64),(R Z2610 u113 113),(R Z2610 u113 113)⟩,Z3675⟩,⟨⟨(R u32 Z772 32),(R Z5010 u15 15),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1790 u51 51),(R Z6685 u64 64),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R u117 (R u115 Z2843 115) 117),Z7455,(R u117 (R u115 Z2843 115) 117),(R u117 (R u115 Z2843 115) 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4376,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1125 86),(R Z5369 u120 120),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2027 u111 111),Z6974,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3211,(R (R Z7701 u28 28) u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4741 u15 15) u78 78) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1326,Z5696,Z1326,Z1326⟩,⟨(R u112 Z2275 112),(R (R Z7127 u28 28) u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3491,(R (R (R Z7850 u46 46) u64 64) u111 111),Z3491,Z3491⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z6156 u46 46),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R u60 Z2681 60),(R Z7339 u46 46),(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3726⟩,⟨⟨(R Z885 u22 22),(R (R Z5035 u15 15) u109 109),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1834 4),(R Z6747 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2918 57),(R (R Z7487 u64 64) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4042 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),Z5234,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),(R Z6814 u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7601 u46 46),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u65 Z208 65),Z4490,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1172,Z5523,Z1172,Z1172⟩,⟨(R u57 Z2091 57),(R Z7021 u64 64),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3337,(R Z7753 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z427 65),(R Z4788 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5748 u120 120),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2495 112),(R Z7162 u64 64),(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3575⟩,⟨⟨Z655,(R Z4941 u15 15),Z655,Z655⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z6491 u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R u117 Z2740 117),(R (R Z7392 u46 46) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4106 u15 15) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1036 53),(R Z5276 u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1963,(R Z6847 u64 64),Z1963,Z1963⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R Z7651 u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4586 u106 106),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u86 Z1211 86),(R (R Z5547 u106 106) u120 120),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2161 u46 46),(R Z7065 u111 111),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3386,(R Z7792 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4825 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1485,(R (R Z5785 u106 106) u120 120),Z1485,Z1485⟩,⟨Z2573,(R Z7201 u64 64),Z2573,Z2573⟩,Z3632⟩,⟨⟨Z739,(R Z4978 u15 15),Z739,Z739⟩,⟨Z1735,Z6541,Z1735,Z1735⟩,⟨(R u117 Z2785 117),(R Z7439 u28 28),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4238 u120 120),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u86 Z1110 86),(R Z5330 u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1984,(R Z6916 u64 64),Z1984,Z1984⟩,⟨Z3196,(R (R Z7684 u46 46) u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u4 Z335 4),Z4689,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1294,(R Z5583 u120 120),Z1294,Z1294⟩,⟨Z2235,(R Z7103 u46 46),Z2235,Z2235⟩,⟨Z3445,(R (R Z7827 u46 46) u111 111),Z3445,Z3445⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4859 u78 78) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1516 32),(R Z5837 u109 109),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u115 Z2648 115),Z7297,(R u115 Z2648 115),(R u115 Z2648 115)⟩,Z3690⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5015 u15 15) u106 106),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u115 Z1799 115),Z6722,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u117 Z2847 117),(R Z7464 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4382 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1129,(R Z5376 u106 106),Z1129,Z1129⟩,⟨Z2033,(R Z6982 u28 28),Z2033,Z2033⟩,⟨(R Z3235 u64 64),(R (R Z7708 u28 28) u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4747 u15 15) u78 78) u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1331,Z5707,Z1331,Z1331⟩,⟨(R Z2319 u46 46),(R Z7133 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3503⟩,⟨⟨Z607,(R Z4892 u78 78),Z607,Z607⟩,⟨Z1568,Z6253,Z1568,Z1568⟩,⟨(R u115 Z2696 115),(R Z7344 u28 28),(R u115 Z2696 115),(R u115 Z2696 115)⟩,Z3733⟩,⟨⟨(R Z890 u22 22),(R (R Z5052 u15 15) u120 120),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u68 Z1848 68),Z6769,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u57 Z2929 57) u59 59),(R Z7513 u28 28),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩,(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4056 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z5258 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1924,Z6823,Z1924,Z1924⟩,⟨(R u57 Z2954 57),(R Z7619 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4514 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1178,Z5530,Z1178,Z1178⟩,⟨(R u57 Z2102 57),(R (R Z7031 u46 46) u111 111),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3352,(R Z7762 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z436,(R Z4793 u78 78),Z436,Z436⟩,⟨Z1447,(R Z5755 u106 106),Z1447,Z1447⟩,⟨(R u112 Z2499 112),(R (R Z7169 u46 46) u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3591⟩,⟨⟨Z663,(R Z4946 u15 15),Z663,Z663⟩,⟨(R u1 Z1663 1),(R Z6497 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2745 117),(R Z7407 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4118 u15 15),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1043 53),Z5283,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1967,(R Z6855 u64 64),Z1967,Z1967⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7660,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4617,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1242 57),Z5553,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,(R Z7071 u28 28),Z2194,Z2194⟩,⟨Z3415,Z7797,Z3415,Z3415⟩⟩,⟨⟨Z493,(R (R Z4841 u78 78) u109 109),Z493,Z493⟩,⟨Z1497,(R Z5794 u109 109),Z1497,Z1497⟩,⟨Z2585,Z7230,Z2585,Z2585⟩,Z3639⟩,⟨⟨Z748,(R (R Z4998 u15 15) u120 120),Z748,Z748⟩,⟨Z1761,(R Z6556 u46 46),Z1761,Z1761⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7443 u28 28) u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4266,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1117 86),Z5339,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2000,Z6934,Z2000,Z2000⟩,⟨Z3200,(R Z7689 u28 28),Z3200,Z3200⟩⟩,⟨⟨(R u4 Z345 4),(R Z4715 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1311 u28 28),Z5661,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R Z2240 u111 111),(R Z7114 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3458,Z7835,Z3458,Z3458⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4866 u78 78) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u86 Z1535 86),(R Z5871 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u115 (R Z2661 u113 113) 115),(R Z7304 u111 111),(R u115 (R Z2661 u113 113) 115),(R u115 (R Z2661 u113 113) 115)⟩,Z3697⟩,⟨⟨(R u65 Z840 65),(R (R Z5021 u15 15) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1813,Z6734,Z1813,Z1813⟩,⟨Z2869,(R Z7475 u46 46),Z2869,Z2869⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4398,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1143,(R Z5382 u109 109),Z1143,Z1143⟩,⟨Z2053,(R (R Z6989 u28 28) u111 111),Z2053,Z2053⟩,⟨(R Z3258 u111 111),(R (R Z7720 u28 28) u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z384,(R Z4770 u78 78),Z384,Z384⟩,⟨Z1337,(R Z5715 u106 106),Z1337,Z1337⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z7141 u46 46),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3540⟩,⟨⟨(R Z620 u15 15),(R Z4903 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1595,Z6309,Z1595,Z1595⟩,⟨(R u53 Z2724 53),Z7353,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3739⟩,⟨⟨(R u86 Z897 86),(R Z5198 u106 106),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1857 68),(R Z6778 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2934 121),(R Z7535 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4008 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4016 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z5224,Z917,Z917⟩,⟨(R u68 Z1864 68),Z6787,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2941 121),(R Z7578 u28 28),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4408 u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1158,(R Z5395 u109 109),Z1158,Z1158⟩,⟨(R u112 Z2065 112),Z7001,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u112 Z3293 112),(R (R (R Z7727 u28 28) u46 46) u111 111),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4776 u78 78) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z5724,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R Z2422 u48 48),(R Z7148 u46 46),(R Z2422 u48 48),(R Z2422 u48 48)⟩,Z3563⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4928 u15 15),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1603 u96 96),Z6409,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2729 53),(R Z7369 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4080 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),Z5266,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1950 u46 46),(R Z6831 u28 28),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2981 121),(R Z7638 u28 28),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z237,Z4548,Z237,Z237⟩,⟨(R u32 Z1187 32),Z5536,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2138,(R Z7049 u46 46),Z2138,Z2138⟩,⟨Z3372,(R (R Z7767 u64 64) u111 111),Z3372,Z3372⟩⟩,⟨⟨Z453,(R Z4815 u78 78),Z453,Z453⟩,⟨Z1469,(R (R (R Z5764 u106 106) u109 109) u120 120),Z1469,Z1469⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z7187 u64 64),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,Z3613⟩,⟨⟨(R Z677 u46 46),(R Z4968 u15 15),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1703 65),(R (R Z6519 u28 28) u46 46),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2754 53),Z7428,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4206,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5291 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1972,(R Z6879 u46 46),Z1972,Z1972⟩,⟨Z3158,(R Z7672 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z321,(R (R Z4635 u109 109) u120 120),Z321,Z321⟩,⟨(R u121 Z1268 121),(R (R Z5562 u109 109) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2210 u59 59),Z7077,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3424,Z7810,Z3424,Z3424⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4849 u78 78) u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1503 32),(R Z5813 u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2607 u113 113),(R Z7256 u64 64),(R Z2607 u113 113),(R Z2607 u113 113)⟩,Z3647⟩,⟨⟨(R Z757 u111 111),(R (R Z5004 u15 15) u109 109),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1787,(R Z6568 u64 64),Z1787,Z1787⟩,⟨(R u53 Z2820 53),(R Z7450 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4306,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1122 86),(R Z5363 u106 106),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2022,(R Z6967 u46 46),Z2022,Z2022⟩,⟨Z3206,(R Z7695 u28 28),Z3206,Z3206⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4737 u15 15) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1319,Z5674,Z1319,Z1319⟩,⟨(R u60 Z2258 60),(R Z7122 u28 28),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3475,(R (R Z7845 u46 46) u64 64),Z3475,Z3475⟩⟩,⟨⟨(R u68 Z586 68),(R Z4874 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1555 32),Z6061,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u60 Z2677 60),(R Z7332 u28 28),(R u60 Z2677 60),(R u60 Z2677 60)⟩,Z3713⟩,⟨⟨(R Z859 u113 113),(R (R Z5030 u15 15) u109 109),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u4 Z1828 4),Z6743,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2883 u64 64),(R (R Z7483 u46 46) u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4028 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z964 u91 91),Z5229,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1885 53),Z6791,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R (R Z7587 u28 28) u64 64),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u65 Z202 65),Z4420,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1164,(R Z5414 u120 120),Z1164,Z1164⟩,⟨Z2083,Z7010,Z2083,Z2083⟩,⟨Z3323,(R (R Z7732 u28 28) u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z421 65),(R Z4783 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u27 Z1367 27) u59 59),(R Z5731 u109 109),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨(R u112 Z2492 112),(R Z7155 u111 111),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3570⟩,⟨⟨(R Z651 u109 109),(R Z4936 u15 15),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1614 32),Z6469,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2735 53),(R Z7387 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3776⟩⟩,⟨⟨⟨Z35,(R (R Z4084 u15 15) u106 106),Z35,Z35⟩,⟨(R u68 Z1015 68),(R Z5271 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1957,Z6839,Z1957,Z1957⟩,⟨(R u121 (R u115 Z3039 115) 121),(R (R Z7642 u28 28) u64 64),(R u121 (R u115 Z3039 115) 121),(R u121 (R u115 Z3039 115) 121)⟩⟩,⟨⟨(R Z254 u22 22),(R (R Z4576 u106 106) u120 120),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u32 Z1202 32),(R Z5542 u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2152,Z7062,Z2152,Z2152⟩,⟨Z3382,(R Z7783 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z462,(R Z4820 u78 78),Z462,Z462⟩,⟨Z1473,(R Z5777 u106 106),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7196,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3617⟩,⟨⟨Z734,(R Z4973 u15 15),Z734,Z734⟩,⟨Z1726,(R (R Z6532 u28 28) u64 64),Z1726,Z1726⟩,⟨(R u53 Z2759 53),(R Z7434 u28 28),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4215 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1105 86),(R Z5309 u120 120),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1976,(R Z6897 u46 46),Z1976,Z1976⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7681 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z329,Z4685,Z329,Z329⟩,⟨(R u121 Z1280 121),Z5575,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R Z7081 u64 64),Z2224,Z2224⟩,⟨Z3430,(R Z7819 u46 46),Z3430,Z3430⟩⟩,⟨⟨Z546,(R (R Z4855 u78 78) u120 120),Z546,Z546⟩,⟨Z1510,(R Z5827 u109 109),Z1510,Z1510⟩,⟨(R Z2611 u113 113),(R (R Z7291 u64 64) u111 111),(R Z2611 u113 113),(R Z2611 u113 113)⟩,Z3677⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z5011 u15 15),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R Z1791 u51 51),(R (R Z6700 u46 46) u64 64),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u117 (R u115 Z2844 115) 117),(R Z7457 u46 46),(R u117 (R u115 Z2844 115) 117),(R u117 (R u115 Z2844 115) 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4377,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1126 86),Z5371,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2028 u111 111),Z6976,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R Z7702 u28 28) u111 111),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4742 u15 15) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1327,Z5697,Z1327,Z1327⟩,⟨(R (R Z2292 u106 106) u124 124),Z7128,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3495,(R (R Z7851 u46 46) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4881 u78 78) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1562 32),(R Z6168 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u60 Z2683 60),(R Z7340 u111 111),(R u60 Z2683 60),(R u60 Z2683 60)⟩,Z3727⟩,⟨⟨(R Z887 u22 22),(R (R Z5043 u15 15) u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1836 4),(R Z6760 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2926 57),(R Z7488 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4044 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R Z5248 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),(R Z6818 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2951 57),(R Z7604 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4498 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1175,(R Z5524 u109 109),Z1175,Z1175⟩,⟨(R u57 Z2093 57),(R Z7023 u46 46),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3339,(R Z7756 u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4789 u78 78) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5749 u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u112 Z2496 112),(R Z7163 u46 46),(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3577⟩,⟨⟨Z657,(R (R Z4942 u15 15) u106 106),Z657,Z657⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z6492 u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u117 Z2741 117),(R Z7393 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4108 u15 15) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5277 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1964,Z6850,Z1964,Z1964⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R Z7656 u46 46),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4587 u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5549 u106 106),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2189,(R Z7067 u64 64),Z2189,Z2189⟩,⟨Z3390,(R (R Z7793 u46 46) u64 64),Z3390,Z3390⟩⟩,⟨⟨(R Z490 u106 106),(R Z4838 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1487,(R Z5788 u106 106),Z1487,Z1487⟩,⟨Z2576,Z7220,Z2576,Z2576⟩,Z3633⟩,⟨⟨Z742,(R (R Z4992 u15 15) u106 106),Z742,Z742⟩,⟨Z1736,Z6545,Z1736,Z1736⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7440 u28 28) u46 46),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4240 u120 120),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u86 Z1113 86),Z5331,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1986,(R Z6928 u46 46),Z1986,Z1986⟩,⟨Z3197,(R (R Z7686 u64 64) u111 111),Z3197,Z3197⟩⟩,⟨⟨(R u4 Z339 4),Z4691,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1296,Z5586,Z1296,Z1296⟩,⟨(R Z2236 u111 111),(R Z7107 u28 28),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3446,(R (R Z7829 u46 46) u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1519,(R Z5858 u120 120),Z1519,Z1519⟩,⟨(R u115 Z2649 115),Z7301,(R u115 Z2649 115),(R u115 Z2649 115)⟩,Z3691⟩,⟨⟨Z811,(R (R (R Z5017 u15 15) u106 106) u120 120),Z811,Z811⟩,⟨Z1802,(R Z6727 u46 46),Z1802,Z1802⟩,⟨(R u117 Z2848 117),Z7466,(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4384 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1134,(R (R Z5378 u106 106) u120 120),Z1134,Z1134⟩,⟨Z2036,(R Z6983 u28 28),Z2036,Z2036⟩,⟨(R Z3237 u59 59),(R (R Z7711 u28 28) u64 64),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4749 u15 15) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1332,(R (R Z5709 u106 106) u109 109),Z1332,Z1332⟩,⟨(R Z2320 u46 46),(R Z7134 u111 111),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3505⟩,⟨⟨Z609,(R Z4893 u78 78),Z609,Z609⟩,⟨(R u27 Z1571 27),(R Z6280 u46 46),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7347 u28 28),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3735⟩,⟨⟨(R u86 Z891 86),(R (R Z5053 u15 15) u120 120),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u68 Z1851 68),Z6774,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z2930 121),(R (R Z7518 u28 28) u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4001 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4060 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),Z5259,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,(R Z6825 u46 46),Z1937,Z1937⟩,⟨(R u57 Z2955 57),(R (R Z7629 u46 46) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4515 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1179,Z5531,Z1179,Z1179⟩,⟨Z2105,(R (R Z7033 u46 46) u64 64),Z2105,Z2105⟩,⟨Z3353,(R (R Z7763 u46 46) u111 111),Z3353,Z3353⟩⟩,⟨⟨Z440,(R (R Z4795 u78 78) u120 120),Z440,Z440⟩,⟨Z1453,(R (R Z5757 u106 106) u120 120),Z1453,Z1453⟩,⟨(R u112 Z2500 112),(R (R Z7171 u64 64) u111 111),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3593⟩,⟨⟨Z664,(R (R Z4948 u15 15) u120 120),Z664,Z664⟩,⟨(R u65 Z1689 65),(R Z6509 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2749 117),(R Z7412 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4120 u15 15),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5284,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1968,(R Z6870 u46 46),Z1968,Z1968⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7661,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z304,Z4619,Z304,Z304⟩,⟨(R u57 Z1245 57),(R Z5555 u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2196,Z7072,Z2196,Z2196⟩,⟨Z3417,(R Z7800 u111 111),Z3417,Z3417⟩⟩,⟨⟨(R Z515 u15 15),(R Z4843 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1498,(R Z5795 u109 109),Z1498,Z1498⟩,⟨Z2600,(R Z7237 u64 64),Z2600,Z2600⟩,Z3641⟩,⟨⟨(R Z753 u111 111),(R Z5000 u15 15),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1762 u106 106),(R Z6557 u111 111),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2806,Z7444,Z2806,Z2806⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4282 u109 109),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u86 Z1118 86),Z5352,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2007,(R Z6935 u28 28),Z2007,Z2007⟩,⟨Z3201,(R Z7691 u28 28),Z3201,Z3201⟩⟩,⟨⟨(R u4 Z346 4),(R Z4718 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1313,(R Z5666 u106 106),Z1313,Z1313⟩,⟨(R Z2241 u111 111),(R Z7117 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3469,(R (R Z7837 u46 46) u111 111),Z3469,Z3469⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4867 u78 78) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u86 Z1544 86),Z5914,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u115 (R Z2662 u113 113) 115),Z7305,(R u115 (R Z2662 u113 113) 115),(R u115 (R Z2662 u113 113) 115)⟩,Z3707⟩,⟨⟨(R u65 Z843 65),(R Z5023 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z6736,Z1818,Z1818⟩,⟨Z2875,(R Z7476 u111 111),Z2875,Z2875⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4400,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1146,(R Z5386 u120 120),Z1146,Z1146⟩,⟨(R Z2055 u48 48),(R Z6990 u28 28),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3259,(R (R Z7722 u28 28) u64 64),Z3259,Z3259⟩⟩,⟨⟨Z387,(R Z4772 u78 78),Z387,Z387⟩,⟨Z1338,(R Z5716 u106 106),Z1338,Z1338⟩,⟨Z2412,(R Z7144 u64 64),Z2412,Z2412⟩,Z3545⟩,⟨⟨(R Z621 u15 15),(R Z4921 u15 15),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1599,(R Z6336 u46 46),Z1599,Z1599⟩,⟨(R u53 Z2725 53),Z7356,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3741⟩,⟨⟨Z899,(R Z5200 u109 109),Z899,Z899⟩,⟨(R u68 Z1859 68),Z6781,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2935 121),(R (R Z7563 u46 46) u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4009 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4018 u78 78) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z940 u51 51),(R Z5225 u106 106),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨Z1871,Z6788,Z1871,Z1871⟩,⟨(R u121 Z2944 121),(R Z7582 u28 28),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z180 1),Z4414,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1160,(R Z5396 u109 109),Z1160,Z1160⟩,⟨(R u112 Z2067 112),(R Z7005 u46 46),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z7728 u28 28) u46 46),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4778 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z5726 u109 109),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R (R Z2424 u15 15) u48 48),(R Z7149 u111 111),(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,Z3564⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4929 u15 15) u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6449 u28 28),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2731 53),(R Z7373 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4081 u15 15) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),Z5267,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1952,(R Z6833 u28 28),Z1952,Z1952⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7639 u28 28) u46 46),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4566 u106 106),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u32 Z1190 32),(R Z5538 u120 120),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2140,Z7053,Z2140,Z2140⟩,⟨Z3373,(R Z7768 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z456,(R (R Z4816 u78 78) u106 106),Z456,Z456⟩,⟨Z1470,(R (R Z5766 u106 106) u109 109),Z1470,Z1470⟩,⟨(R u112 (R Z2505 u111 111) 112),Z7190,(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,Z3614⟩,⟨⟨(R Z678 u46 46),(R (R Z4969 u15 15) u106 106),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1706 u113 113),(R (R Z6520 u28 28) u46 46),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u53 Z2755 53),(R Z7430 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4210,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1064 117),Z5301,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1973,(R (R Z6880 u46 46) u64 64),Z1973,Z1973⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7674 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z322,(R Z4645 u109 109),Z322,Z322⟩,⟨(R u121 Z1270 121),(R Z5564 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,(R Z7078 u46 46),Z2217,Z2217⟩,⟨Z3425,(R (R Z7812 u46 46) u111 111),Z3425,Z3425⟩⟩,⟨⟨Z541,(R Z4850 u78 78),Z541,Z541⟩,⟨(R u32 Z1504 32),Z5816,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2608 u113 113),(R Z7261 u46 46),(R Z2608 u113 113),(R Z2608 u113 113)⟩,Z3651⟩,⟨⟨Z758,(R Z5006 u15 15),Z758,Z758⟩,⟨(R Z1788 u51 51),(R Z6588 u46 46),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R u53 Z2821 53),Z7451,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4309,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1123 86),Z5364,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R Z2024 u111 111),(R Z6970 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3208,(R (R Z7696 u28 28) u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4739 u15 15) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1320,Z5678,Z1320,Z1320⟩,⟨(R Z2264 u48 48),(R (R Z7124 u28 28) u46 46),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3488,(R (R Z7847 u64 64) u111 111),Z3488,Z3488⟩⟩,⟨⟨(R u68 Z587 68),(R Z4875 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1557 32),(R Z6125 u28 28),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2678,Z7334,Z2678,Z2678⟩,Z3719⟩,⟨⟨Z864,(R (R (R Z5032 u15 15) u109 109) u120 120),Z864,Z864⟩,⟨(R u4 Z1831 4),(R Z6744 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2916 57),(R Z7484 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z3976 u15 15) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4034 u78 78) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R Z5231 u120 120),Z970,Z970⟩,⟨(R u117 Z1900 117),(R Z6792 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7593 u46 46),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4474 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1165,Z5417,Z1165,Z1165⟩,⟨(R u57 Z2086 57),(R Z7013 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3325,(R Z7740 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z422 65),(R Z4785 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5741,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2493 112),(R Z7159 u46 46),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3572⟩,⟨⟨Z653,(R Z4938 u15 15),Z653,Z653⟩,⟨(R u32 Z1620 32),(R Z6480 u46 46),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2736 53),(R Z7388 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4088 u15 15),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5273 u106 106) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1959,(R Z6844 u46 46),Z1959,Z1959⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7648 u46 46),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u86 Z257 86),(R Z4582 u106 106),(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R Z1205 u22 22),(R (R Z5543 u106 106) u109 109),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2157 u46 46),Z7063,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3384,(R Z7786 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z464,(R (R Z4822 u78 78) u120 120),Z464,Z464⟩,⟨Z1476,(R Z5778 u106 106),Z1476,Z1476⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7198 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3619⟩,⟨⟨Z736,(R (R Z4975 u15 15) u120 120),Z736,Z736⟩,⟨Z1729,Z6533,Z1729,Z1729⟩,⟨(R u53 Z2761 53),(R Z7435 u28 28),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4222 u109 109),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1107 86),Z5312,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1977,(R Z6898 u111 111),Z1977,Z1977⟩,⟨(R Z3183 u46 46),(R (R Z7682 u46 46) u111 111),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z330,Z4686,Z330,Z330⟩,⟨(R Z1282 u91 91),Z5576,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2225,Z7087,Z2225,Z2225⟩,⟨Z3441,(R Z7822 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u4 Z548 4),(R Z4857 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1512 32),(R (R Z5833 u109 109) u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u115 Z2645 115),Z7295,(R u115 Z2645 115),(R u115 Z2645 115)⟩,Z3684⟩,⟨⟨(R u112 Z791 112),(R (R Z5012 u15 15) u106 106),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1796,(R Z6709 u64 64),Z1796,Z1796⟩,⟨(R u117 (R u115 Z2845 115) 117),(R Z7460 u64 64),(R u117 (R u115 Z2845 115) 117),(R u117 (R u115 Z2845 115) 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4379,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1127 86),Z5372,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2029 u111 111),(R Z6978 u46 46),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z3233 u59 59) u64 64),(R Z7703 u28 28),(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4743 u15 15) u78 78) u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1328,(R Z5703 u120 120),Z1328,Z1328⟩,⟨(R Z2316 u46 46),Z7131,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3498⟩,⟨⟨Z599,(R (R Z4882 u78 78) u109 109),Z599,Z599⟩,⟨(R u27 Z1564 27),Z6193,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u60 Z2684 60),(R Z7342 u64 64),(R u60 Z2684 60),(R u60 Z2684 60)⟩,Z3729⟩,⟨⟨Z888,(R Z5045 u15 15),Z888,Z888⟩,⟨(R u4 Z1837 4),(R Z6763 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2927 57),(R Z7497 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4047 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),Z5256,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1913 117),Z6819,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2952 57),(R Z7608 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4506,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1176,Z5526,Z1176,Z1176⟩,⟨(R u57 Z2095 57),(R Z7026 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3341,(R Z7758 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z430 65),(R Z4790 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5752,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2497 112),(R (R Z7167 u46 46) u111 111),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3579⟩,⟨⟨Z658,(R Z4943 u15 15),Z658,Z658⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z6493 u28 28),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨(R u117 Z2743 117),(R (R Z7394 u46 46) u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4114 u15 15),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1039 53),Z5279,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1965,(R Z6852 u46 46),Z1965,Z1965⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7657 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z281,(R Z4606 u120 120),Z281,Z281⟩,⟨Z1235,(R Z5550 u106 106),Z1235,Z1235⟩,⟨Z2190,Z7068,Z2190,Z2190⟩,⟨Z3412,(R (R Z7795 u64 64) u111 111),Z3412,Z3412⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4839 u78 78) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1495,(R Z5790 u109 109),Z1495,Z1495⟩,⟨Z2581,(R Z7223 u46 46),Z2581,Z2581⟩,Z3635⟩,⟨⟨Z743,(R (R Z4994 u15 15) u109 109),Z743,Z743⟩,⟨Z1744,Z6549,Z1744,Z1744⟩,⟨(R u117 Z2787 117),(R (R Z7441 u28 28) u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4246,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1114 86),(R Z5332 u109 109),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1995,(R Z6931 u64 64),Z1995,Z1995⟩,⟨Z3198,(R Z7687 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u4 Z340 4),(R Z4713 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1305,(R Z5653 u106 106),Z1305,Z1305⟩,⟨(R Z2237 u111 111),Z7108,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3451,(R (R Z7831 u64 64) u111 111),Z3451,Z3451⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4862 u78 78) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u86 Z1531 86),(R Z5859 u120 120),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u115 Z2658 115),Z7302,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3692⟩,⟨⟨(R u1 Z814 1),(R (R Z5019 u15 15) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u115 Z1805 115),Z6732,(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨Z2865,(R Z7467 u64 64),Z2865,Z2865⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4386,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,(R Z5380 u106 106),Z1135,Z1135⟩,⟨Z2046,(R Z6986 u28 28),Z2046,Z2046⟩,⟨Z3244,(R (R Z7717 u28 28) u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4750 u15 15) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1335,(R Z5711 u106 106),Z1335,Z1335⟩,⟨Z2321,(R Z7136 u64 64),Z2321,Z2321⟩,Z3506⟩,⟨⟨Z618,(R (R Z4899 u78 78) u120 120),Z618,Z618⟩,⟨Z1593,(R Z6292 u64 64),Z1593,Z1593⟩,⟨(R u53 Z2721 53),(R (R Z7349 u28 28) u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3737⟩,⟨⟨Z894,(R Z5056 u15 15),Z894,Z894⟩,⟨(R u68 Z1853 68),(R Z6775 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2931 121),(R (R Z7521 u28 28) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4003 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4066 u15 15),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R Z5260 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1945 u46 46),(R Z6828 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2956 57),(R Z7633 u28 28),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z225,(R Z4538 u120 120),Z225,Z225⟩,⟨Z1180,(R Z5532 u106 106),Z1180,Z1180⟩,⟨(R u121 Z2123 121),(R (R Z7035 u64 64) u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3355,(R Z7764 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z446,(R Z4797 u78 78),Z446,Z446⟩,⟨Z1455,(R Z5759 u106 106),Z1455,Z1455⟩,⟨(R u112 (R Z2501 u111 111) 112),(R Z7172 u64 64),(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,Z3594⟩,⟨⟨Z666,(R Z4950 u15 15),Z666,Z666⟩,⟨(R u65 Z1692 65),(R Z6513 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2751 117),(R Z7419 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4190,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5286 u109 109),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1969,(R Z6873 u64 64),Z1969,Z1969⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7663 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4626 u109 109),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5557,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2198,Z7073,Z2198,Z2198⟩,⟨Z3418,Z7803,Z3418,Z3418⟩⟩,⟨⟨Z523,(R (R Z4845 u78 78) u120 120),Z523,Z523⟩,⟨Z1499,Z5805,Z1499,Z1499⟩,⟨Z2601,(R (R Z7244 u28 28) u46 46),Z2601,Z2601⟩,Z3642⟩,⟨⟨(R Z754 u111 111),(R Z5001 u15 15),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1763 u106 106),Z6561,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2808 53),Z7447,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4290,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u86 Z1119 86),Z5354,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2010,Z6940,Z2010,Z2010⟩,⟨Z3203,(R Z7692 u28 28),Z3203,Z3203⟩⟩,⟨⟨(R u4 Z347 4),Z4730,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1314 u28 28),(R (R Z5668 u106 106) u120 120),(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2242,(R Z7118 u28 28),Z2242,Z2242⟩,⟨Z3470,(R (R Z7839 u46 46) u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4868 u78 78) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5985 u28 28),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u115 (R Z2663 u113 113) 115),(R Z7306 u64 64),(R u115 (R Z2663 u113 113) 115),(R u115 (R Z2663 u113 113) 115)⟩,Z3708⟩,⟨⟨(R u65 Z845 65),(R (R Z5025 u15 15) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),(R Z6737 u28 28),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2878,Z7477,Z2878,Z2878⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4405 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1151,Z5388,Z1151,Z1151⟩,⟨(R Z2056 u48 48),(R (R Z6991 u28 28) u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z3260 u111 111),(R (R Z7723 u28 28) u46 46),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4773 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1339,Z5719,Z1339,Z1339⟩,⟨Z2413,Z7145,Z2413,Z2413⟩,Z3547⟩,⟨⟨Z637,(R Z4923 u15 15),Z637,Z637⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6348 u64 64),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2726 53),(R Z7358 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3752⟩,⟨⟨(R u86 Z901 86),Z5206,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1860 68),(R Z6782 u28 28),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2937 121),(R Z7567 u28 28),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4011 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4020 u78 78) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u115 Z950 115),Z5226,(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R u53 Z1874 53),(R Z6789 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 (R Z2945 u113 113) 121),(R (R Z7584 u28 28) u46 46),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u1 Z181 1),Z4416,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1161,Z5407,Z1161,Z1161⟩,⟨(R u112 Z2071 112),(R Z7008 u64 64),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3317,(R (R (R Z7729 u28 28) u46 46) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4780 u78 78) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R Z5728 u109 109) u120 120),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R (R Z2426 u15 15) u48 48),Z7150,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3566⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4933 u15 15) u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1608 32),Z6453,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u53 Z2732 53),(R Z7379 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4082 u15 15) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R Z5268 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1954,(R (R Z6835 u28 28) u46 46),Z1954,Z1954⟩,⟨(R u121 (R u115 Z3036 115) 121),(R (R Z7640 u28 28) u111 111),(R u121 (R u115 Z3036 115) 121),(R u121 (R u115 Z3036 115) 121)⟩⟩,⟨⟨Z250,(R (R Z4573 u106 106) u120 120),Z250,Z250⟩,⟨(R u32 Z1191 32),Z5540,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2145,(R Z7057 u28 28),Z2145,Z2145⟩,⟨Z3375,(R Z7773 u111 111),Z3375,Z3375⟩⟩,⟨⟨Z459,(R Z4817 u78 78),Z459,Z459⟩,⟨Z1471,(R (R Z5767 u106 106) u109 109),Z1471,Z1471⟩,⟨(R u112 Z2506 112),(R Z7191 u28 28),(R u112 Z2506 112),(R u112 Z2506 112)⟩,Z3615⟩,⟨⟨Z732,(R Z4970 u15 15),Z732,Z732⟩,⟨Z1712,(R (R Z6529 u28 28) u64 64),Z1712,Z1712⟩,⟨(R u53 Z2756 53),Z7432,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4213 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),Z5302,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,(R (R Z6882 u64 64) u111 111),Z1974,Z1974⟩,⟨(R Z3180 u64 64),(R Z7677 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z327,(R Z4647 u109 109),Z327,Z327⟩,⟨(R u121 Z1271 121),(R Z5565 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,(R Z7079 u111 111),Z2219,Z2219⟩,⟨Z3427,(R (R Z7814 u46 46) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4851 u78 78) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1506,(R (R Z5824 u109 109) u120 120),Z1506,Z1506⟩,⟨(R Z2609 u113 113),(R Z7264 u64 64),(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3671⟩,⟨⟨(R u32 Z770 32),(R (R Z5008 u15 15) u120 120),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1789 u51 51),(R Z6600 u64 64),(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R u53 Z2822 53),(R Z7452 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4311,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1124 86),(R Z5365 u109 109),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R Z2025 u111 111),(R Z6971 u28 28),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3209,(R Z7699 u28 28),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4740 u15 15) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1325,(R (R Z5683 u109 109) u120 120),Z1325,Z1325⟩,⟨(R u112 Z2273 112),(R Z7126 u28 28),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3489,(R Z7848 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4877 u78 78) u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z6129,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R u60 Z2680 60),Z7337,(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3725⟩,⟨⟨Z879,(R (R Z5034 u15 15) u109 109),Z879,Z879⟩,⟨(R u4 Z1833 4),(R Z6745 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2917 57),(R (R Z7485 u46 46) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4036 u78 78) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),Z5233,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),(R Z6802 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7596 u64 64),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u65 Z207 65),Z4477,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1169,(R Z5522 u106 106),Z1169,Z1169⟩,⟨(R u57 Z2089 57),(R Z7018 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3331,(R Z7747 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z424 65),(R Z4787 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5742,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2494 112),(R Z7160 u111 111),(R u112 Z2494 112),(R u112 Z2494 112)⟩,Z3574⟩,⟨⟨Z654,(R Z4940 u15 15),Z654,Z654⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z6489 u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R u117 Z2737 117),(R Z7391 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4092 u15 15) u109 109),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R Z5275 u106 106),Z1023,Z1023⟩,⟨Z1961,(R Z6845 u111 111),Z1961,Z1961⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R Z7649 u111 111),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4585 u106 106),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u86 Z1209 86),(R Z5545 u106 106),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2159 u46 46),(R Z7064 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3385,(R Z7790 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z487 u78 78),(R Z4824 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1479,(R (R Z5784 u106 106) u120 120),Z1479,Z1479⟩,⟨Z2560,Z7200,Z2560,Z2560⟩,Z3620⟩,⟨⟨Z737,(R Z4977 u15 15),Z737,Z737⟩,⟨Z1734,Z6537,Z1734,Z1734⟩,⟨(R u117 Z2784 117),(R Z7438 u28 28),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4230,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u86 Z1108 86),Z5328,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1982,Z6904,Z1982,Z1982⟩,⟨Z3195,(R Z7683 u46 46),Z3195,Z3195⟩⟩,⟨⟨Z334,Z4687,Z334,Z334⟩,⟨Z1288,(R Z5582 u120 120),Z1288,Z1288⟩,⟨Z2230,(R Z7091 u46 46),Z2230,Z2230⟩,⟨Z3443,(R Z7824 u111 111),Z3443,Z3443⟩⟩,⟨⟨(R u4 Z551 4),(R Z4858 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1513 32),(R (R Z5834 u109 109) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u115 Z2647 115),(R Z7296 u28 28),(R u115 Z2647 115),(R u115 Z2647 115)⟩,Z3689⟩,⟨⟨(R u112 Z793 112),(R (R (R Z5013 u15 15) u106 106) u109 109),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u115 Z1797 115),Z6719,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u117 Z2846 117),Z7462,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4380,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1128 86),(R (R Z5374 u106 106) u109 109),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2030,(R Z6981 u64 64),Z2030,Z2030⟩,⟨(R (R Z3234 u59 59) u64 64),(R (R Z7704 u28 28) u64 64),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4745 u15 15) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1330,(R Z5704 u120 120),Z1330,Z1330⟩,⟨(R Z2318 u46 46),Z7132,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3501⟩,⟨⟨Z605,(R (R Z4890 u78 78) u120 120),Z605,Z605⟩,⟨(R u27 Z1566 27),(R Z6249 u28 28),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2689 u51 51),(R Z7343 u28 28),(R Z2689 u51 51),(R Z2689 u51 51)⟩,Z3730⟩,⟨⟨(R Z889 u22 22),(R Z5046 u15 15),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u4 Z1838 4),Z6764,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2928 57),(R Z7511 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4048 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),Z5257,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1919 u109 109),Z6821,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2953 57),(R Z7615 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4513 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1177,(R Z5528 u120 120),Z1177,Z1177⟩,⟨(R u57 Z2100 57),(R Z7028 u111 111),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3351,(R Z7760 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4791 u78 78) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5753 u106 106) u109 109),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 Z2498 112),(R Z7168 u46 46),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3589⟩,⟨⟨Z660,(R (R Z4944 u15 15) u109 109),Z660,Z660⟩,⟨Z1659,(R Z6495 u28 28),Z1659,Z1659⟩,⟨(R u117 Z2744 117),(R Z7397 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4116 u15 15),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5281 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1966,(R Z6853 u111 111),Z1966,Z1966⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7659 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4608 u120 120),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5551 u109 109),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2193,Z7070,Z2193,Z2193⟩,⟨Z3413,(R Z7796 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4840 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1496,(R (R Z5792 u109 109) u120 120),Z1496,Z1496⟩,⟨Z2582,(R Z7227 u28 28),Z2582,Z2582⟩,Z3637⟩,⟨⟨Z745,(R Z4996 u15 15),Z745,Z745⟩,⟨(R Z1760 u106 106),(R Z6553 u46 46),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7442 u28 28),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4258,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1116 86),Z5338,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1998,Z6933,Z1998,Z1998⟩,⟨Z3199,(R Z7688 u28 28),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z341 4),(R Z4714 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1310 u28 28),Z5657,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R Z2238 u111 111),Z7110,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3456,(R Z7834 u111 111),Z3456,Z3456⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1533,Z5862,Z1533,Z1533⟩,⟨(R u115 (R Z2660 u113 113) 115),(R Z7303 u46 46),(R u115 (R Z2660 u113 113) 115),(R u115 (R Z2660 u113 113) 115)⟩,Z3696⟩,⟨⟨(R u1 Z817 1),(R (R Z5020 u15 15) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u115 Z1808 115),Z6733,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨Z2866,(R Z7473 u64 64),Z2866,Z2866⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4392 u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1137,(R Z5381 u106 106),Z1137,Z1137⟩,⟨(R Z2052 u48 48),(R (R Z6988 u28 28) u46 46),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3246,(R (R Z7719 u28 28) u46 46),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z379 68),(R Z4768 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1336,(R (R Z5713 u106 106) u120 120),Z1336,Z1336⟩,⟨(R u112 Z2388 112),Z7139,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3539⟩,⟨⟨Z619,(R (R Z4900 u78 78) u120 120),Z619,Z619⟩,⟨Z1594,(R Z6305 u28 28),Z1594,Z1594⟩,⟨(R u53 Z2722 53),(R (R Z7352 u28 28) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3738⟩,⟨⟨(R u86 Z895 86),Z5194,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1854 68),(R Z6776 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2933 121),(R Z7530 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4068 u15 15),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),Z5262,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1948 u46 46),(R Z6829 u28 28),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2977 121),(R Z7634 u28 28),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z228,(R Z4540 u120 120),Z228,Z228⟩,⟨Z1181,Z5533,Z1181,Z1181⟩,⟨(R u121 Z2125 121),(R Z7042 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3357,(R (R Z7765 u46 46) u64 64),Z3357,Z3357⟩⟩,⟨⟨Z447,(R Z4798 u78 78),Z447,Z447⟩,⟨Z1461,(R Z5760 u106 106),Z1461,Z1461⟩,⟨(R u112 (R Z2502 u111 111) 112),Z7181,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,Z3595⟩,⟨⟨Z669,(R Z4951 u15 15),Z669,Z669⟩,⟨(R u65 Z1694 65),(R Z6515 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7423 u28 28),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4198,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5288 u109 109) u120 120),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1970,(R Z6874 u46 46),Z1970,Z1970⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7664 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z316,(R (R Z4633 u109 109) u120 120),Z316,Z316⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5558,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2202,Z7074,Z2202,Z2202⟩,⟨Z3420,(R Z7805 u111 111),Z3420,Z3420⟩⟩,⟨⟨Z526,(R Z4847 u78 78),Z526,Z526⟩,⟨Z1500,Z5806,Z1500,Z1500⟩,⟨Z2602,(R (R Z7247 u28 28) u64 64),Z2602,Z2602⟩,Z3644⟩,⟨⟨(R Z755 u111 111),(R (R Z5002 u15 15) u106 106),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R Z1764 u106 106),(R Z6565 u64 64),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2809 53),Z7448,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3863⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4298 u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1120 86),Z5357,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2013,(R Z6942 u46 46),Z2013,Z2013⟩,⟨Z3204,(R (R Z7693 u28 28) u46 46),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4734 u15 15) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1315,(R Z5670 u106 106),Z1315,Z1315⟩,⟨(R u60 Z2245 60),(R Z7119 u28 28),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3471,(R (R Z7841 u64 64) u111 111),Z3471,Z3471⟩⟩,⟨⟨(R u68 Z581 68),(R Z4870 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1553,Z5989,Z1553,Z1553⟩,⟨(R u115 (R Z2665 u113 113) 115),(R Z7316 u46 46),(R u115 (R Z2665 u113 113) 115),(R u115 (R Z2665 u113 113) 115)⟩,Z3710⟩,⟨⟨(R u65 Z851 65),(R Z5027 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1825 4),Z6738,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2880 u64 64),(R Z7478 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4406 u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1153,Z5389,Z1153,Z1153⟩,⟨(R u112 Z2058 112),(R Z6997 u46 46),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3261 u111 111),(R Z7725 u28 28),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4774 u78 78) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1340,(R Z5721 u120 120),Z1340,Z1340⟩,⟨Z2415,Z7146,Z2415,Z2415⟩,Z3548⟩,⟨⟨Z639,(R Z4925 u15 15),Z639,Z639⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6357 u28 28),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2727 53),(R Z7361 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3753⟩,⟨⟨(R u86 Z908 86),Z5207,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1862 68),Z6783,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2938 121),(R Z7574 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4012 u78 78) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30671 ok30671)
