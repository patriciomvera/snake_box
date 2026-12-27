import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s16599 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139646432919604) (lf 90117) (lf 90117)) (node (lf 1564735) (lf 7010483402019495477262) (lf 1564735) (lf 1564735)) (lf 108807751456828358694338600) (lf 3473779)) (node (node (lf 918813498284261508) (lf 1144027563506499662) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1663051) (lf 87970996813846) (lf 1663051) (lf 1663051)) (lf 7449927727) (lf 139646903238702)) (node (node (lf 14563942553) (lf 124809334931478) (lf 14563942553) (lf 14563942553)) (node (lf 132506252353741) (lf 990906280384790596) (lf 132506252353741) (lf 132506252353741)) (lf 17114783959) (lf 1144027564110495822)) (node (node (lf 12416524453) (lf 15235334214) (lf 12416524453) (lf 12416524453)) (lf 1810636) (lf 3473719) (lf 1008919572671741980))) (node (node (node (lf 1597603) (lf 927853678659469370) (lf 1597603) (lf 1597603)) (node (lf 12819308705) (lf 101164599672846) (lf 12819308705) (lf 12819308705)) (lf 9150666052579047833768) (lf 3359103)) (node (node (lf 5436219409) (lf 1035953266943115364) (lf 5436219409) (lf 5436219409)) (node (lf 121509793849485) (lf 6789122479731647971354) (lf 121509793849485) (lf 121509793849485)) (lf 132507192074417) (lf 139646903238708)) (node (node (lf 1279039888305635348) (lf 1022418281220735008) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 186922882859028) (lf 1121531562716496056) (lf 125352647884805)) (node (node (lf 26941189349415) (lf 15571116136) (lf 26941189349415) (lf 26941189349415)) (lf 123710025212065) (lf 3490127) (lf 1144037459110920220))) (node (node (node (lf 1237127) (lf 1080981565829988410) (lf 1237127) (lf 1237127)) (node (lf 1026932878448541828) (lf 5903651739295679725588) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1941707) (lf 117656804573212)) (node (node (lf 14161207443) (lf 1022425976460066828) (lf 14161207443) (lf 14161207443)) (node (lf 100949364581849158054887438) (lf 118757591285786) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 2023651) (lf 131948912001029)) (node (node (lf 6509830169) (lf 1022418281623388198) (lf 6509830169) (lf 6509830169)) (lf 135804653068439) (lf 1148555360443547838) (lf 1144050653720461432)) (node (node (lf 1974449) (lf 7674566187574735667212) (lf 1974449) (lf 1974449)) (lf 1876195) (lf 3440987) (lf 139646432870446))) (node (node (node (lf 1646745) (lf 131949717749818) (lf 1646745) (lf 1646745)) (node (lf 5436416069) (lf 108861583835156) (lf 5436416069) (lf 5436416069)) (lf 8389501029) (lf 113258623778862)) (node (node (lf 1253401) (lf 1022401787740766228) (lf 1253401) (lf 1253401)) (node (lf 1712209) (lf 14899478560) (lf 1712209) (lf 1712209)) (lf 958517) (lf 112158508154885)) (node (node (lf 126455112851590) (lf 16845766704) (lf 126455112851590) (lf 126455112851590)) (lf 136903762043033) (lf 3440925) (lf 112155286781980)) (node (node (lf 3825524759) (lf 8559955861018387841038) (lf 3825524759) (lf 3825524759)) (lf 9003074083391570215076) (lf 3408231) (lf 1144027563506122798)))) (node (node (node (node (lf 1204357) (lf 1080977167783411764) (lf 1204357) (lf 1204357)) (node (lf 4228341807) (lf 87970459942926) (lf 4228341807) (lf 4228341807)) (lf 136904835915977) (lf 3408249)) (node (node (lf 113259362508934) (lf 8855473100950141190230) (lf 113259362508934) (lf 113259362508934)) (node (lf 13893214411) (lf 101165136543766) (lf 13893214411) (lf 13893214411)) (lf 16175194343) (lf 113254932578309)) (node (node (lf 237595) (lf 1022405086678351898) (lf 237595) (lf 237595)) (node (lf 132506252353681) (lf 14899789894) (lf 132506252353681) (lf 132506252353681)) (lf 13872496543863466164312) (lf 1080981567239487574)) (node (node (lf 15637881001) (lf 124809469624400) (lf 15637881001) (lf 15637881001)) (lf 140202833862863) (lf 3440955) (lf 113258019799068))) (node (node (node (lf 172037) (lf 1035940071326974010) (lf 172037) (lf 172037)) (node (lf 1450145) (lf 104463134605326) (lf 1450145) (lf 1450145)) (lf 893003) (lf 3473791)) (node (node (lf 14026940559) (lf 1080990362728530022) (lf 14026940559) (lf 14026940559)) (node (lf 121509793800333) (lf 990879889286758426) (lf 121509793800333) (lf 121509793800333)) (lf 1085498367919390896) (lf 112159246352442)) (node (node (lf 4228128795) (lf 1022435873407041568) (lf 4228128795) (lf 4228128795)) (lf 1761367) (lf 208915598835820) (lf 1144039658738401380)) (node (node (lf 34637904994319) (lf 78074720927756) (lf 34637904994319) (lf 34637904994319)) (lf 123709890961617) (lf 3424597) (lf 1080990361923141660))) (node (node (node (lf 1106053) (lf 1080987063388209210) (lf 1106053) (lf 1106053)) (node (lf 56630687948871) (lf 999883789603913748) (lf 56630687948871) (lf 56630687948871)) (lf 1958091) (lf 136347495137287)) (node (node (lf 3557007381) (lf 124809469067276) (lf 3557007381) (lf 3557007381)) (node (lf 122609573945543) (lf 6125057710773940551712) (lf 122609573945543) (lf 122609573945543)) (lf 2056403) (lf 136348368306234)) (node (node (lf 123156108083344) (lf 1022431475763118118) (lf 123156108083344) (lf 123156108083344)) (lf 9076770979996205891734) (lf 3482023) (lf 113254932529180)) (node (node (lf 434227) (lf 990882087370522636) (lf 434227) (lf 434227)) (lf 1876069) (lf 3318163) (lf 123151745237038))) (node (node (node (lf 1006739467) (lf 8486466156383682871372) (lf 1006739467) (lf 1006739467)) (node (lf 7047094345) (lf 14899380244) (lf 7047094345) (lf 7047094345)) (lf 16175177933) (lf 123154228576302)) (node (node (lf 2214797333) (lf 1022425976996937748) (lf 2214797333) (lf 2214797333)) (node (lf 62128917192783) (lf 127554355527716) (lf 62128917192783) (lf 62128917192783)) (lf 8121147479) (lf 963883579015348302)) (node (node (lf 3825541159) (lf 1022435875017654328) (lf 3825541159) (lf 3825541159)) (lf 1008925627905540248) (lf 3522847) (lf 125351036928028)) (node (node (lf 11437512784544570687510) (lf 7305586271203111387150) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 108203214782563297027211302) (lf 3539303) (lf 1117015860944044078)))) (node (node (node (node (lf 1204359) (lf 1117015860944044084) (lf 1204359) (lf 1204359)) (node (lf 8523341871) (lf 6789149494732342476814) (lf 8523341871) (lf 8523341871)) (lf 136904835899593) (lf 3219847)) (node (node (lf 2214731791) (lf 1117010363654537302) (lf 2214731791) (lf 2214731791)) (node (lf 13893197963) (lf 990900779739562006) (lf 13893197963) (lf 13893197963)) (lf 16040911055) (lf 125351036878853)) (node (node (lf 10403070090) (lf 1022431474957811738) (lf 10403070090) (lf 10403070090)) (node (lf 8855446076609906966672) (lf 127557308317776) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 136905775456473) (lf 123153624596485)) (node (node (lf 11879669901) (lf 124809469689944) (lf 11879669901) (lf 11879669901)) (lf 139652943757518) (lf 3350935) (lf 1117010363385823260))) (node (node (node (lf 1220741) (lf 1144026463994478650) (lf 1220741) (lf 1220741)) (node (lf 13624713411) (lf 990910674807488526) (lf 13624713411) (lf 13624713411)) (lf 909355) (lf 8926494727)) (node (node (lf 14027071633) (lf 1144050653250683000) (lf 14027071633) (lf 14027071633)) (node (lf 8707800064226900869260) (lf 999895884634652698) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 958515) (lf 117656670355514)) (node (node (lf 1812127759) (lf 15235022880) (lf 1812127759) (lf 1812127759)) (lf 1540295949585793046) (lf 210015244697710) (lf 131949717749765)) (node (node (lf 91277957943849737030778894) (lf 990873291277369356) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1013431976714764496) (lf 3408215) (lf 131949717749788))) (node (node (node (lf 1187973) (lf 1035953265466703930) (lf 1187973) (lf 1187973)) (node (lf 8486430125394151096454) (lf 990879888884105236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2056395) (lf 139646432673797)) (node (node (lf 10201768068) (lf 1022413881966198798) (lf 10201768068) (lf 10201768068)) (node (lf 122609439662223) (lf 999903581618815008) (lf 122609439662223) (lf 122609439662223)) (lf 8389599349) (lf 139646903238714)) (node (node (lf 12013854883) (lf 16845684774) (lf 12013854883) (lf 12013854883)) (lf 6510288983) (lf 3211529) (lf 139646432821276)) (node (node (lf 29140480991253) (lf 990900779068473356) (lf 29140480991253) (lf 29140480991253)) (lf 107598382910851810972958756) (lf 3514795) (lf 136347495383086))) (node (node (node (lf 11476787339) (lf 9371909871923351961676) (lf 11476787339) (lf 11476787339)) (node (lf 14564270279) (lf 990876590483390486) (lf 14564270279) (lf 14564270279)) (lf 1941709) (lf 126452763508782)) (node (node (lf 5972959257) (lf 124809469132820) (lf 5972959257) (lf 5972959257)) (node (lf 123709085573325) (lf 14765391920) (lf 123709085573325) (lf 123709085573325)) (lf 1040503) (lf 1035941172919189582)) (node (node (lf 7046766629) (lf 15235219512) (lf 7046766629) (lf 7046766629)) (lf 1117015867454455960) (lf 3457327) (lf 8321974300)) (node (node (lf 16711622825) (lf 5903651735997144842254) (lf 16711622825) (lf 16711622825)) (lf 9076870067985174806694) (lf 3506539) (lf 126452159529006)))) (node (node (node (node (lf 1335435) (lf 1080990361923141684) (lf 1335435) (lf 1335435)) (node (lf 1564857) (lf 91268994875406) (lf 1564857) (lf 1564857)) (lf 9150666052579048063176) (lf 3441021)) (node (node (lf 3288473613) (lf 8855473106447699329120) (lf 3288473613) (lf 3288473613)) (node (lf 12248998395249496195084) (lf 14765178902) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 62129454063665) (lf 8321925125)) (node (node (lf 18143888236565) (lf 15234973722) (lf 18143888236565) (lf 18143888236565)) (node (lf 14430134419) (lf 15571058792) (lf 14430134419) (lf 14430134419)) (lf 1121531563521933528) (lf 1080989262411497477)) (node (node (lf 1450125) (lf 1859804) (lf 1450125) (lf 1450125)) (lf 193520556769312) (lf 3375437) (lf 1035951066443415580))) (node (node (node (lf 188423) (lf 113258019799098) (lf 188423) (lf 188423)) (node (lf 125907840344261) (lf 127552879132686) (lf 125907840344261) (lf 125907840344261)) (lf 13355938164704931299370) (lf 3489890309)) (node (node (lf 12013707411) (lf 1022401787203895308) (lf 12013707411) (lf 12013707411)) (node (lf 1695823) (lf 104463939911706) (lf 1695823) (lf 1695823)) (lf 2056437) (lf 123154362794042)) (node (node (lf 1288063580436119566) (lf 1022431475628900388) (lf 1288063580436119566) (lf 1288063580436119566)) (lf 135804653084887) (lf 1720444884563640382) (lf 1144046255808168048)) (node (node (lf 1369155862660448272) (lf 7969687071156861091852) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 1013431976446263456) (lf 3227993) (lf 3892740142))) (node (node (node (lf 1253521) (lf 1117019159478976570) (lf 1253521) (lf 1253521)) (node (lf 1646665) (lf 990896381558767636) (lf 1646665) (lf 1646665)) (lf 1941613) (lf 8925904942)) (node (node (lf 963853893275631750) (lf 124809334865934) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8781587041621250719886) (lf 114359947362336) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1024117) (lf 1035940073407561804)) (node (node (lf 6912598055) (lf 1022435874480783408) (lf 6912598055) (lf 6912598055)) (lf 103972048137830297584074776) (lf 3326217) (lf 123151745187868)) (node (node (lf 11363716796102272647188) (lf 14899314700) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 9003074085041039229124) (lf 3457381) (lf 112158508154926))) (node (node (node (lf 7453250302387237781643) (lf 9372026965513663807564) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15638012101) (lf 7674566193072293806102) (lf 15638012101) (lf 15638012101)) (lf 7584211023) (lf 136348368306222)) (node (node (lf 14563877015) (lf 1022418280549646358) (lf 14563877015) (lf 14563877015)) (node (lf 123709085573265) (lf 990906279982137406) (lf 123709085573265) (lf 123709085573265)) (lf 17114800375) (lf 1117005965339246597)) (node (node (lf 11342766245) (lf 1022431477910601798) (lf 11342766245) (lf 11342766245)) (lf 23220273178) (lf 3424565) (lf 1008918473160097820)) (node (node (lf 1414164371814629402) (lf 990876589946519566) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 66528037642343) (lf 3482023) (lf 112155286782004))))) (node (node (node (node (node (lf 90119) (lf 963882476215304244) (lf 90119) (lf 90119)) (node (lf 4228341807) (lf 7674566188674247294990) (lf 4228341807) (lf 4228341807)) (lf 132506789404901) (lf 3506547)) (node (node (lf 5301985295) (lf 8486511197877514797142) (lf 5301985295) (lf 5301985295)) (node (lf 5302231115) (lf 6125057705276382412822) (lf 5302231115) (lf 5302231115)) (lf 8523735119) (lf 3892740101)) (node (node (lf 14564139161) (lf 138003608682518) (lf 14564139161) (lf 14564139161)) (node (lf 123709085556881) (lf 114362363281476) (lf 123709085556881) (lf 123709085556881)) (lf 16577781975) (lf 1026938369496236037)) (node (node (lf 15637749925) (lf 16845946950) (lf 15637749925) (lf 15637749925)) (lf 15034196172) (lf 3522871) (lf 1026933971449659420))) (node (node (node (lf 7158066364012550996100) (lf 963882476215304250) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819243169) (lf 990896381156114446) (lf 12819243169) (lf 12819243169)) (lf 9150666052578913616040) (lf 3383707)) (node (node (lf 9731956877) (lf 9372026978707803340900) (lf 9731956877) (lf 9731956877)) (node (lf 121510062301381) (lf 7010483408616565243930) (lf 121510062301381) (lf 121510062301381)) (lf 132506789224625) (lf 139647037456436)) (node (node (lf 1279038238836817932) (lf 1022424878290599968) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 186924762071060) (lf 1121530463204868280) (lf 125353252061284)) (node (node (lf 26941189349391) (lf 5903597691702104670220) (lf 26941189349391) (lf 26941189349391)) (lf 123710025179345) (lf 3244369) (lf 1035953265466703900))) (node (node (node (lf 1368199) (lf 117656066375738) (lf 1368199) (lf 1368199)) (node (lf 1026932878649892996) (lf 7674539170375017906196) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1941675) (lf 125353386082332)) (node (node (lf 12013756563) (lf 1022431474018287628) (lf 12013756563) (lf 12013756563)) (node (lf 12322920481182758551566) (lf 122060555894810) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2023635) (lf 131950321729594)) (node (node (lf 10625756950164750401552) (lf 1022424878693253158) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 9076798002144061571270) (lf 1148555359906676926) (lf 139646433460229)) (node (node (lf 16174686353) (lf 7969714092754625363980) (lf 16174686353) (lf 16174686353)) (lf 1892579) (lf 3473755) (lf 112155286781998))) (node (node (node (lf 1646761) (lf 1144046255204073530) (lf 1646761) (lf 1646761)) (node (lf 5973286981) (lf 114359142055956) (lf 5973286981) (lf 5973286981)) (lf 7315693645) (lf 117653515911173)) (node (node (lf 1677910037) (lf 1022405086275698708) (lf 1677910037) (lf 1677910037)) (node (lf 53331750412365) (lf 127554087092256) (lf 53331750412365) (lf 53331750412365)) (lf 16712114405) (lf 112159112527948)) (node (node (lf 1384489) (lf 1022421581366280248) (lf 1384489) (lf 1384489)) (lf 136904298930377) (lf 3490077) (lf 113254932627484)) (node (node (lf 4228276247) (lf 5682272792713718054926) (lf 4228276247) (lf 4228276247)) (lf 57731273252903) (lf 3424615) (lf 117656066375726)))) (node (node (node (node (lf 1335429) (lf 113258019799092) (lf 1335429) (lf 1335429)) (node (lf 69823216705583) (lf 6125057700878335901710) (lf 69823216705583) (lf 69823216705583)) (lf 136904835915945) (lf 3424633)) (node (node (lf 113259295359110) (lf 9150621006130030886998) (lf 113259295359110) (lf 113259295359110)) (node (lf 13758980291) (lf 990896381692985366) (lf 13758980291) (lf 13758980291)) (lf 17114734831) (lf 113258623778868)) (node (node (lf 3959660571) (lf 1022413882771505178) (lf 3959660571) (lf 3959660571)) (node (lf 8855446076609906966728) (lf 122060556337232) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 13872496543863466164280) (lf 1117010363385823237)) (node (node (lf 1400875) (lf 1044959922079203408) (lf 1400875) (lf 1400875)) (lf 140202699579599) (lf 3473723) (lf 1144027563506122780))) (node (node (node (lf 303109) (lf 1080976068271767610) (lf 303109) (lf 303109)) (node (lf 12416589985) (lf 8560181040999756775438) (lf 12416589985) (lf 12416589985)) (lf 892971) (lf 3506559)) (node (node (lf 10805715085) (lf 1117019159747559526) (lf 10805715085) (lf 10805715085)) (node (lf 130306960629901) (lf 999887088541499418) (lf 130306960629901) (lf 130306960629901)) (lf 1085498367650955440) (lf 113258623778874)) (node (node (lf 2214780943) (lf 124809335013408) (lf 2214780943) (lf 2214780943)) (lf 48934106488855) (lf 25502392436) (lf 1080990363332509798)) (node (node (lf 34637770711055) (lf 7231790286609372577804) (lf 34637770711055) (lf 34637770711055)) (lf 123709890961569) (lf 3473749) (lf 1117019159478976540))) (node (node (node (lf 1187975) (lf 1117015860944044090) (lf 1187975) (lf 1187975)) (node (lf 98530627489893313900199942) (lf 84672327663636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1958059) (lf 8321728517)) (node (node (lf 83572884127876) (lf 1044959917515800588) (lf 83572884127876) (lf 83572884127876)) (node (lf 114912858267791) (lf 96767761055776) (lf 114912858267791) (lf 114912858267791)) (lf 1859795) (lf 8321974277)) (node (node (lf 11208532131) (lf 138003608813606) (lf 11208532131) (lf 11208532131)) (lf 9076798002144061472918) (lf 3514795) (lf 117653515911196)) (node (node (lf 3959857203) (lf 990883186882166796) (lf 3959857203) (lf 3959857203)) (lf 57731139018789) (lf 3375457) (lf 125351036928046))) (node (node (node (lf 1812045835) (lf 8855401037858544992332) (lf 1812045835) (lf 1812045835)) (node (lf 7047159881) (lf 127553281785876) (lf 7047159881) (lf 7047159881)) (lf 1974509) (lf 125351036829701)) (node (node (lf 3825410069) (lf 1022431474555158548) (lf 3825410069) (lf 3825410069)) (node (lf 62128917192781) (lf 999900283486535718) (lf 62128917192781) (lf 62128917192781)) (lf 991351) (lf 1008919575154917454)) (node (node (lf 7046766631) (lf 124809469427768) (lf 7046766631) (lf 7046766631)) (lf 1117015867454570648) (lf 3211553) (lf 126450682773532)) (node (node (lf 11437512784544167936022) (lf 990874390923231246) (lf 11437512784544167936022) (lf 11437512784544167936022)) (lf 9076870068535266394310) (lf 3342697) (lf 1144037459110920238)))) (node (node (node (node (lf 1335431) (lf 123153624596532) (lf 1335431) (lf 1335431)) (node (lf 1040447) (lf 7305658328797149446158) (lf 1040447) (lf 1040447)) (lf 136904835899561) (lf 3375485)) (node (node (lf 3288473615) (lf 1144031961553010774) (lf 3288473615) (lf 3288473615)) (node (lf 1679437) (lf 8560181045397803286550) (lf 1679437) (lf 1679437)) (lf 17114718415) (lf 125353251864628)) (node (node (lf 1269906) (lf 1022435873004388378) (lf 1269906) (lf 1269906)) (node (lf 8855446076609906933904) (lf 14765719640) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 136905641238745) (lf 123154228805728)) (node (node (lf 1400973) (lf 1044959922616074328) (lf 1400973) (lf 1400973)) (lf 1843297) (lf 3547567) (lf 117656066375708))) (node (node (node (lf 1351813) (lf 1008919572671742010) (lf 1351813) (lf 1351813)) (node (lf 14161584323) (lf 14765113358) (lf 14161584323) (lf 14161584323)) (lf 811083) (lf 139647037456389)) (node (node (lf 14027202705) (lf 1022395190134030348) (lf 14027202705) (lf 14027202705)) (node (lf 8707854109071898132620) (lf 999900282681229338) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974899) (lf 117656804573242)) (node (node (lf 4228079639) (lf 1022408385884373028) (lf 4228079639) (lf 4228079639)) (lf 122610110882003) (lf 1720444884563640382) (lf 131950321827952)) (node (node (lf 1450033) (lf 81373255860236) (lf 1450033) (lf 1450033)) (lf 8302034753247350751392) (lf 3424599) (lf 1144046255204073500))) (node (node (node (lf 1253509) (lf 125352647884858) (lf 1253509) (lf 1253509)) (node (lf 8486466154191170060422) (lf 87970862596116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056363) (lf 139646903238684)) (node (node (lf 1237015) (lf 936826794463068174) (lf 1237015) (lf 1237015)) (node (lf 131406606491791) (lf 104464342564896) (lf 131406606491791) (lf 131406606491791)) (lf 991349) (lf 139647037456442)) (node (node (lf 15369314469) (lf 1022418282294476848) (lf 15369314469) (lf 15369314469)) (lf 8120901719) (lf 3227913) (lf 3892740124)) (node (node (lf 31339638464533) (lf 114358605185036) (lf 31339638464533) (lf 31339638464533)) (lf 107598678058756990325784612) (lf 3375461) (lf 8321974318))) (node (node (node (lf 13624270987) (lf 1008918475039309900) (lf 13624270987) (lf 13624270987)) (node (lf 15638012103) (lf 999883789738131478) (lf 15638012103) (lf 15638012103)) (lf 1957999) (lf 131948911902725)) (node (node (lf 5973155865) (lf 1044959918052671508) (lf 5973155865) (lf 5973155865)) (node (lf 132505178595533) (lf 114361557975096) (lf 132505178595533) (lf 132505178595533)) (lf 7986798679) (lf 1080977167783411717)) (node (node (lf 3825606697) (lf 16845832248) (lf 3825606697) (lf 3825606697)) (lf 2834506) (lf 3244337) (lf 139646432919580)) (node (node (lf 16711622809) (lf 6125012664882062114830) (lf 16711622809) (lf 16711622809)) (lf 1908841) (lf 3285391) (lf 1117024657037197358)))) (node (node (node (node (lf 1597579) (lf 131949717749812) (lf 1597579) (lf 1597579)) (node (lf 1564849) (lf 8560081961807954444302) (lf 1564849) (lf 1564849)) (lf 9150666052579048063144) (lf 3473789)) (node (node (lf 5435957261) (lf 1080987064193646688) (lf 5435957261) (lf 5435957261)) (node (lf 12249124496039062568972) (lf 1044957169407819798) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 13577312605488510992464) (lf 8926494772)) (node (node (lf 18143888236557) (lf 1022407286104293408) (lf 18143888236557) (lf 18143888236557)) (lf 117661905731730) (lf 1121531563521933496) (lf 1080989263820882020)) (node (node (lf 15906250893) (lf 2056412) (lf 15906250893) (lf 15906250893)) (lf 193520556703776) (lf 3490125) (lf 1080987063388209180))) (node (node (node (lf 319495) (lf 1144027563506122810) (lf 319495) (lf 319495)) (node (lf 918844288368394372) (lf 5903633724897170210836) (lf 918844288368394372) (lf 918844288368394372)) (lf 1958125) (lf 9060171804)) (node (node (lf 14161191059) (lf 1022405085738827788) (lf 14161191059) (lf 14161191059)) (node (lf 44535523106831) (lf 990906277566218266) (lf 44535523106831) (lf 44535523106831)) (lf 2007267) (lf 125351036928005)) (node (node (lf 1288063580033433614) (lf 1044959919126413348) (lf 1288063580033433614) (lf 1288063580033433614)) (lf 122610110881943) (lf 140203773386943) (lf 136347764326405)) (node (node (lf 1450153) (lf 990876589812301836) (lf 1450153) (lf 1450153)) (lf 1013430876934635680) (lf 3277145) (lf 131948911951918))) (node (node (node (lf 1384593) (lf 126452159529018) (lf 1384593) (lf 1384593)) (node (lf 4899528773) (lf 7305793440084505690132) (lf 4899528773) (lf 4899528773)) (lf 7584194661) (lf 8925954094)) (node (node (lf 963853893275631750) (lf 1044959917650018318) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8781650092566125297806) (lf 122060555943968) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8389566517) (lf 1035940073541779532)) (node (node (lf 92370185240710) (lf 124809335144496) (lf 92370185240710) (lf 92370185240710)) (lf 136904298930391) (lf 3195149) (lf 131948911951900)) (node (node (lf 4228325427) (lf 127552744914956) (lf 4228325427) (lf 4228325427)) (lf 9003074085041039229092) (lf 3506533) (lf 1144026463994478638))) (node (node (node (lf 81000833945388945089052676) (lf 1026933973060452430) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 14564335817) (lf 7969714098252183502870) (lf 14564335817) (lf 14564335817)) (lf 7584210991) (lf 8321875973)) (node (node (lf 10805780629) (lf 1022425977131155478) (lf 10805780629) (lf 10805780629)) (node (lf 132505178595473) (lf 14765506622) (lf 132505178595473) (lf 132505178595473)) (lf 16712130791) (lf 113258019799045)) (node (node (lf 11879653543) (lf 1022435875957178438) (lf 11879653543) (lf 11879653543)) (lf 15034196172) (lf 3506485) (lf 112158508154908)) (node (node (lf 1414164371814563866) (lf 999883789201260558) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 62129454243913) (lf 3359091) (lf 123151745237044))))) (node (node (node (node (node (lf 548875) (lf 112158508154932) (lf 548875) (lf 548875)) (node (lf 516155) (lf 990879888481452046) (lf 516155) (lf 516155)) (lf 136904835916005) (lf 3252619)) (node (node (lf 79174434898054) (lf 8855446079352376918102) (lf 79174434898054) (lf 79174434898054)) (node (lf 630859) (lf 7305658333195195957270) (lf 630859) (lf 630859)) (lf 8523735087) (lf 8925954100)) (node (node (lf 7969822190145161576596) (lf 15234940950) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132505178579089) (lf 14765555780) (lf 132505178579089) (lf 132505178579089)) (lf 2039929) (lf 1035945570965700694)) (node (node (lf 12416589993) (lf 1022435876628267088) (lf 12416589993) (lf 12416589993)) (lf 123710025162959) (lf 3359035) (lf 1035941170838618140))) (node (node (node (lf 1089541) (lf 1008918473160097850) (lf 1089541) (lf 1089541)) (node (lf 1515697) (lf 999903580410855438) (lf 1515697) (lf 1515697)) (lf 909421) (lf 3408255)) (node (node (lf 10805715087) (lf 1117018060235931748) (lf 10805715087) (lf 10805715087)) (node (lf 121510062301325) (lf 7674566195271317061658) (lf 121510062301325) (lf 121510062301325)) (lf 1085498367919587536) (lf 112155286781957)) (node (node (lf 2214813719) (lf 1022425977802244128) (lf 2214813719) (lf 2214813719)) (lf 1531287650886516756) (lf 2089211) (lf 1144039658134208517)) (node (node (lf 34637904994343) (lf 6493893502061884063756) (lf 34637904994343) (lf 34637904994343)) (lf 123710025179297) (lf 3342673) (lf 125352647884828))) (node (node (node (lf 1630343) (lf 1026943867054456890) (lf 1630343) (lf 1630343)) (node (lf 1630279) (lf 7969687075554907602964) (lf 1630279) (lf 1630279)) (lf 1958115) (lf 126450682527749)) (node (node (lf 14161240211) (lf 1022435872064864268) (lf 14161240211) (lf 14161240211)) (node (lf 12322920481182758518798) (lf 14765211674) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 2023603) (lf 131950455947322)) (node (node (lf 15100813465) (lf 1022425978204897318) (lf 15100813465) (lf 15100813465)) (lf 8191327264458147414166) (lf 9408965512754617893054) (lf 139646903238780)) (node (node (lf 16174686377) (lf 990879888347234316) (lf 16174686377) (lf 16174686377)) (lf 1859779) (lf 3490139) (lf 113254932627502))) (node (node (node (lf 7379454317793767374980) (lf 139646433460282) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7047028805) (lf 122060555845652) (lf 7047028805) (lf 7047028805)) (lf 8389501005) (lf 117656670355502)) (node (node (lf 2214797335) (lf 1022413882368851988) (lf 2214797335) (lf 2214797335)) (node (lf 62127843434573) (lf 7674593222366639472676) (lf 62127843434573) (lf 62127843434573)) (lf 8523817079) (lf 112159246745676)) (node (node (lf 2751782949) (lf 1022425979412856888) (lf 2751782949) (lf 2751782949)) (lf 136904298930329) (lf 3522845) (lf 117653516009500)) (node (node (lf 4228177943) (lf 5903633721598635327502) (lf 4228177943) (lf 4228177943)) (lf 108203214782563847118798918) (lf 3457383) (lf 1026943867054456878)))) (node (node (node (node (lf 1597573) (lf 1080981565829988404) (lf 1597573) (lf 1597573)) (node (lf 8523341883) (lf 7674584203072756809742) (lf 8523341883) (lf 8523341883)) (lf 136905372803301) (lf 3449251)) (node (node (lf 1187857) (lf 1080981566635507798) (lf 1187857) (lf 1187857)) (node (lf 13758980235) (lf 999903580947726358) (lf 13758980235) (lf 13758980235)) (lf 16175194319) (lf 117653515960325)) (node (node (lf 483355) (lf 1022418280818081818) (lf 483355) (lf 483355)) (node (lf 8265082710607389065360) (lf 14765654096) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 13872496543863466033208) (lf 117656066375685)) (node (node (lf 3959808043) (lf 15235416144) (lf 3959808043) (lf 3959808043)) (lf 1144037465621446862) (lf 3506491) (lf 1008923970718318620))) (node (node (node (lf 565253) (lf 1117004865827602490) (lf 565253) (lf 565253)) (node (lf 104465954111648) (lf 990906276760911886) (lf 104465954111648) (lf 104465954111648)) (lf 909411) (lf 3539327)) (node (node (lf 11879456909) (lf 1144040757646032998) (lf 11879456909) (lf 11879456909)) (node (lf 8707854109071898132676) (lf 87971265249306) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1085497268139327664) (lf 113258757996602)) (node (node (lf 4228128791) (lf 124809469231136) (lf 4228128791) (lf 4228128791)) (lf 1540295949653041222) (lf 25502392428) (lf 1117019160351539302)) (node (node (lf 91277957943850287122169894) (lf 7674512144379207122956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 123709890896033) (lf 3490133) (lf 126452159528988))) (node (node (node (lf 1253511) (lf 123153624596538) (lf 1253511) (lf 1253511)) (node (lf 127008023109831) (lf 7674566191972782178324) (lf 127008023109831) (lf 127008023109831)) (lf 1859787) (lf 8926494748)) (node (node (lf 83572884127876) (lf 15234859020) (lf 83572884127876) (lf 83572884127876)) (node (lf 122609573945487) (lf 101165807632416) (lf 122609573945487) (lf 122609573945487)) (lf 9224480056518695862450) (lf 8926494778)) (node (node (lf 12013838499) (lf 1044959919260631078) (lf 12013838499) (lf 12013838499)) (lf 9076798001593970114710) (lf 3383707) (lf 131948911902748)) (node (node (lf 483379) (lf 990896381021896716) (lf 483379) (lf 483379)) (lf 107598678076773038304280644) (lf 3408225) (lf 126450682773550))) (node (node (node (lf 9597722763) (lf 9150548943038434689100) (lf 9597722763) (lf 9597722763)) (node (lf 13490512069) (lf 5903651740395191353366) (lf 13490512069) (lf 13490512069)) (lf 15906676941) (lf 125353251864622)) (node (node (lf 5972893717) (lf 1022435872601735188) (lf 5972893717) (lf 5972893717)) (node (lf 101553310987325458780586000) (lf 14765309990) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8523800679) (lf 1026933971449659397)) (node (node (lf 3288670245) (lf 138003608961080) (lf 3288670245) (lf 3288670245)) (lf 1117012018962432152) (lf 3244321) (lf 131948912001052)) (node (node (lf 1515577) (lf 999881590177972238) (lf 1515577) (lf 1515577)) (lf 9076870068535266394278) (lf 3359083) (lf 125352647884846)))) (node (node (node (node (lf 1597575) (lf 125352647884852) (lf 1597575) (lf 1597575)) (node (lf 8523341871) (lf 7674593210272011567118) (lf 8523341871) (lf 8523341871)) (lf 136905372803273) (lf 3391869)) (node (node (lf 5435957263) (lf 1026943868665102432) (lf 5435957263) (lf 5435957263)) (node (lf 44535388872717) (lf 990906277297782806) (lf 44535388872717) (lf 44535388872717)) (lf 1974385) (lf 126452763508788)) (node (node (lf 1269898) (lf 124809334964250) (lf 1269898) (lf 1269898)) (node (lf 8855446076609772716176) (lf 14899937368) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 136905641107641) (lf 1035953267547095140)) (node (node (lf 1450149) (lf 15235481688) (lf 1450149) (lf 1450149)) (lf 53332287299617) (lf 3162439) (lf 1144031961552699420))) (node (node (node (lf 1613957) (lf 1035941170838618170) (lf 1613957) (lf 1613957)) (node (lf 1613893) (lf 1044957168870948878) (lf 1613893) (lf 1613893)) (lf 811051) (lf 8925855772)) (node (node (lf 10134659219) (lf 1022398488668962828) (lf 10134659219) (lf 10134659219)) (node (lf 8707854107422429315212) (lf 990896381961420826) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1666396741098553394) (lf 123151745236997)) (node (node (lf 4228079631) (lf 1022413883442593828) (lf 4228079631) (lf 4228079631)) (lf 119311441748119) (lf 210015244697662) (lf 1144046255204073477)) (node (node (lf 1369121227842846736) (lf 990874390789013516) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 1013431976714764448) (lf 3473751) (lf 1144050653250650140))) (node (node (node (lf 1384581) (lf 1144039658134208570) (lf 1384581) (lf 1384581)) (node (lf 8486466157489772093574) (lf 7010510426915794632724) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1663147) (lf 139646432673799)) (node (node (lf 712727) (lf 1022431474152505358) (lf 712727) (lf 712727)) (node (lf 8781650092566125297862) (lf 990900780410650656) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8121131061) (lf 927853682484691020)) (node (node (lf 1026913085091496068) (lf 1022424879364341808) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 66526963769431) (lf 3260681) (lf 113254932578332)) (node (node (lf 11363716797751741530132) (lf 1044956069225103372) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 107598678076771388835266596) (lf 3391845) (lf 139646432919598))) (node (node (node (lf 11476885643) (lf 9371954907919625748556) (lf 11476885643) (lf 11476885643)) (node (lf 14027399365) (lf 84672461881366) (lf 14027399365) (lf 14027399365)) (lf 7584211047) (lf 131950321729582)) (node (node (lf 10805780631) (lf 15234924564) (lf 10805780631) (lf 10805780631)) (node (lf 123709085573321) (lf 118759604551736) (lf 123709085573321) (lf 123709085573321)) (lf 974951) (lf 1080977169192976462)) (node (node (lf 7046832169) (lf 15235268670) (lf 7046832169) (lf 7046832169)) (lf 2834458) (lf 3309873) (lf 927853678659469340)) (node (node (lf 136351858360472) (lf 7010456380421731205134) (lf 136351858360472) (lf 136351858360472)) (lf 62129454243941) (lf 3408241) (lf 131949717749806)))) (node (node (node (node (lf 1335443) (lf 1144046255204073524) (lf 1335443) (lf 1335443)) (node (lf 1564833) (lf 96766553096206) (lf 1564833) (lf 1564833)) (lf 8855486620552901755048) (lf 3506557)) (node (node (lf 3288604689) (lf 9372026976508780085344) (lf 3288604689) (lf 3288604689)) (node (lf 12249124497688531337228) (lf 14899396630) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 13577312605488510795824) (lf 9060712500)) (node (node (lf 15944730714125) (lf 1022408385615937568) (lf 15944730714125) (lf 15944730714125)) (lf 5973254165) (lf 1121531563521802424) (lf 1080989262411497479)) (node (node (lf 1351821) (lf 1859806) (lf 1351821) (lf 1351821)) (lf 123710025212121) (lf 3359055) (lf 1117015860944044060))) (node (node (node (lf 581639) (lf 1008923970718318650) (lf 581639) (lf 581639)) (node (lf 8412634141899923931268) (lf 7969669061156398088212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1941731) (lf 112159246352412)) (node (node (lf 10403111059) (lf 1022407284762116108) (lf 10403111059) (lf 10403111059)) (node (lf 43435743043599) (lf 999913476820959258) (lf 43435743043599) (lf 43435743043599)) (lf 2007251) (lf 125353251864634)) (node (node (lf 1318945) (lf 15235055652) (lf 1318945) (lf 1318945)) (lf 135804250415255) (lf 1148555360443678942) (lf 136348368339064)) (node (node (lf 16174686377) (lf 84671790792716) (lf 16174686377) (lf 16174686377)) (lf 827491) (lf 3359067) (lf 136347495333934))) (node (node (node (lf 1646737) (lf 1144040757645852730) (lf 1646737) (lf 1646737)) (node (lf 5973286983) (lf 990899680093700116) (lf 5973286983) (lf 5973286983)) (lf 8389533805) (lf 112159112134702)) (node (node (lf 117657945956486) (lf 15234875406) (lf 117657945956486) (lf 117657945956486)) (node (lf 8781650092566125265038) (lf 14765260832) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 958565) (lf 1080976069681348684)) (node (node (lf 1035920284480454790) (lf 1044959919931719728) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 123709622509721) (lf 3244301) (lf 8321925148)) (node (node (lf 3825623079) (lf 6124985643284297842702) (lf 3825623079) (lf 3825623079)) (lf 8707908163813707907236) (lf 3539301) (lf 1008919572671741998))) (node (node (node (lf 9887797112474236461060) (lf 1080977168588996686) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 15638077641) (lf 990879889018322966) (lf 15638077641) (lf 15638077641)) (lf 8523735143) (lf 8926494766)) (node (node (lf 12416393365) (lf 1022431474689376278) (lf 12416393365) (lf 12416393365)) (node (lf 123709085556937) (lf 14899724350) (lf 123709085556937) (lf 123709085556937)) (lf 16712130775) (lf 113258624155726)) (node (node (lf 12416524455) (lf 124809335324742) (lf 12416524455) (lf 12416524455)) (lf 1835229) (lf 3522869) (lf 1144026463994478620)) (node (node (lf 1414162721943142426) (lf 84671925010446) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 66528037642341) (lf 3391859) (lf 131948912001076))))) (node (node (node (node (node (lf 1138821) (lf 1144026463994478644) (lf 1138821) (lf 1138821)) (node (lf 8523341883) (lf 999887087736193038) (lf 8523341883) (lf 8523341883)) (lf 136905372803303) (lf 3375481)) (node (node (lf 927820697673220230) (lf 8486529212276024311894) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 647243) (lf 96767089967126) (lf 647243) (lf 647243)) (lf 7449731119) (lf 112155286732805)) (node (node (lf 3959660571) (lf 16845553686) (lf 3959660571) (lf 3959660571)) (node (lf 132506252353737) (lf 127556503011396) (lf 132506252353737) (lf 132506252353737)) (lf 66527500640313) (lf 1080981565829988357)) (node (node (lf 15637815465) (lf 124809335406672) (lf 15637815465) (lf 15637815465)) (lf 140202833862871) (lf 3391803) (lf 1080977167783411740))) (node (node (node (lf 106501) (lf 1026932871938015290) (lf 106501) (lf 106501)) (node (lf 1515681) (lf 8560145012202737745934) (lf 1515681) (lf 1515681)) (lf 893027) (lf 3441023)) (node (node (lf 11879456911) (lf 1144039658134405220) (lf 11879456911) (lf 11879456911)) (node (lf 130306155323533) (lf 7969714100451206758426) (lf 130306155323533) (lf 130306155323533)) (lf 1085498367919587504) (lf 112159112134714)) (node (node (lf 2214813711) (lf 1022431475360464928) (lf 2214813711) (lf 2214813711)) (lf 186924761907220) (lf 208915598835820) (lf 1144039658604183652)) (node (node (lf 26941189316623) (lf 7674485122781442850828) (lf 26941189316623) (lf 26941189316623)) (lf 123710025113761) (lf 3375445) (lf 1144039658134208540))) (node (node (node (lf 79791760605869320014184452) (lf 1035951066443415610) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 56630151028807) (lf 990876590349172756) (lf 56630151028807) (lf 56630151028807)) (lf 2056431) (lf 126452897726492)) (node (node (lf 7748434236364146507923) (lf 124809334849548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12322920480632667160590) (lf 14899429402) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2056419) (lf 136347495383045)) (node (node (lf 15100813457) (lf 936839988602601510) (lf 15100813457) (lf 15100813457)) (lf 9076798002144061571222) (lf 3416479) (lf 3892690972)) (node (node (lf 16174686353) (lf 87970325725196) (lf 16174686353) (lf 16174686353)) (lf 1859747) (lf 3539291) (lf 117653516009518))) (node (node (node (lf 1138699) (lf 927853681746493516) (lf 1138699) (lf 1138699)) (node (lf 5973352521) (lf 14765162516) (lf 5973352521) (lf 5973352521)) (lf 16175177957) (lf 117656804573230)) (node (node (lf 5972893719) (lf 1022418280415428628) (lf 5972893719) (lf 5972893719)) (node (lf 53331750412361) (lf 14765293604) (lf 53331750412361) (lf 53331750412361)) (lf 8121147495) (lf 1144026464598868044)) (node (node (lf 3288670247) (lf 1022431476971077688) (lf 3288670247) (lf 3288670247)) (lf 1117015867454570696) (lf 3408159) (lf 123151745237020)) (node (node (lf 11437512784544570687526) (lf 7010438366023221690382) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 108203214782563847118798886) (lf 3506535) (lf 1080987063388209198)))) (node (node (node (node (lf 1138823) (lf 1026943867054456884) (lf 1138823) (lf 1138823)) (node (lf 516143) (lf 8560027918612425900046) (lf 516143) (lf 516143)) (lf 132506789388489) (lf 3187075)) (node (node (lf 1140973581) (lf 9372026971011221946454) (lf 1140973581) (lf 1140973581)) (node (lf 13893198019) (lf 104463671476246) (lf 13893198019) (lf 13893198019)) (lf 17114718439) (lf 123151745187845)) (node (node (lf 10403070090) (lf 1022425977399590938) (lf 10403070090) (lf 10403070090)) (node (lf 8855378520966094717072) (lf 14899871824) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 113643491687329514818043960) (lf 117656670666838)) (node (node (lf 1400995) (lf 124809335472216) (lf 1400995) (lf 1400995)) (lf 123160269340878) (lf 3522875) (lf 1080981565829988380))) (node (node (node (lf 1155205) (lf 112158508154938) (lf 1155205) (lf 1155205)) (node (lf 13356277955) (lf 114358739402766) (lf 13356277955) (lf 13356277955)) (lf 909387) (lf 9060712453)) (node (node (lf 14026940557) (lf 1144046255204171888) (lf 14026940557) (lf 14026940557)) (node (lf 8117504253868195217548) (lf 7010510430214329516058) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 974965) (lf 117653516009477)) (node (node (lf 4228128783) (lf 1044959918857977888) (lf 4228128783) (lf 4228128783)) (lf 1540295949653041174) (lf 208915598835820) (lf 126452763689062)) (node (node (lf 91277957943850287122169870) (lf 7969660049559096819724) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 123709622460577) (lf 3359063) (lf 1144040757645852700))) (node (node (node (lf 1646727) (lf 1144037459110920250) (lf 1646727) (lf 1646727)) (node (lf 7896134315035445444742) (lf 7969714097152671875092) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1859755) (lf 9060712476)) (node (node (lf 10000416900) (lf 1022398488803180558) (lf 10000416900) (lf 10000416900)) (node (lf 122609439694991) (lf 990896382364074016) (lf 122609439694991) (lf 122609439694991)) (lf 2007157) (lf 9060712506)) (node (node (lf 11476983971) (lf 15235072038) (lf 11476983971) (lf 11476983971)) (lf 1777753) (lf 3178761) (lf 8321875996)) (node (node (lf 12013813906) (lf 990899679556829196) (lf 12013813906) (lf 12013813906)) (lf 107598678076773038304280612) (lf 3490145) (lf 131948912001070))) (node (node (node (lf 10403045515) (lf 963882478765523020) (lf 10403045515) (lf 10403045515)) (node (lf 14027399367) (lf 7010456384819777716246) (lf 14027399367) (lf 14027399367)) (lf 1941733) (lf 126450682675205)) (node (node (lf 3825475609) (lf 124809334915092) (lf 3825475609) (lf 3825475609)) (node (lf 101553901350691461164236816) (lf 127554489745446) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8523800663) (lf 1026933973664432206)) (node (node (lf 3825541157) (lf 1044959920468590648) (lf 3825541157) (lf 3825541157)) (lf 9150593986187843141784) (lf 3408175) (lf 136347495383068)) (node (node (lf 8120639541) (lf 82472901722126) (lf 8120639541) (lf 8120639541)) (lf 9076843046387410583718) (lf 3457387) (lf 1144039658134208558)))) (node (node (node (node (lf 1204363) (lf 1144039658134208564) (lf 1204363) (lf 1204363)) (node (lf 2080959) (lf 8560036925811680657422) (lf 2080959) (lf 2080959)) (lf 136905372803241) (lf 3416479)) (node (node (lf 2214731789) (lf 9371972933313251541088) (lf 2214731789) (lf 2214731789)) (node (lf 12249124497688531386436) (lf 114359276273686) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 62129722695761) (lf 136348368306228)) (node (node (lf 10403070090) (lf 1044959918455324698) (lf 10403070090) (lf 10403070090)) (node (lf 14430134467) (lf 1818844) (lf 14430134467) (lf 14430134467)) (lf 136904835801273) (lf 1035953267681312868)) (node (node (lf 11879620749) (lf 16846094424) (lf 11879620749) (lf 11879620749)) (lf 193520556769360) (lf 3342663) (lf 1026943867054456860))) (node (node (node (lf 122887) (lf 1080977167783411770) (lf 122887) (lf 122887)) (node (lf 6778626117) (lf 14899331086) (lf 6778626117) (lf 6778626117)) (lf 614443) (lf 9060073500)) (node (node (lf 10403094675) (lf 1022399588180606988) (lf 10403094675) (lf 10403094675)) (node (lf 8707854109071898083468) (lf 999903581216161818) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023669) (lf 123154228576314)) (node (node (lf 4228046863) (lf 1022418281489170468) (lf 4228046863) (lf 4228046863)) (lf 122610110881991) (lf 210015244632126) (lf 1144046255673950320)) (node (node (lf 11216124826914795094032) (lf 7674539165976971395084) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1013431976714698912) (lf 3490135) (lf 139646433460252))) (node (node (node (lf 1646725) (lf 1080990361923141690) (lf 1646725) (lf 1646725)) (node (lf 8486466157489704943750) (lf 7231871355800711905300) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9224444023323630321834) (lf 139647037456412)) (node (node (lf 83573018345606) (lf 1022435872199081998) (lf 83573018345606) (lf 83573018345606)) (node (lf 8191291231262545068174) (lf 990906277968871456) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8389566565) (lf 1026932874152804428)) (node (node (lf 1368103) (lf 1022431476434206768) (lf 1368103) (lf 1368103)) (lf 8120967257) (lf 3293449) (lf 117653515960348)) (node (node (lf 93091568007182266614972436) (lf 14765096972) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 128108474179749) (lf 3424613) (lf 963882476215304238))) (node (node (node (lf 13624369291) (lf 1035940072803582028) (lf 13624369291) (lf 13624369291)) (node (lf 14564270277) (lf 7010483406417541988374) (lf 14564270277) (lf 14564270277)) (lf 8523751535) (lf 136347495284741)) (node (node (lf 12416393367) (lf 1022405086409916438) (lf 12416393367) (lf 12416393367)) (node (lf 132506252353743) (lf 14765457464) (lf 132506252353743) (lf 132506252353743)) (lf 974935) (lf 1080977169327194190)) (node (node (lf 7046897705) (lf 15235317828) (lf 7046897705) (lf 7046897705)) (lf 23220273178) (lf 3375413) (lf 963882476215304220)) (node (node (lf 1414164371814629418) (lf 7969687072256372719630) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 66527500755045) (lf 3457393) (lf 136347764326446)))) (node (node (node (node (lf 1597587) (lf 139646433460276) (lf 1597587) (lf 1597587)) (node (lf 12819308721) (lf 8560117990604973473806) (lf 12819308721) (lf 12819308721)) (lf 9150634525732254580904) (lf 3539325)) (node (node (lf 5436088337) (lf 1117015861212676192) (lf 5436088337) (lf 5436088337)) (node (lf 114912724082829) (lf 127553416003606) (lf 114912724082829) (lf 114912724082829)) (lf 132507192074449) (lf 139646432870405)) (node (node (lf 18143888187405) (lf 1022413883174158368) (lf 18143888187405) (lf 18143888187405)) (lf 186924762071108) (lf 9187586568371679461560) (lf 1117018060839911524)) (node (node (lf 1062946280492531852) (lf 2056414) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 123710025212113) (lf 3457359) (lf 123153624596508))) (node (node (node (lf 1171591) (lf 1035945568885194810) (lf 1171591) (lf 1171591)) (node (lf 1026930679425286276) (lf 990874391325884436) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2056429) (lf 113258757996572)) (node (node (lf 12013723795) (lf 1022418279878557708) (lf 12013723795) (lf 12013723795)) (node (lf 12322920481182758551622) (lf 999917874867535898) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2056439) (lf 126452763508794)) (node (node (lf 6509830173) (lf 1022413883576811558) (lf 6509830173) (lf 6509830173)) (lf 122609976533143) (lf 1148555360443678910) (lf 1144050653250650117)) (node (node (lf 1450129) (lf 6493974566855176880140) (lf 1450129) (lf 1450129)) (lf 843875) (lf 3391835) (lf 8321925166))) (node (node (node (lf 1384601) (lf 1117024657037197370) (lf 1384601) (lf 1384601)) (node (lf 7047028807) (lf 8560172037099036901396) (lf 7047028807) (lf 7047028807)) (lf 7584194637) (lf 113254932529157)) (node (node (lf 117657878806662) (lf 16845488142) (lf 117657878806662) (lf 117657878806662)) (node (lf 8781650092016033906830) (lf 1044957170078908448) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7852564533) (lf 1117004865827602437)) (node (node (lf 1035920284480454790) (lf 15235153968) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 136903762043081) (lf 3375389) (lf 139646432870428)) (node (node (lf 3825623063) (lf 7010429358823966933006) (lf 3825623063) (lf 3825623063)) (lf 9003056068993060733092) (lf 3359079) (lf 113258019799086))) (node (node (node (lf 13758505101) (lf 9372026966613175435342) (lf 13758505101) (lf 13758505101)) (node (lf 15638143177) (lf 999887088273063958) (lf 15638143177) (lf 15638143177)) (lf 7449927759) (lf 139646432821253)) (node (node (lf 14563877013) (lf 1022435872735952918) (lf 14563877013) (lf 14563877013)) (node (lf 132505178579145) (lf 127556100358206) (lf 132505178579145) (lf 132505178579145)) (lf 17114783975) (lf 113258758373454)) (node (node (lf 15637749927) (lf 1044959921408114758) (lf 15637749927) (lf 15637749927)) (lf 15034196172) (lf 3424567) (lf 963883575726948380)) (node (node (lf 11584834533905444192282) (lf 6493974567954688507918) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 66528037642313) (lf 3424627) (lf 8321974324))))))
set_option maxRecDepth 524288 in
private def p16599 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6b62b885e5091a06b40d983e687d3012402a800b02b625cc100803508a60fa433686bd0e2a2a140e083bf02b213d4240858b12a217e41f985e507cd0fa60e484db040200bc019846107d2196c0e0819f031616122bfc57f0382067c0c5848508c2136c3108a52959305641f34a5396ea1afa1f4c04900aa002c0ad897300a2001c04283e89417056452943e988c2136c1008b4b0012014c02480d708c2136c10080330d7e056427a848107d1260e24286208aff00d42298bad0e4d0fa6505852903920ef430d86190bf218342f2857f07d20f9c0f3824507e60f2c0e989829507135c230852892e70f0c4b94a0b9506282c10e812b15912efe27c8996977b0354306857f03d106ce1f981b3094d242608e8908964f123417b82dc950b06345934a5381aa09245424973880e13ec4b949c794a6271c08e8aac975f123417b84a8969b101c24484a68c4314a45a686208b3f17e42cf4bad88c2136c3688681169706340e5858583ee2d2c2c24bab839e133252fc62d16e5241e33e869b120e101c397848107e600d42298723077a00bc01981c1033e062c36681cb09ea056410183e716a607da52dc44b0951295e571858a92db0e141dc4907920e00cc49e8907006a114c3918977079626820b2c165129901f6023896d00f9267e24682f70949265e245853e930700c401a8a5714b60f8c52f4951805e00cc253844b033d241e4a884b70092002c02a867d02b625cc39784f50902260c48387449307122c5d6497389120fb24a8c38d12a21d1427c848b0a36129c10f853e92a300d4229872312a21bf424684a505c20bcc3718463046e0a141b98599052d258627e835b0a312546241867d09e2241e0e0890688a70f042294907805e00cc34d819f03161b3410585390396199e3128b2b03ed114e271840d07b10e361c6802f00662ebc22986670946067a2ecc5f90bb1199e2238666920711f41f248df8c0a154c023438d888e0e34333c1c1095117f62eb860d0c3112fe1b280648973185c2fe84b4871b2ebc5d58903097e12e41c6851d09462d1c4cb8961099212fc020803f0086011448388df12a2260c1a481a70656199a4b6c55b0aa1252e2b68142871b0e34481c309060a267a1c6c517082e0e341d18bb90082240c4a581e112d9252e021894a871b267c179838d008601044b9890703c225421c6c52500ca0d841c64bbb81f2035a5dcc365176f0c240324bb583d2189c5d9c60d0afd2ec626f85ff8c1a17fc25a4b539732162a308c4f3065a2d4c1f2455b8c22156a5d7c447175b07042534bab897e111c25c8415094a09ec28c499f86f6266a1c6c38d133d16e62d383228b470bbc2dc86050b452ea60548064822b040c0324113822a005c0894ba7838e07140324ba586e613642148526974707340868b4916652e862c785930b8d2e7e29284ff091e14fa59ec207165d16f659e85bc8b6718342d945a18ba216825cec103030a02cc0324b9b8b26163a2c0c581173317e42f24b97840e2c725cac24d07d5188631085850a662e4e25981f68b9b17341cc4b91967e184a2cec6130c4616725aac3bf16a92e3e1098b2e971b13b423e85309717029c0434b8984920f925c3c06f02212e1617982d88aab15540234b8388d212922f7c4770a6110e62f784389703122c29e4b7f81aa2a725bec5010a7918561248b088a8f151c30a4b77850a0dca297c5bf0a5e0dd22a6cb770b6514be2de85310a9a12bc2974b7b8c4616f22e7c05d00c205222dfc6250a8e16fc1ba454b8a96173a1b5c47716890d9e1bf8b1686970d9c030836a868b0d2c261834496f3121427882110a652dde306862696eb149c2a48b7389da11f42994b71877e0fa25b7c3c30922093428183f096db05fc0bc83da82bb0f0c1e3815c8bdb15342f684388b8b10e430986230bd9106e2e2841b16892dae2a585c496d311945abcb5716cf149c5b2c61316c715342de8b3696af0a1c24184af16ae14c25b0c6170b7d2d6623b8b590a610c4618885be8bc7178c3134b5f878a0f1c0114b5d89de14c25adc6130a9a18845a24b59850a2d5e31285878a8e16fc1b94549969a188215ec3bf0b0e162c2a385490ade17842f781b107d20af421c45e38c1a178a5aac24907d12d4e2f285f90b692d460c681cd03fd16662de86230b312d3e2de8b4d8c46184a571c5f90ae103660458089002e016406c45f38086056a2aac5f30aa9183e1178250817700cc0bc814b02a902e605d80b90999034601880d086730ccc19c84cc819702dc065459595c6126456c454f8786149427f84cc800705e4021814b02bd000600280030002011c125854f0c1e16522b3c5870c2e159a5a5c54d0a5f184c2974b498b1a152c2e28374827308240418138968f07c40f98064968b13c41098538968712d40fb85ff0c1a162205ac0b5019d2d0602c83688be3166c21c854b0be12cfe3118584965b2cb42994b3d8c46172a188c5470c490c2e185805d06212cee1a8839696730f041ec4b37850e0dca59ac2770a312cce08681fe966313642954b2f89e214d2594c10716521534309852b095e12c429a81f9165b1894595c6170b0d2ca62c2862103f212cc29a4b27839607da592c5bd0b7e15342a386130c4a149c212853096471344590c4650a512c7e0e681fc963b04340fd4b1b8c46188220dc54b0c55106620c80630835) (q (ReplayFast.packedGroup 6 0x12cc27b81f9108122261b98375050e04243c34809911217045b585b30c3a2024614c1c909b617fc406c4270a5120264448809101a206406a82490661222627a84f711111806086841b8c020dd4218841a97bb13c40e484e118520dcc217843317ba2d12614c4f10b822dac2ff862b085a2d122c0c4f502b2056c2c081e6984f13c45f94c25877e13d42ff4c23821a04243b64c21821216fe2df8534983f136c29541af8106121c0d74bdb821a07345ed4c1d8ab2184a606c10b1819179e27585e68387020c24381c2983707243fe4c1981aa0cba5edc60106ea10d45ed4c1781aa13dc1a8832e982b035427b832e98270a1c04184870585304610281cd03f12d265a481f8981f03e406e4c0d969217523a6c74d0eda302e0c68600981305f40b04c0780b6017c0a4431580b20c52602c10703f1300e07a80d6980311bc1f04bff80b20dc25fec46d047d2fee26c8bb8965308345944bf589ca2fd2038c07101152fe612682d497ef08cc11d453d89fe123c29e4bf589a22fc25f9c4d917e32e9459283730c4a2fc22a6c54d065d2fc6217853097df0fcc12283ea880b152429443ef89f6101428c851b069e07c4196824507d60fbc21d85f302960f6a5c0cb810c392fb6092832e97d714a45c881f897d3020c5104be7824a2a3a5f2c17f0be52f8e0a885f297c31364590427384e209cc28c4bdf8b5e181a1ecc41107b108e6236823916712f7625c862497b72dac25a4b4b846e2d2a5ecc06f01092f5e2a3860897ab007c1284bd3831210722e6c351174a17322f3c4d106ae2e94304850c8b430a1c2f085e716c216842db8379058e04c41984bd18b6617025e7c5750aad2f3600c810e979701bc04541b78aae15d40db4a5788c6295a5a5cb4b16ed16f609f81090b792e965b085471749260e0378982979301bc0434bc785e20a2416a4bc589f214f25e1c34f0a412f0612a86149583044c0868ac0977f072c0ff45bd86ea16f41cc4bbb879a0c7c2d685da977311945bb8b4f0a4d2eb6054808896eb0a1c5ba83729747167c2e14b958926183a5c5c357072d2e2605881488737049c1cd4b818a960e5a5bec493071214f25bac5c30b3e0b0a5b6cac7024a2a725aec08314652d46504812d13dd06fe0c3841c837706fc0dd4b4b863e2cd62d485c0959f134c1ab850895930a141bb4a5f868a0d0c18c80d694af08dc1e64a5386aa1422483c12b15c1240e27c8695892614f2311c0a701110b5e22482d6837706ec0324617845e094a308c3530a110af624382bc80fb009c03e40c7807e031a306c3c10d29182e1df86108c070c1c5dc4601840a2e8a1ecc3c107b117e62798b888bef0efc48345e5877e240a2efc4fd0bc9036602080d88bab080c5a843cd877a0f321f2c3bf07c901ee013807a849700f412543e7877e0f9a2e8c6170ba9156631185588b5f188c2ef45938c4616ba2c1c5930b0515f62c9857c8ad3164c2b445658b2615922dbc5d10b6d16b62e885ac8b3717442cd45638ba2158a21cc5f9087117ae2fc85f68baf183430545798c1a15e22d4c60d0b51172630685d68b2316442f545a58b2216922cbc5910b2d15d62e48574896b180c25a45fb8c0212d22acc5fb0969011e2ac80468aaf155c02345518aa2011a1e7c3bd079d0f4e1de83d287a30ef41e843d5877a0f520d9c46b036527360208bba937714945df49978a4a265a4c1c03f17150bee23482fa92e714945c0460f8a4a2df20bcc1790be518161e08b6c8ae70114307455389062d72065c0310195057e021815e84a701141294257808a095a128c04504a1093e022824e84ab011412a45418a4a150229fc5250a7d150e29285428a7b149429e45458a4a15120b0c04302c102060178080819f00c4067408b807e022a1f8c3c307e102d601880b481b7010406d40df8082037a06ec04101b9022601f8088810b00fc0424087807e021a066c0310199035e02080d687b70f041ed43df87820f7a1f7c3c307dd0fb61e183ec87d70f0c1f541558066055211ec035047908ee01a823a848300d4120423f806a08fa121c03504850f761e083dc87c30f041f0445388ce114a0aec04302b906e602385530c0a15cc0dc444f94ae06c2063c08500e201cc22b4079899a031c227844d00f22d7a483c47d07cd1fc6271840d0a311c9e27e848d0786101c5ca46a1808a0d1229cc48109da14e234ac3c7089e05540cf41c385060b8c16141b3838606ca1ecc4e3166a0f62291c48508fa1fc2290c521096e148a349c9cd14b2047c56744bf86c612fa345c119023e26ea310c0f901ee14722f2c3610691163e14482da8aff0d841a24571955229f40988a0487d3003c008811085f7123417984a88367123417d84a8835b163c2c98a5e82b70efc24084f5159101261c68907006a114c0d68bbf0092196434986850d42118426b818d02b501261c681ad0092241a0adc20b130501265df803508a6012433686bd0e4e07044a8820b090a2d341f98a850e2a162c1df84ed0bf21794564404989b62efc0178049001600cc02a846102b625cc0d9865b0d0219c40e0819f040e11f40c58620836706cc10182110da106ce02480550016056c4b9802f006615fa0d6c907006a114c024800b00aa08040ad89730366196434986850d2a0ef4230818d039a07dc0ac84f50902162c15e85f9035a1a2a0d9c3e9120d) (ReplayFast.packedGroup 6 0x116c1fa83cf19bd10162028532976f0c1c5db4b91906e2e445424cdf87ea056a66dc1cb180917861df85e097c7117466d4179806a05e2262c4c517c52cb62788b2c83d713d40f5474d89ee1d325a5c4dd1695183621e860c99bb123c66e4ccb84ee0db265ec183199532e61668bac996f040465e4c81874632da630c3af197117e623f85f8972f119c63045f789da17da2f2c4ed0bc909b61368c80887f09dc648438d887e0e322b9c26d0ae52cb61038b2d172d337627f8be499b7101429b4cd99736187c295440f89f225ca11cc40f04710dde5b583768ccf0c442994425884a10ac3334cd784fe0dc208ac1850229335613d836c999709e46654c4f89c60f6a0bcc3010612313c11d4077802a08fa03ac07700ea115a0a5c14b02f1334e246828908d2115a668c501132d2ff605380c6852f0a0c14b44c3897a130c28e45bb84de09422aacbfd056508c630d85d907a908be2aa85bb06b1031611d822f04620b52061c0c5018501a6034808f00f5333e01e894a999b04041b84cb5820232d2665c3d7083d332613c823e9907320c0aa408185520202663c1030a2e09fc1b6422f845e09b411d4cc584ee0da2661c06b00f51516280838b0a8933062068467094d32fe03680a30101150e2498542997b09ec1d7836e84bf00f412f4cbb801200440324cb984f602c418645e1897217845b84cb784f603e419d8368989b09e46264cb5805e02ac032454589261512659c4d10a512e561c58b94933f119c4cf4cb187420522657c05d00b608fc0108154968303fc06645d180ba2d021e7c3cf0ba217825afc06f16bd32b64898395122132ae1ca89689277024446a416b91c603b4494416582d6059449d4ca981e203a44764ca78142024c46a416b82e205ac4994ca5812e027c4614ca3855209024aec98b072a264a49fc93f12ba059c4a6493f82ea05ac49f463784e218da4c8c989072a2642650c8ed072a23aa64fc0fb01a1327609085638ac61632644c3c1078e322264dc0170101248e1e5892291f700f401c88fa993302740dc49958982132c1e183c506920d1c164825092e326844ca850712e1325e0fe8c95886e0de259ac3c1078e060c0aa4323966a0c8a5ddc463046e2eea649c977063a2652648c3c1078a08fa31bc3c3078a0cdc12941b7834e06da31ac6350c6e019213ac995131a0e54498423d854609d411e4c8f83c223da646c0fd01a106b610581ad1509322e463811f11dd2f3e5e781b4815f02bc1864273898212ec1394c8983020552643c3c10786018402f841c990b0a1c1bb4c8388de2ce2640c22f047d31fe62980d682fb05f40af4be587e22f941f54c6798ce14a263ec3b9028a051c63c841518f712ac115852098f32d1c03284170a4131de1c083b698eb035c1a24c7385120bcc4464c718912101c2524c6f880a14c2256cba7095712b421d84aa98db11a418084a48bf30efc2fc4bf189de2fc2635c45d16cd142627483550a4e2f5c284439b839213dc2ac42c385d20a1c23c845d0a4e186c309861d0b3e2dec2a582c307360dda631c24d186a318c1a683f1139a05fc00e85f298d3091417082d498cf16bc3094c658c3617ac24d4c63849a140c1a1494b91be252a630c40309121292307c48b0c1d317e1c4890298bb17642e143cd879a0a5c257c59b0bb507a625884af099e2ecc2d981e9065e07b41a7851c8c1709243054c499892189a3dec4d109b61ef22c1c45d0b05316e22e85268bd3117441b458389b2149a0f5c15b02b217a42c181ea97c7102c5f183f098b3273405f80c118af144c28884cc98ab036c629c0c1017e1332628c06d0146021215bc43b08920ac2157c2b708820aba155c2ab0542115a5e6c0fb01990b7600e8bcc85af0b5c16e458f8926163a153c43b08920aca12fc25f11bd0a7e14f82a708ad313e00a80648bf72e642fd4c4d87ae08fa061c0c3099905360a68154989701b405180868ccf199c2994c498bae142a30bc2671315159e1368616827308240c681390ace07ea623c0ff01a13116080836900ba0522621c0f501b931060528088987f12142994a01826228020eac57903a930f606481d4984b07246124c3b89a214aa611c46318450a16142829a987318ac5c74c37831a2c7260dc4e5183530d62488503049a0faa619c27f084530c606487b2842b085429a4c2f841230b60c68b32985710ac0fe452d885614b2614c10906e9308e11b83d498430a1c24382c69837149c2a485349693042c5a44c0d840a2fe60e68bdd821a2d22454c2f1111f0a24446c49117f1217e219837283f307e46118113158d1fce27c854088371fcc605885e83f307e420d8889915e20264048b6b0c562d1424287f4901320241ba487f88fa3094406c6271689106e0fc841b10fe20321f7c4e307dd21fe10984f118422f743ad480d911e13dc3d9810906ea17045b5861d101920de26d8528901304243d8441b86fa0e140fc8c23101221fc20d88369013308c14383770b8e2dac5cd862b101230444314841842614d2406cc29103920262418b4483f30df41c3838903f2223443e80d509ee0a1c1b985c1176616cc1988245049222a427f8b9f091e0fc4100815710c207340f547bb839a306a3a6c0d5096b0d4c19741f99112171c5b58b9b0c3a308c3a68809173e08040fc87bb0392136c40684b48f771ff460687ba83f3))) (q (q (ReplayFast.packedGroup 6 0xa5e2578296886314dc29a8431172510e60c684388be308dc23185f090b3167c609485789ee2f6a18fc351063d17c617185f090a309141fa85e486d72a0c3098b1b06d5211e2778bf2907f11845b34835831a073421c858b185d168627985a0816702cc187440589e21012414c49118c51f362e1859f18411dae01e803b169d199e33383748e9b13946248d3a8c230fe41fa88a48b9b214c5a5882e87b3138c24584f907b1116642d845906fa18443a68add1a8211644238b950b9a20fa3a6c4590ed6211a22cc4590c231f3442e44599a4620fc5fd882909b22e942d886090e9a20d45b3845908ba118442b88510602122c25283f3081a184442c474d8712240c3a688589a4713643e6885d172a325441a88571a462d9a3e6cba50c4a2de43e64d4385aa2e7613882528ed704fc3b543d988ce103466087f107b212945ce851a9a8320d43e68083188228ca694c1131a5120ce08988329a7f1034696c1c1095514c6272853086472cdc06483228973072427084b89a5304245634d2388ba216a68cc469105d341e06e80d709fa314a681c01700b2033267fc46919fd2f8e2778be2984713746114b4f89da2d3a061c4690185295e26e8a5698db11a425345ff88c60a5a0eec1cd03ba30da186c27b0619109e0ef8529084e10a42ff85c106e50fae27f83ea85170c0415982af054e0a2c6648c6c99ff0c042544ced85e60b5266dc30119ab122c6744297846e0a5a201c40307b92ffe02e8bfe8be30a0c2f8429785c60a5a602c1cd040a3012668cd19159d32561c3860e97df140c5f7418f831e17ca60ec30119d12ebe0e0846b175d306622482b483c713ac26981e2872f0d541cb4bef849a0d325f4c48d09692f8e2418532880b07341038404976722a408183b491530ed466a83b6907b0c0425545fb877e17ec0ad4435870a22a2212c083184107fe2758353065d076e1a284d303b60804275842503fe213421a883d109120ce0848ac4886b134c0ed820109d610940ff8833109907fe42787a1039a042c21a8d0703fd2e0e0c6858496c311842c245d5820e1752216cb3f19b51096275842d17e604243cf4405884a10142188584913307bc5f4434589d60d12442c46b094d217e2448be2907b1f24269845d0a4e186c30c861317322dec69e8d23108e124c27f8b95113220f2419c7c909d620cc41e835318322e942d8483389162e54419848701062dd41708ce88c0f042444245bf81060b122c9cb6106f210cc25c450f877a3074541442d842616fa0eac1d50c310d162698bda83cf042c1ba41e3839a10b20eec1590b122ecc0f341db9a52081469484d309d60d140ee848b10be33440f181db107a33fc1a985b10b262d843038b3716ee143c419882507e612d61798b8283bb0d1427581dd09692f8e2338bee97a311dc5f14b3d831a17b242fc4eb173e211c68185b1096a33443a6883c8a8b123425441ff821632540ff442d967a34b4313842d0bfd12d6269884d109211741f3c52703bf186430985ff16f6217a0eec4d3039a2134424845d0a4e186430985d716f6077467685451079077626981cd10921174293861316f6186c5cc81dd03be0f9c42384ff096a151659b8544865f0354084832f17a20dd2695c4831a5614ca0b0c17f02c134f60ac83e6968707340868d3d06f210dc2198b429a7b08140e6810d08690f961fc83e49a7713942f74d3983820bea696c5310c4e34b43124d37839607622b1c563024534d631582149a1304346848c2e987f167c25482e118252fbe20184a68bdb121c14185ec963b043458e858d17362dac30f8bee88730a1c21c453f8a7e1504249838e97df14a4214837896e3120c2984b4f88fa2dc2441c20b187d12d630c861316f612d4247889911060dd225ac6190b66186c5cc84b4913313a41a985b30bae0cb45f78610910b2d3c1ba4883821a20f225ac4b507ce33fc44144b59132221427384b49a6708245c84c37841230da698c24d0a0612445f24d2f96d62dda696c5ff16c2217a695c311166d34a61be8afa868b21345fa884e862f0d1c1a2831704a1349e56e8a67023e275a692c1070271348e59b88329a4311a41798cfc8a8b151441940c385e60a24158407580ea030a1f5c48f07d5090e13b82428be317c414b45e18492178268ccd19063d347e2958d1d8afa187a68dc061061d2a4e1fa8a929a330fcc11a8b389a2f13ec1f54439890e10e2686cb3f16f6042c6864d15808601141f84d139a2619b21f3c47507f2139c1f34d1388de0f72688c46d1671343e014802d064d34160868c8497570efc6824ba1803e00845d541fb974207ea308c4d30c2134361bc843703f533b62698cec9a07134c6814ac982162b2264bcb7b167e325a685c5650241184627486108847018402f84229a1310d4683c58906f210cc2ff4d0589e617fa681c3bf09ce12e21f6c48f09fe0fb221ac5c10b8e17fc5cd843503fd340613b823a8b4309242d085f899f7006c67d4cff89d212d267ec289056533ee00f811685370a0c14d4cf986a6224a67bc1af190a2d842b74cf581fa032a5efc15917bd33ce21d8449055933c613b823e99df04245544ced89d20d4c28640c381860442618cc3110392f7e273847507f20f9c5ef850a99d711fc12485a116e133a60e08ce788d612a2672c4f90a7d338e21d84b70a7d33862e18378879f) (ReplayFast.packedGroup 6 0x25dc1e0826d12aa25dc4cc823d1316027c4ae80f104d20f041e2897f007a02dc465802700fa1544023855b0b4a3244120805d052601ec03482ed00ce236c15c8086816f25dc4d08998804725dc4cc83c1078a02dc01180ef1946232a077c977133202dc01184c10976147c4aa80ef047a09a41e083c5048209b414982a91182231446188bf007a141c1ca809f02ba02d445a802908010576460803d118a13042658349116e0cac385822e816f02dc0ba817702e2254c0ca8936816f058c1e183c712de05a40af894c804705744aa80ef12ee266411e8269004601f44aa8097004e25dc1e0826d199e25fa03ec95512ee047c08d88f3016e245a011c95512ee008c03e811f0236239c05b890c80fb25dc4cc823d004605744aa8097004e03bc1348981199e2592011c15d12aa025c01384c10976147c0778977133208f413483c1078a01f424b88ed192209041368061052625ec065825f1226157408d8022892f255404b802712ee0f042838617023609b411e83c1078a3244120806105261924200803d11f602d4474440187820f0c02385a50b220bbc17684970c22100445584dd16cd1846308888b89b22d9a324c8eb0196244230bc5070c2e255203ec15d12aa025c01384c10976147c0778977133208f4134811f130201f428386178c92252a03ec07d12f505764aa80ef12ee266411e82690782257446b8ca102ba25a403e826d12f501f60bb8955023e025c4bb803d07820f14120829300f905764aa8977133208f44ae88d71942047c04b8027098212ec28f80ef006a132c1e1839512ce141c0bb806b127225e412f855d06a22a4464888d5009e018c05e815d0692185c4454939930225da035c955023e25dc4cc823d012e32b4035898112f101ae035802707820f1412f855d161e01ea46bc955012e009c0778977133208f41e083c51922090413680610526032c656806b023601ec2ae88d704be25ec1ca897891af24e40bb8caa804701ec034806b11ae008c48948bd917a322445f493982ee05c44b38c891271250601e803b128903be07880ef12d124ee04f893a83cb25040f28962961f0a4c1204b098742267256accbd033d2a461e083c50482261c14982a900d2230a0dfc3c10786128c0df49a187820f14651495f9342257c4c64981878209b24aac95513392566080814892ab25dc4988c9100ba01846588998816f02dc6488061019925260208045069124861528382804700fc011481187860f14408424b8572092a0dec445087a06f456a84a6914b130425d88a50a3523e61fb83f5083507960f288f8923b13041e083c309762a4428d417b87860f1c0bd815e80df2474490402380620f1c1e2806f016e008a48ecc8f1239185e4a4897884d7255449242698c2e09ac13489848c2f185c4c9423d87820f1411e494993160f8c4a44955923a0f8c497493d927a2682118c46109ae08c4541417d87860f1c0be493d929e0f8c4c04935934225dc1e5893c921325544ac48e391c623d608f811b11c1216e64988f48a17216c28548e39212238a0b7c16f02e624d24a1c4c109761472491c9330796250a48dc923123506f60de815c92ab239418e895495ab05fc0ae495f8932257a548c51d04fe06fa05ec0bd16bd229626083c1078612ec20c817f0a3a1b4e13f841c8d9f2ffc362c27b06251ae640f80c90f6d1ace221844b094d15061c385408d5b09ec5d446a988ba2d5a19cc5150671031613c80c483ab0754294460f88ca13441fc8c65164116f620a841700c9045e359803f008a045c2de86b90c1e1aa430a86ac8d6716f435c83a9022e2c5a354c2f105ad183e367860f0d8a1aa42de86b9022e012c022803f009e1acc35682d707522c5a359c2b905ca0c3c587460f8b7a1ae408b86b30c1e1b4a359c6a9007e011408b85bd0d722c9c5b486ac8c2b2c3c58482bb146d183e01f8045164e1ab4452860f08b218543594117822e1ae42dec34f0b7918ee2468045007e0a245c245bd8b7a18ea298c4830a61229624784ff1a29045e1d2839d009a013c1a781170d5a0e143598c2b08b2124468a84fb06d9045e1d1839d15220e940228011001e00fc1a78ad5114a049408b89f895ab04ac56a82bb15ad2a46022803f00822a4454a82bb13d530ae2798011001e00fc0208389022e1b4c2b8847d185614cc33386270b662fb2615c12d025229c2611c4071a2d307e60f8d1d03b11bde37b86f50045297623084e31145212e11b884a913f30ac41b484b81922972163c287166e2e8c163481184de094a3cec1cb09b616122e2c4f316a9163627a81dc853b0a7444f4377877a11842e28a82853b212c40884db03961e740858cd9109607f421b83770b190a6614e842905311fa65f085fd184516363f4858d186e212a5aac47f16a930be2768c6e959b138406481d88be3119441b456996d630e221cc3bd0be10de61448cec85cf2884544812b159904ee09d837882830434143813919c205040418487041206341de8ae30b3e10e40d781b11826116c0b382e7193104e608681388277171c2b4813a94a713a452947cd81061f3459b429788c60a5c52b4bd7820e07f25c9c37d162d2dc65b28a828a6f14dc52b4b4f8c322f825a5c4550559229650283a5146121761a2886490b72f5c65945378bfa2f82188cb3706222dc20edc35703b514d624184850f89)) (q (ReplayFast.packedGroup 6 0x1c7c61b8b5304e908be2758033006a0d14117865b08ce09bc1ee845907e617ea164c613167e2f5a0c5c34709be0f24168802f0066015402b81c905921a0433e865b08c211ac0e08951033e107c0c58b9f04021612164c34705a20b243a083510e790b2616882c90e8a1b441b5c4611a650b2627581ef0016122c1a886cd186e080c0ee858b0e5e167c27f8be50a7a33a412282e105921bf424385be86a3118424584df079200bc005803300aa015c2358ce903820b844a8819f083e062c27f8b9f17ca14f410082c90a521e7430d88590d550d1e0248697068a1a121a1c00b00aa17cc1f6432b8d860d1420d41db85da076a193c5ff0b322cda176c3fd07ee1caa127c48f09fe14f41c3824f17c90b4661382d1090a1b340c68b2c85a3309c33e42bb89b22f42154c4f116b10a565cc815a84fb1224611404988d60122137c46704dd09d6019803508ce0f7413783f302b61cb2137c033006a100a135c00b0dea1c24698872a84d307240df425f8a92316a12bc37d055d0906271824084972cfc58d820d08610906019803508da0f820b2c033006a059211ec11b023226ca117c3450d790796017803513b62c1c14a8b1083b70fe438a41d189a2074c28541bf877a2ec20cbca4f13860474553417b826229fa0b8caa3140229da0b2c4e31801058e124832c82bb0d1436640ef89a21422065c69b03de1cf205ec4dd177502063b8815d0ec602043b6848d099e032c31280bd0a8e0fcc59084b50ec1032e077877302ca1dbc2728840817b032c3b380ef0ee605943b784e50c4e175c567408181de1dcc0b2876f0ea6133c05e845907f2020205ec1630eca05743b18c3507e603bc3b981650ede02f43a9416582e205943b641718ee2058c3b2815d0ec603bc3b9872708b205a62768bf282cb1dc4077877309c60dac3b441638ee203bc3b984cf17e10576267815d02c61dba0aec15d01de1dcc3a984cf09ca14c431385d703de14320aec0ef0ee6120c0ae876f09c61dc43b48b5b1505057606581da81df032c3b380ef0eda05743b182e9166e2dec2e5816517161dba0b2c4cf02c7138c3b8883f0ed1057606587670ee22e543b280fb974a0d442d88c1481df122c3a387530392032c3b384cf0ee203bc3b7846b03822d34253845907e613d42fd40ef83de179a065c771096e032c3b98b7d0ec61d1c0418487099e2dd41708cd518d61db2065c4cf00de1dbc27187710ed2032c41f8762819701bc3b7877101961db427187690ea6133c25e84b701de211c54187650c360d6c21a83851732348c428834281df1d8411b87e90a6e2c841f983f50c3211642d48c350eca13bc19381d10a1d032e037876f09c61da43b88461099e2ebc5b38762817b133c040c1ef0e9901be5fa8770804702f403780cb017a02344ac8023000202f44c7831d193e23ba011c06f1242008a037c02300de000411a844d087a0ab465f8987012a2362037c06f017a000411a837d0756216a03ec001046a216a037cc9f017901ae65388d1012a255a011c8cd00d603bc0118099009e247c046806d0132000411a890880470204077807d1022013c000823507820f0c011806f02f608ac47b8929125e09ac492832b110e322448d406f809e05ec03780fb120a07844a740fb82f6088c0f2407d8982132c03e83488103020446640ef80d602344ac80bd809e24c2035c8cd009e01ac04083af075224aa040c09b131901ae466809b0982132c0408349068e0e14035898c810323340278081017a03ec0ae80ef11ee0eb4480415d92520eb44c740fb800208d4226843d056a0eb449840ef8132013c00083c10786032c48f8925004605ec195826b10d208dc44340cb875a266205ec8cd0136013c493898707422622040c8cd011e026c1e183c51022095c46a82d1131101f6137899480db03ec0a4404f809e025c04888b3194a32e4464404f8122013c46e406b87860f142dd404f80da0234042402384fa06fa000c977087e25dc1e083c519920002002c93f032e0592000c001004632240be81648003008c4aa8001000a03f40658913024a02d447f4005800224e44bd800512aa25dc4cc823d130a027c4c983c1078a32a4476802904be15b412082a9009e2312002c977133208f44aa813d04e900064bb8999047a255404089550002008c4bb8999047a09a449c80b700fa03c41e083c501de00a42a880470ab6165c1208977133208f449c8955072a25e44c8839301e200d426084cb05260aa4461811f00d601ec034800511aa00fc05e83510692092c1c740ef92aa00041ca802312ee266411e8269127202dc07881ed07820f146508ca301fa090432480ef11860a4c2a8855b02b900064bb83c1078a2c3c4bb8999047a2554040899912ee08f4134802300fa24e400080b712aa03c40f6816302d203bc4668551008e156c2d2815d02e223a467a890e82e308f40b880fd019624620b8c2b911d6238417782bb0932233c4c188e482d326844bb4163933225dc11e8269004624e405b895501e20f041e2802911be15b40278ca31199013e4aa811f0285000605b895501e207b44bb823d006a0f041e28c910482013c03082a9194a03bc2a880470ab616941768979118605743248911023e01ec034800111aa0cac05e88fc82bb046c66140ef8056009c45e40b782fa2502040c08d12763294036808080fb) (ReplayFast.packedGroup 6 0x7d62e285e317c507a65a88137025e2a02019c10100650796277866683b713645ed41d389ee0cba0e8c0f5029106fe23f85a08357080c2c641a38a02150207ec0fd01fe14820d0c2091a11062e234828a830f136458e41798a0620a20b2c4e11879057e183817882bb2b8457e812f146d05061988c210b3e16d208aca99146604ac56e410f953204c451940f7824e27aa06ec1251531035e11b8b00819704bc09b8a7880af12dc25e834880ab28dc4838a9c80a72ddc62e8a5680a30b4c1678456809303dc06b80dd0682314a01ac007168d00ce2e7836e80630bac5bb8b7b0b960e5a017c00700ca04540c3851a804b119c2068c4e801b304c5d18c848017080c2c2400988b2319c0ad40078342043c13780310066068c0048b9f0092002c00680070cfa1974338845d004a19e42738a6b03a22ba2005c033006a0f7c67183dc800f01240058055021e00245cf815f005e001a024c10f00122e7c024805500ae059420e402f95fe06ac577400d821e00245cf81a3034201240ed800d004a1cb41fa871e804b002408780cb009200ba006c6d907ea1b5a003c009000e01440658087144e002c02a810f00122e7c0af800700a2032c043826f006200cc50b8a0f13c206940e98a1b044a287a004c00d0012057439e400980120154029800d03ea001c02880cb010e09bc01286ab11321b22012c1a308ba0024699826e80130154029800d03ea09bc0e4800901ae08040d1800700a2032c043867d0cf21ef432d845d03de2fac51081311511003613781c900a6002406b82010346001c02880cb010e012402b800d0626009433e86610cd2196c26d845d05d22a5c5f58131145d00960d181a104de0094371826b0d4d0096065800d04de072410081a3004a09040c586310dfa1c4c36681410e45062e065826f09b611740c586ab05861ada0c5c4db1705003608780530012035c10081a30196062c12781bf0196015c00682510342012402a86610cba19c4332824104920354336841d152506fe0658057001a094413781c90342079422c86d90e0a2a1412084f70b1206fc38a41e5800e0144065808703ca1bf43878083049203544f441e582b213d423d826f0392032c26d826b0d56178435841a383d201240d181e50e36043c1f9834305da106c0d086dd019600be028802f006a015c3f98ce50876112415b82b5073e0c4a0f4c0490cea043c0d183f306861cac0ac84f50e66079438d84610016001c00480cb001a1bdc13782010d86063415e8a848347012439981e50e36118400580070012032c00686f70cea043c137805300aa068c0c5815f0e5607a420d81fd0e120e1c0fa815903de2baa0fec26f09b6319c2fc41e98092043c06581a303161cac02a81e500ae107400682510016001c00486f70cea0144043824f0e1209240418a2a834701240f2871b0016001c00480cb001a1bdc33a848700a2015c18981a283cb068402486dd04820caa0d1c035005e068402486dd0e6619d423886c30562063414083768343032c0d080490dea068c17586eb021e062c0f280cb0092043c0c58165806600d402a805702ca11bc21083dc83cb032c0d086f100921bd4028805705260c3c02a841d0dde0fd40f241a38196068437e846504de136c024866100a2015c149830f021e001c043800b00aa068c35581cb031a161410081a9034a2e7c0f441a38342032c37e826f034617d42a385f083470684065866100921bd423d86fd08ca12720d0c049034219d417284790cfa1194141805100ae032c149830f021e09bc005803300aa07f42f8861b0b3e17ac15f849b048a0fcc0d183eb02be19c41f18ae483fb00d458141a3806600d41f983cb1a250686137804903421ccc26d8bb88343014402b804901960a4c1878007010e00cc17281a10346020c50641a38062298c13781d315e600bc113864d13a6047c56c41a188be09bc26d852705ca117c243828300a2015c02480cb05260c3c0878007010e002c02a861b0c26167c2f5849d09360fcc0d182c111a609142f683eb034207a60af8a1483470b9422f800b00aa068c0d385ed0be6251a0eec4550561043e137810f0c262cfc16886810da2072c0c681fd0216194a087c2d100921cdc3a285e904dd032e16880cb0d021b440c6874504de072c024873708ba194c16488368197032c137867d03d219e426d849304ea3392065c1e903ba124c137805300a20024003822f0d9a1cf462f8ce50e26032c326810f021a052410c813f154108be22e822f09260d1c672422f88ba34cc36441e984de13540f4867d0d9a072c1048b950e1e13a468441e983ba117413784d50a0a014c028805500ae07d40e4822f0cb608140f4422f88ba07bc00584d50a0a014c02b8bdf1a661afc27f8d3116fa1ac41b7822f0d6d09ae22e8d3283bb0e540248351083619d415c826f039207bc27586c3150a07742c48bbd04d50e56024820f0ce90d462498351040233921a8c0490d861eec5ee434784022e4426d8b950d62072427b83e684eb08045ca865b0cca13dc5a141e997d6041c31a40cb8cfa09bc10080cb0d9a072427c818d172a1c3c59984f701aa34240f4858884df19646058684849f13e45be8057001a062c128805300120e1c1ad8c748317002c0068057049d0126024818a845f0d5457a418b83160d1c0e4826f09aa08ba137c6790d92)))) (q (q (q (ReplayFast.packedGroup 6 0xcb60808368804b134c012417b824e05ea195c0c904f102f61a783f30179034e0698571024a04ac4fc4325823229a2191c10d02121d9a18bc0a5014e08b218aca6902322b8217ac13f1852042468585c685db04fc0838c9d17ad0b4e17c82f500c90b4617582e30f0d0b3e3cd877905ca1e02164c2110e8d0b1e12482c6840f081c42782030fd5081e10382110f910b0610987d483ef137c0e5846314ae08dc2e983cd167e10dc0fb42bf84b606e2031c06300be0da2151c1c90ff10a6e0e4880085331384191427994ce311c5894275828e051413a82bd06c60ebc1454275828e051413a82bd060e31ea11fc309060e00d429084a3045908ce0ac8481041e06340e6844f1665006604580890032016c2f9423180c20c520fdc45310a907d613c8233047d07661e084e3099902e669780b882d311bc627412389e202e45b58373085e10cc29984b90c4903f6271851a817318ac597402b83f63212012c35719a1000e05c802b0052009407e81230d06136c00188370c3215e40e481d880070b44013846108ba1aec00186c0824703f4091863909b6347c0b4412381fa042c09140039a7234fc229840d0546000a091c0270052048c2af8565167e187c2968b1e81fb009c01580290c961b2c34c81cb0216048c2b0857905da0762012c2bf01fa0dfc012416989b60d0207ec7110d1e0b0435a402585a20afc01280fd059205a411881f50e6103f6013802909c611bc14c83db033a26c407e80d0853300ac14c819d15cd0a66013802b005a27241eb89ce800711bc2718b3907b615cc001819d13a2272c1f189d4804b0b4401381c108d60a641648453004a10346608003033a12344e589d50ae60f8c4e84299804e00b423182310bb617242cd861905320a6c54182e10a8a1bea164c2c90d7508c6118846306561a62164c7210d220b0626d85f11a3a0d0215fc02b00521b8434382d30d4905a60b484af004e00b4197429589fa0d6c3f84231805600b423082be83eb17f454141d789f214720b4c45b0661057e2fc85e30aa502e616881f5046202e439084e302be1d0c62f84f90df619ec0b485190a3a1a641f981ed041e0b020b4c34f06b61c342798249065a16d45cc837682bf08c416881f501721c840af870d03ae05a20edc47d0c15075e1a7847d09da06fe06a854d168905a616880b9046207d4390815f0e1a11f427681bf02d214820dfc3f308fa2d143148b99072905a60f686990392084c06a8bb51689057e23e84e306b613f428e869903da20340e4802b005215e427081d6817308c40fa816902be0b440df80b9052a13d41df81da852b072434f41db89b200b401485590aee169c0ed8bc3064902e6168802d0002149462f84f9052a138c28c834f06c60d6c12a80b9059e0b2433142cf89e60efc016802909b20c942d38559059e072434442cf8052092453041bf82be06fc14ac66b0d2209ac35d41bf837e0fcc16882950cfd076e015802903da1a7c26d81d6837f104427183f308ba0b44016800118be076c0df865f052b136468782950b5506fe1f983bf059e06fc41a86ae859f06fc33142c98d1a09ac35740b981722d02160c1c90b01076e27c8c5f0a4a0b3a0afc2d1005a0004160852518be13e40af83f303b6138c208840d05920b3e1ad8387062e188468342c998be1bcc16881bf0e0d076e3768719192a06fc381415f85a2057c38c8c950e061aec27981da82bf13e462f82d109c6146428d836506c60d6c60781f118120954164845308ce122c0af84a485931bcc3398a0b0e0d0b063928633059e1cd212fc25f0bdd08e6271840d107a08e4117836505910a16206899e82d305a4168425f89b2097a118c2d104621c2c16082850e7d0b0639d83bf172a325437c86770836117441a86c6850b13b45f9873a84631cec11886f9050a2d8c2d3428589b2343a118c73b04621b7c17884d91a1e16a430c884718b61cfc66a841a8463136468785a9169d07d60fa846304621cec16085db0b360a12118c1f505a208c41a34285804e00b4142434789ba118c015802d07aa176c2d6834708c600b401583d50bba15f41a885d30b5e14841f9839582b619ea1a8c02b005207b41a88698868f00b4014834f064907d6168834704621b8433d81f50e62116c19885d30b5e337a1bbc15916a907d6180867b03ea0ddc3a184ed042a18a42ec802b005a1a640e084df09560fcc1e9437798be0e1c37d870d050313cc0ac8cea83eb19ec1df81f50e86317c20786fb0e621b2c22d883483eb19ec317802b03ea1c341ad869909be0f3c3988301050107d633d83770c522e64108815902b6337c0fa83f30e622fa437d4377842214e21a8c1c903ad08c6015802d04610d1e36f82d10e76118416085d30b5e19dc0ad83f311f20d0e1808d2c868300ac0148d36866300ac01683f507a10cbe1758298865700ac01684df07a90bb625880270052042c0918c970abd0b4e26d81cb183d070e591859d03850b46337864508b2009c01481070ac6175214dc027005a0a6a167c1c1004a10340a984ab04820a0c164c1f30a410b06015802d057f135c1ea4007800e1ab215ec0070b790ad600383d88517001c2564283800e2eda140c00718f909d60038c7884df001c3064079800e01e20ddc0070375093e00384be8483001c301422f800e2e9a032c00700c907f60b381731421) (ReplayFast.packedGroup 6 0x54e0e6829a8007141400140278156009a060c2cf0181039607480e4825712341bc40638826018a076c4db03a902c623a860e807300e419d8b16807302c427e8361171203b416682cb069a0c6401c40ed86c22e2408a4039970e00e2058c4950162036c07641278236231a076c11301d9043e223845105bd03f627184130a3503b65628add024e28ca058c27b01620c4a06dc0a90d890306226844505b502ce54c8afb02662b12048cac314ca046456d406382a605a202fcb6d15c100e65b68adc80672b744eb811b1589009e64d8bcc803f311c607801f00c6009c6288054804f08a424a83a300c614f402f8cb706a200ca00fcc0f0166007c031853d069601740138089010a124c1fb8bc6804f009c00f834b0756018c02a402780c602cc00f834b01fa03b429e83b705e2095401c88a901c22ecc1c9849500be349c01380db05ce2b8406081770122252a07ec101196e043a076c3b705e22eb2013c029004e26ca059cc0f016503061ff83fb0f5502ce031853d003e03b407e8495025602cc06082f902e22f6406e4171803e018c076853d01fa0152095c0630a7a007c07686950982124c292817100ba0f6207ec493196e05c4052808500360a446a140ed81da03f4311821b03d103f611480ed80c614f400f84950696017402f808901da03f4059828c81fb22a468d83b681db018c00f834b092a14f402f8cb706a1036e0768ade818309ec1b740b384f60ea41b74099938e08f41fe8a4a803f018c48180c10c4612545e280b30132007c09580548183018c24a8903178a02cc04c801f02561fcc10c8bc5089610ec48184f9033e02fc00d8cfb07c502fe6788c4d01f90266224843b07d60ac41d480be811f026404740bf8ba21b1200fc4f90a4a03e406d801f018202fc0ec412b889210ec09585d106e60f4a095c3ab075e0a9a059c11300c6240c24a8223025609c41b180b318ed09c6111806312061254185837b065e0f541388c0f06d904ae111830f00c6144c481812b181e0e041db83c7975a034a095c495061604aa111c063061e144c3f9822300c6240c63083e706a30eac1e7417b82f62b1a187c38100c62f141a8836506c6111448184f90a4a12541d183b7061e02a462a80d28747018c10e87f2872b2b14533811d13ad0d461c18350855b0e5452182ad15490e561ca82ad023626b21cac3c714990d4603189030fe6303c24a830b043a0f7c58540638226018a065c27115f2032c516428d87ae0e541a88499051907660ec8cf0868f00044a5834704b625e2081c10306d10246048809713510abe25d8c870a350a361e68ad8821f332c1574063981e018c1d2810f0712312c07b410f981e018c08783a3073a0abc13b8389074a0a341f1c08b01ed018e031827b092a174436282cd065a32041be80d280c70d2c27c8063198e100410f853e80c7100c0cc8c450806018c087852507c608b429d838f0512102e238819308ad100e087838f06fa0a24159440186fa0f3a04ec4d9084d026604e809887fb047c4de43eb887630621f3c32d04fe04ae1bd83ce821f0f9c1ce8389021e04ac02e8c0f0112034a095c3e7073a0e8c586810f07ce0e241ce812b0c460faa095c525025603721f3c38307ce043e1d28c44815b043c562402f815a00ba1fbc01b17390fd61fa8aad150204cc56943f587ea2ae40968a7487eb04a45f3436f84620dba1f6c12714510f3e5868af109322c62095caf10932266462c8b1881ef0f3c07b812a87d7303c06943e7981e03721f1c49507860f04369895e87bf09c41978c4b01a50f5656b8aa914a2271408e8270825727f40958a7481ef049c09289ee81bb2b7406e8ac481a70f5406980f70ae10cbe1978adc87bb299c56e811915890f6e205806487af165456542d18d260b441eb43d9818e0214220801b1a850b46349812d05a10f5e53e813714090db655d81251529077622181dc851b0abc00d828d0aa90ab608c811f136d094e21e844d055900e601c825280bb017402c836c80bf09fc210805f06d90f560698a7087a71b14158432f8d16291c08d89b085d3238c45d88f5116a046445c42d1936a047c51f42cf8c6e0cba0cdc1910336115a138c495059e0b44174877484ab09c412a43c7823a2702159c471056501ce039808a807b00f401d803714250e5e014802d004e26aa0a6cc83029a0f1a129c03d072d03b60768a3482e30b5c13882528137026c0b843c988862d2a147c3c51741094e24982db05ae0a3c1294347805a027c1e4417182e20d1c4f8813714d90f46092812d156d0f1e1e384cc879309844a54351959628740958a8683d307a45148ad302562a3a04dc34706a204bc09689e2811f0f244ff808f137d02561e883d3013602544d143d39382023c50143d1812e027c04889a6879f2ab4504813115010f36517812b152d028e01f80a300c90f2604b80911349038e07480e2872f00dc4f44099812602644d14395953e04ac51c40ed82562a6a071c0ed01c629ea072c0e501e228f21bbc1a5035227721b9c10119890d5e21e844d056106fe27781be86a329bc551812b13e90d1e1a38135025204cc4f2434782e2049c09289e682f70d1c0bd812513d90d1e555817b140d056e3c2815b0e910d0613e845884830e242a1423f847e0c1c1848241006a0714116433186b625b2003c03f000d0cbe226844505b1)) (q (ReplayFast.packedGroup 6 0xe417d40af958e276408e8a688153078c3b3409d813a06940d489f2813b27d40d38aae81230ddc52a81a713bd023609a813714e1004e234801280ff08442768d2a8017002c1be899880732ff416c402b87d2026a005c03909fa00ac4cb821b001500ae015803980720704005403980720d7c1b0800b111201fc59886131636092c0ae407f8e7206ea009c2b70951002e27e800b172a004c015848b12e6265c19d821d02260dec1e38ce880b7020c119402b972a00e403f802a8027002c292836109fa0d7c02d848b12e611a463683330952105c62b8305057a32ec00981ce80b7016c005807f80720df403f88490fce0634104818680ff044c3dd807f013a2e7c27a87a91032032417a407f840208745ee876d027e33ba02dc00b172a13f401c805b091625cc4cb846909520cec10e8bad00eb0df408a405b972a1fd444d87b110fa04fc692886080571fd4430887d031a0824086802a801701fc1af84fd019601d4121846b169a0e0c6238039001612ac35984a7091a0c340578c6100b60234054819f017605541cb802104a200f45788b0514ce2c645198add15da05d413280e9036d01d61c684e308a62fdc1478d008017032c2358b4d00fe0e0c0058c4706c200e4206824300ea136428b846b169a2cc45788b0514ce2bdc30d800301d605cc5cc840507e6045c22c82bd0ed6179404682be80eb10341218383188e01d43cf88731026212c44a40758a46103412183f30706311c1a785cd00ea33a4246809101da02e43ec87ed05c6035a076c8671016212c43d40b9831a082c05c8b730c4a2cac54288050872205205cc87708722282048c77b0f4a0a5c3c44075869e0e0c1f9840d0b9a090c62382e1012201d43ec87bf10961fb203ac361093e0d3c20685cd0a2611ac1c6820b00ea06cc15e80b90dc901d61c184fd188e0d7c0578c6100ea0cba048c77b0eba1e943a7820b03ed01fe07680cb08d22d3417d800b071a311c1b0835f00fe12ac18280fd020e089c0f880351976004c0e7833906fa044c048410781fa13f41a7851b09c60b840838207021604843f28b710fb9048626c818d0242203c0e68b6082430324090410b88b21fec42287c9019207240ac8a830c3618645cc85a90af217dc19083cb1599041e5c08b3081fb0d841af80fd03da07c401a8635022e06ac32340fd89fa146c0ea808080ff03b426c80cb08d22d3417d800b06c2103403f811701fa2cc43098b7b03cd03f631f86430c8e120c2308c2e81db032c2348b4d05f6002c27e836106be03b403f84ab060a00d428d80fd069e041c3df82990fbd041e08381cd041630b45cd862d09e2220a083c7ff0422048a07ec0810eba1eb40d6874e81db0d3c32786ff05321a72005c0ed0196311c1b0835f020e002c1c18153069e03f4085415388d612ac35984a71712123418680af02ed03f61f9840d02a6076407e88070a6e205a07ec0c901f907663ed85370fdd05de02d832f033e33ec11d845305ba05520a9c8750a6e225a085c831100217c406486190b520c8411a823703f5002e1a7835f06c2032c076800b020d03f60e5818d05d9002e17d84fd021605dc03f84ab060a00d403280fd02a613640ec88170f8211840c6800a83b3076414c87e083b30324101812082ef1c0414c86a282170bec40082991075041e235836106be1dcc3af810b020e1df203fc46b081a0af4182807f19d20adc2258caf033d042e5a687af077e136423285290c26042c253848d0ea22cf43c5410b87e6103429b87a6820f195c27e810709560c143a8803500ca03f41b587a6820f10343d384611a661d42076c34f0d72041a065c177019603b401c834f03aa042a0bbc0cb00721ec41c1834f0656206a076c039115e21e43d984d908ca14a43098b7b1592218a065c0ed0072311c06584d9080a05da0eac4d9080905de3fe876d01920df4533416589b61012090c4d91a1a16e2085c7fd0eda0324083c37d04f1032e62380391136206c083821d0f6203241be80cb14b1041e40d8861188e1ec406487b1022604fc0838a4081db00e43d984fd10c6042c3d988af18622074076813d039604842af8565167e187c44f40ed839622bc1a781d502ee08b40f6851502ca03b42bd84610b5a228c19082351a2105de457821902ee297428d41d5839622bc44e8517045a05dc21582ec82ef080441b842d0c2505765bc87ce80ef103403b82bc81b711845c840cb90c2082c3fa40398072086c11480cb07062b7457d8367067604b454c40cb8196036c144817706fa314415940cb807208a40658b9313060752065c03903b2066410d822901b6057419d8383188e0b4406541d5867607520ecc039044a08a410d8177062e2e4c19d8bc903ab0df406e40d381a6271a0bbc0db02ee09dc01c819904ad05de01c821b045207a401c80f9008206ea06dc1770072125410d822906fa2c5c06d81e882ef00e407c804104f606ea0b8c17102ee04cc09a89ee82ef27f409b8a7482e328a45478131157100e61be803881a70c945634039933200e4069817104fe33320b8cb1702260cec06e40db859a036a069c3cf007209ec1b8810101f21254367811300be0b34069403982e200e428983611336341a0b8c1710072145c11683610292029408980ac807300e42004171843a00e41b084fd0802144c4cd8c7f022603720b4c4c1055d) (ReplayFast.packedGroup 6 0x246124885708b101ae3a388570e95004e3b188570efd0036023800d0f6e18043b8400d808e0e0403583b9001a2fd4300876e801b194432a877301220e143c58113021a0a1c59b85c316d62b8c2cf861d0136125467481c10ea211cc2448013031a04e42128083041233dc00687af1896027c123813b036227dc0b380e68137160c3d940918ee61ed43ca8353158101ae0238381077201ac0488469047231c404d838501d2027469584b309da2f7422c409d8ec61d243c180db0ea9026e1c68038812302441c2809b0eda05943ad409b88ba2d5c30087628123211c038c6010ec901ae03587b3071a08e43d3846100e200e2035c45d00d61e54038c38511161e2a035c77309b2215a01cc00108d20e44035828919a6123417d8039172e058c13681dc80d700042348391018612340b182fa808f011c1c0810907720e2408980010a4a01ac04c82a118a2102c016853b1571011e02381090ad20dd2023c07101ae01c4023833111022cdc2e38b9b180a2192044c46918e101c626c810906ea2dac30e852a808f0e0404d83b9008e01c4084808911220dd42728b6b1a6a1f8a044c10909de0dd45b5862b042a07fc3fb4071872202440388d390835011e044804703a6224a044c3b901120e4469c81f8813700041c083b90722026c234838d05f6123463881630185026e04d809d014211dc40440a18212084c0f2860110850276449881f039213dc08484e10b260dd42d885c102aa2eac45383ef1159026e04481f88123117423b81090a5d0226303858280fb087c290404980020122039c791058e1eaa038c4e509a22c9461440498092026a035c0b5011203da027c47507c9011e67c88b0807708143b9402d840201ca013c275047d008e2628d16800b02a414e400193320df4000839f133900060608b09000204841c040018002008c22283c1087a0f0c0cc84a90832257c20d8c8d12e100061c081990526024404e83930046000411a8445078210f41e184a90832257c20d8971014205f4002802700761c74491894c804f008c1e183c1088a10f4254841912be013c000802d008e1694177898c8047130425d8023004e146a011c07d04fe2664005802302020eac1b44023933201f400584c10976008c07f8c8d01fa01aa005c35b001501ae1b4827f0a35008e03e802307520df2011c103098212ec28d807d020609fc0358001046a113421e81990562008c0008235089a10f40cc82b106fd008e48e807d004600041e08365016e08ba035c07d020601ac22283c1087a0f0c0ca818309521b4a035c27f088a10f4254806b009e321c0388103114a01f401183c3078a0e4c1ad839d173a2504000802d125a25ac47880eb068d040e07e83c3078a01f40058b9d0a2e02840118001046a0f040be893d126a1e8a07ec07d01830e744ce40a1800208d426084cb098e0f0425d81810299013e02789270142247a05bc643046e18f2035c06b02de05b449b409d800209841318984812332a40b540278046086407e8974804701f401180270016042c2228023087a08a4254802300fa009c26083c1078612ec60382270da6146a011c02300fa03fc060827b004e01c60058368804701f401380c104f6002c0488103013a0674038895b00020f0c1e28b9d12fa096c1b480f911f6008c0708001005a05a424a81bd016e06e2060c119133a01f4013800b0182045208ccc4700f9045608982e8818301f4013838f18a2030205bc11900d501f64a18c8d00f90246013837c80d705bc4a94027933a12ec4cc84c1073a147464684bb133213041ce851d044a12ec4cc84c1073a14741e08519078611141cf843d09522f4c13980b704b2009c0898175022a05f459a821918a201ac08c8931000200b46548091179d04660b68167126504560138113024e0e7426084bb0a3214740c4822504dd009e000823507420e941d38253022a009c4c7831d11dd04561d08113193e2454463811d11dd0336008804d0199039e07381b880e3066404e4051891611a408a807100a1045624682cd17fa12a2024c049045901ce08a812f025227f2028c45700a201ca04ecc8b1255024604e8119012102260458d030111047e5ff89588027004c67440c381860a242b3803880eb047c03a811306fa0e5208fc11f00b2034208fc07500da044c08f40b3816a03da03ac07501560744089821d06fa02ca03ac113027e02d46288074830f005c067417591ca247c08c890a824b099c2d181748237046c0cb411f86fa00ca072c4fd09860d22009c4890026110c52d4013895611ac56a801281c70394071812501ce28ea08dc11f135e046c522411f823e04644dc417788120f6a0bac26706b1058e0c882aa82bb13cc0b140ef94a603bc30484290b0d056612282490681055627b826882a7122420381228257030c2b3812a824f24ac0938914827f0df41ee4133862a2b1a085c27b0659041e083810b15a1049607280e3149d048e0e088848243000411a8356811b02345118a8b02622ad2046c08d13f204cc4f541078216041a08bca25156e04c4546410b82160f445394115955a282409a8ad2821704a40928a8c820f2aac0998a7e81fb0814107874681db081416040e9841a0b2206bc85d1161032e2688c1a81930c1417f806481770bcc6698d21089606446734077882a01da05cc441089212a201cc48d05e6))) (q (q (ReplayFast.packedGroup 6 0x2f8460b87cb0f8601243e3407d858201e603c87c5172a1f1c03c87c518be1f2403dc0fb0fa501e603c87c900f6031c3e18b7716d61f4c30e8be080f72d9403d4079966e2dac30e807900f71f3c2c187d280f32cdc2e08393057226ec20780410f960c9c3e18469071e01e45a6827d080e0cdc03e407980821f2c26e8459184a1ee203bcb950f8901b63aa8d050ea500860c9802080c302d462380d1019e0d240308bd480d7013c1dd403f808612ac1dd81c7038a00fa031cb370ec5001e126800680bb0eac00d405989a203ba007c00f00b101260078048801b003c006401f801e007a028c00f013d004e0078012809f003c02e401b801e006a026c00f02ed012e00780c8804f003c0134043801e09d2020c00f056900fe007824e806b003c01a401188ea0fe40278c690935003e1f4804d0096003c0a48050801f018c02183a10022003c01f8041022202b2021c00f002204440214065874a0eac58b4043807e01040218a9d02622b1a031c3e900a300fc03d40078a0612445b78c351a2a05fc13f800706ba018c1698065164e0b5405380b8800f01b45f780f9186a335c2488c3516de05fc0368bef01f2144c0358007021e0142035c2d508a201aa036cc3500da002c66b406d866a01b4447836680db15fc0178c7306cd00be26484bd186a108c118828908da00ba031cc3516de05fc28184911a2a0d6c5e3835d18660b4c16a80c5088205e40a584bd07c1017e27b81de80b30e8402f4057956e0874555405595a60fb455c4053814a01b2023cc03188614040234051816e0cf4607404989fa018c69f87f106c20322021c0431442089c5048043144201044f78219025a28a2021c043008202fa022c26701e6155a01cc059010900be2488b6f003218140c7402b86b613f40158961097a2524290802f09560c1c1848034805f00bc1ad802b0a42061427e8961097a25240f9805105060302017c35b00561484115835b005612ac1d3807e80570d6c0158c9504ea003410b80268057005414a83f306b602a464a8039070a101c01586d50db613b4188402b802a325414a83f30072101c015820116ee170c5b585d90c562dcc52b8716805700bc020803f005500be1ad80a90082011407283a1005d00e637380530e5100be01f804104420fa40464015818e00541a18301071a00bc27e8511009200e41c883b8807300e413a40498512123403c82fa80730054063802f09fa314431d8c4307220fa4043402f802a0e346288039005e031c1a1830100ee0ee400683bb008201141f482a100ae015410b804880ef00e400a834306020224055808b07420e1403b8cf3183901de206857300ee07d407a85de811700e4017807f815209d201cc02f018e0c041c6807f00720ee404583e904e9022e017830100fe031c1c68039077200546218c51010f0874043811680ff0e340488301005e0ec4063839080ab128403c402f802a0d0c20b841506ca028c289838d016e0d6c063807f196a00bc17d839100a901fe06380150686105c20a836501460d6c1a783010c760e4403f870101161ba203fc0450c2901ee02080f6802b0c04044850500f6031c03f827506861034180801519920adc674407f860200341dc863b019a0254323863f0cae01fc0334095860200fc04a804101c618ec149849507260e441f483290185031e27c848b132e086c67f407b868610340c5830101120d3c1ad85110756311c1ce8973025601ec08980d280f70d0c1f98301011201ec32086470c7e076c32b40c382360494156400d801a0eea060c52104560eea05fca1903c227ba05dc35b070e0ed205bc0471399007e5ca8389003e01441da40738c4201ca009c3a1073a004a054c0410d41028643780a110d6117441188031a661f5a050c803016e21b405480a110e2208c27f886903de06ac3eb40a9900602844388823039602a44cb40b7814221c4245882303963394054c20116921dda050c7771652208a04fc051076502761f9812281372dac2a585b706ea2fb41cc4067981a1d1a02fc39d00a1017600d8051073a0174607806700bd025e278825e811730540df85b1085e161a01dc0e90075021e10780ec803701441b2836303760e04028835b07520e746078113010e317c0bd8bc5089610ec3f984f91896022c15b819f0036086405f408780a20e74089835b181e085c083407b80a20e741d4836306ca08bc1458517045a103c10b401d849a223452f82d70882016400e406996ee1d82011c0230f21019e5ec805480a3004c006839f07260e0414982f106060a945708b1513b203c404b81430ad6156c03d806900ce021c51b400180020142048c001017501e6000819a80e7000462a406b8002341a023c00118a50086000829e803b000406340198002115a009c00d073e34a2006c047001a004c1dc83890f122cdc2e38b9b0ee204343b8875d0e9e08140c68bbe8027003402383b907120e1c00c84d9174a15bc009806b090e1f34041824500e613fc2478b9f19ba0fc41008021003a05440ab831b036202742a74073812201cc011c3450ec9006600683b9070e0e24023838109b2004c59b85c30b8e2b8c5cd800109b2004c27c81130a4a01ac24387cd0106091404d8091091e2e7c66e802307e20804010801d029e055c00c80df019e0c6c15581b100f202760c6808081371d943ab82051509) (ReplayFast.packedGroup 6 0x4dc0d48173012629cc0da80b501ea15d4524805b0052011455e400d800a002410e8afd026a28da002cc51001600240008005015d002e58b80098002005c03a8000800f0004084837d1589001602983ad0019000e01080650016047a000c067181602040008005000e000c00d8009008e1dcc29284f9022601cc06e40098ee2000400280070006006c0048763005602ec3b686a90ee5000e00180070ee20004002805d00121d8c04080430eda1aa43b9800f0442075a001c001000a000c3b9821d001d000e004800700020014021876d005e000c0a381450ec60204113801908b22e3431380150b660e94008852109fa0fcc0af8022802b001c0008005002a0d8c17e83b0803313ec026851a802b00243b1800708b22e3431385b3002213f45e08022802300243b1800700020014040851d069e0d6c0ae8022801300240118001000a001c62f8773108e1dc2004c00900020014003808106b613f41c28051044e1472004c001000a001c62f877305ee0bc43b682a90ec1001e3b880070eda002401f876280131dbc004806f0ee50026003876d000200140408389172a007c011803316fd001e00480070ee21dbc00080050ee600543b084650076032a004c771000200143b180090ee62da400a8002801312543b8876f09a200040168bb90ec1001e000803d000900060238773000e1db400480010edd00263b8800900220fcc02c40118022000c003876d17d20072008c02517721dc2004c0470ee6009c00e4007801200643b7801d008e1dcc3b8845d004a0e4c62d861b000e00d401140078bd62e6424a84930716001c22c84e7002100663b7801d008e1dcc24a83930ee20a243b0803105d6008c058800708b1002600c87690ee22a0c30983bd004a011c3b9801d00820e2c011839b0011010600e804712061dca00cc01d008e1dcc01284930a4a0e4c3b88c5b0c32184c2d48b7b00d20df4144846d0032010417083c919fa08d4628831f0b1e0e2c0114041804a1dc462d861d0a96007402387731676009a012c4d90ee100760238773003a1dbc012877108ba11843b680410ed100963b1888b0ee100763b18771004a1d840e1801c804b13ac3b884d10ec60204161876d08d2018c5d28b710b8218243b485a90049011e6138770802b0054037876e805b1db466d8004804f2e54011400f8346090400780d9179631041fa400f8346044c0168c4302e1000e0018831184e20ba001c0470142000c41280491042012c22c853d001e007404180270ec1012e140801c80930154001803d1049000e4178049105a011c0508003006a20aa001c049105a011c050882f00060162024c00100a9011e4178047105a0124027882b071601044108b71104d011e025882b192a011a025c501105e117402f8b7d0095017e417845d092a134428288250586149c410861b173200740038d3d08b10156024882a809f0124207882a808f0dfc023404b91162082024c82f0ff2136c2f48c6b10422e5405082a300bd011e4198760804300840a385d08043013c0108958807b0bdc66a4027821200f408989f8802f044c0138013002e02b2013c013004e2b1400b8a33026a087457d403589a213a41aa803518b500f65e58016806b026c30e402d805a0152013c0b507b900861d28b168013019c60587528003000410e89ba80031254024802717f600040248495004e0104413846109ae007424581c108d622145a683f30011000e0e0848b07e62212000c1c1091611a4254830518da105401a84f9082e012c07082e1169a05841f98015071a25cc00082fb1376080424a811306fa0e3c1b0806b0006130c0308021065e0414047806701020cfc0c6803d008e162c2e18a8500d9011e0338ae30b3e2e640ad8487010606bc16281fd146209740dc40338a4a011a00bcc5100660e540528017179901ae27e800b0a39005e00b808480b70eb45c4404f87562562002c7590f3e00143cd85e90c262cfc3b383231821001603380050f421d9c0e6879f009e1e645cf821b10be1e5c26b805b0f1a13dc0d0405b8f3e013c3cc80050f422e7c10d885f0f2e11841de8767172a20d43c0404f8ece00143d0804f0f1a2e5402d8780809f0734102848b01aa02740f540058ece00143cf84d9039a21fc0a98798805f0a4c1c0804f005e2c340338bad16b9013e5fd8788805f0b943b182e500ce00bc1358754805f0b943c4402380461d940388795005e1e3c024c9bb04022fe2017c79308ba1d940338d330ead00366238c9f0019009e0138c5f005d009e4308027105e0054017c02f1099009e00e804910c2103c0208387004d012641c808310c2210c27b80d502b20502017c8610082214c27c89970916086c0178839172a0bec421882f16ee17040aa87fe805f00741c982b9004e2cdc68c8c3f0b85009e41c884d064e214a00ec0270f92007403d87c6804f019c08981091066004c563401d804e1f4a003c48f0a4a140c1c5824d000e05e452f802f003900fe22e888a804f309c3ea80270c262dec59b8076804f30ec3e8804900fa1f3c01580150086013c3e1802705ee0a14035803f017a1f2a013c07d0f9e00ac3e380790faa14d40df8217069e009a03ec7d300f2025c3ea40278056010c013806a80931f443e980790faa01243e7807d057501263e887c900f21f543e98b8f0c4a151c31385b31506)) (q (ReplayFast.packedGroup 1 0x4c00180b307b900160008003013202d400180f70006000404c818700720342001c00500160024113813d001a2acc4fd80370452000c02b8ab1157e) (ReplayFast.packedGroup 0 0x1130006001c002800118a205ec05a8132800f00146288001000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16599 : (runProg 6 (evenMask 217) (s16599,get4 s16599 0) p16599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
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
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h42 h45 h46 h47 h64 h78 h79 h86 h87 h91 h94 h96 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u86 Z1528 86) 94) 96)
  have u90 := (R u96 (R u94 (R u86 Z1537 86) 94) 96)
  have u126 := (R u96 (R u94 (R u86 Z1541 86) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u41 := (R u57 (R u45 (R u42 Z2089 42) 45) 57)
  have good : Claims4 f s16599 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5339 u90 90) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1553,Z6937,Z1553,Z1553⟩,Z2690,Z3839⟩,⟨⟨(R Z276 u78 78),(R Z5752 u126 126),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1871,(R (R Z7201 u64 64) u128 128),Z1871,Z1871⟩,(R u53 Z2819 53),(R Z4250 u87 87)⟩,⟨⟨(R u68 Z590 68),(R Z6218 u46 46),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z2070,(R Z7804 u46 46),Z2070,Z2070⟩,(R u121 Z3037 121),Z4552⟩,⟨⟨(R u68 Z1010 68),(R (R Z6650 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R (R (R (R Z2399 u78 78) u106 106) u109 109) u126 126),Z3577,(R Z4852 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5521 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z1638 96),(R (R Z6991 u64 64) u128 128),(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2717,Z3880⟩,⟨⟨(R u4 Z353 4),(R Z5855 u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1959,Z7296,Z1959,Z1959⟩,Z2892,(R Z4310 u90 90)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6306,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R (R u42 (R Z2158 u41 41) 42) u46 46),(R Z3103 u128 128),(R Z4685 u126 126)⟩,⟨⟨Z1130,(R (R Z6710 u64 64) u128 128),Z1130,Z1130⟩,Z2484,Z3686,(R Z4888 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5555 u93 93),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1763 u106 106),Z7053,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2740 117),(R Z4016 u78 78)⟩,⟨⟨(R u65 Z428 65),Z6002,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z2000,(R (R Z7391 u64 64) u128 128),Z2000,Z2000⟩,(R u121 Z2936 121),(R Z4405 u93 93)⟩,⟨⟨(R u15 Z765 15),Z6406,(R u15 Z765 15),(R u15 Z765 15)⟩,Z2234,(R Z3260 u128 128),Z4726⟩,⟨⟨(R u96 (R u86 Z1223 86) 96),Z6787,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,(R u121 (R u117 Z2538 117) 121),Z3737,(R (R Z5207 u87 87) u90 90)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5582 u93 93) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z1831 4),(R (R Z7157 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2758 53),(R Z4210 u87 87)⟩,⟨⟨Z546,Z6106,Z546,Z546⟩,⟨Z2030,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2030,Z2030⟩,(R u57 (R u42 Z2956 42) 57),(R Z4505 u126 126)⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z6492 u64 64) u128 128),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,Z2278,Z3454,(R (R Z4814 u78 78) u93 93)⟩,⟨⟨(R u27 Z1349 27),Z6899,(R u27 Z1349 27),(R u27 Z1349 27)⟩,Z2611,Z3786,(R Z5267 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5369 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z1567 15),(R (R Z6945 u64 64) u128 128),(R u15 Z1567 15),(R u15 Z1567 15)⟩,Z2700,Z3859⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z5807,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R u117 Z1900 117),(R (R Z7247 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2833 117),(R Z4269 u90 90)⟩,⟨⟨(R u45 (R u15 Z603 15) 45),Z6234,(R u45 (R u15 Z603 15) 45),(R u45 (R u15 Z603 15) 45)⟩,⟨Z2076,(R (R (R Z7831 u47 47) u64 64) u128 128),Z2076,Z2076⟩,(R Z3073 u64 64),Z4606⟩,⟨⟨(R u68 Z1016 68),(R Z6662 u47 47),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2435,Z3593,(R (R Z4857 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5527 u93 93),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z7008 u64 64) u128 128),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,(R u53 Z2724 53),Z3884⟩,⟨⟨(R u68 Z367 68),(R Z5864 u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1968,(R Z7303 u46 46),Z1968,Z1968⟩,(R Z2909 u128 128),(R Z4376 u93 93)⟩,⟨⟨(R u15 Z708 15),Z6330,(R u15 Z708 15),(R u15 Z708 15)⟩,Z2189,(R (R (R Z3180 u30 30) u61 61) u64 64),Z4692⟩,⟨⟨Z1137,(R (R Z6730 u64 64) u128 128),Z1137,Z1137⟩,Z2491,Z3710,(R Z4894 u78 78)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z5568 u93 93),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1782,(R Z7065 u47 47),Z1782,Z1782⟩,(R u117 Z2744 117),(R Z4039 u78 78)⟩,⟨⟨(R u42 Z459 42),(R Z6018 u47 47),(R u42 Z459 42),(R u42 Z459 42)⟩,⟨Z2008,Z7398,Z2008,Z2008⟩,(R u121 Z2940 121),(R Z4410 u93 93)⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z6426,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,Z2239,Z3335,(R (R Z4773 u78 78) u87 87)⟩,⟨⟨(R u57 (R u27 Z1239 27) 57),(R Z6802 u46 46),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,Z2560,Z3756,(R (R Z5228 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5675,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z1837 4),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2782 117),(R Z4226 u87 87)⟩,⟨⟨(R u4 Z557 4),Z6142,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z2038,(R (R Z7566 u64 64) u128 128),Z2038,Z2038⟩,(R u57 Z3002 57),Z4520⟩,⟨⟨(R u4 Z978 4),Z6514,(R u4 Z978 4),(R u4 Z978 4)⟩,(R Z2290 u106 106),Z3467,(R (R Z4820 u78 78) u93 93)⟩,⟨⟨(R u27 Z1364 27),Z6910,(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2639,Z3792,(R Z5295 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5400 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1571 27),Z6960,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2706,Z3868⟩,⟨⟨(R u4 Z339 4),(R Z5814 u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u117 Z1913 117),(R Z7274 u46 46),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2844 117),(R Z4289 u90 90)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z6270,(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z2080,(R (R Z7842 u64 64) u128 128),Z2080,Z2080⟩,Z3086,(R Z4665 u126 126)⟩,⟨⟨(R u86 Z1105 86),(R Z6678 u47 47),(R u86 Z1105 86),(R u86 Z1105 86)⟩,(R (R Z2453 u79 79) u109 109),Z3613,(R Z4873 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5531 u93 93),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z1692 65),(R Z7027 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2729 53),(R Z3967 u126 126)⟩,⟨⟨(R u68 Z378 68),(R Z5872 u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1973,(R Z7340 u47 47),Z1973,Z1973⟩,(R u57 Z2918 57),(R Z4386 u93 93)⟩,⟨⟨(R u15 Z716 15),(R (R Z6346 u64 64) u128 128),(R u15 Z716 15),(R u15 Z716 15)⟩,(R (R Z2215 u41 41) u47 47),(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z4713 u126 126)⟩,⟨⟨Z1155,(R Z6744 u46 46),Z1155,Z1155⟩,(R Z2501 u128 128),Z3718,(R (R Z4899 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5572 u93 93),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1814,(R Z7078 u46 46),Z1814,Z1814⟩,(R u117 Z2749 117),(R Z4045 u78 78)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z6054,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z2021,(R Z7458 u47 47),Z2021,Z2021⟩,(R u57 Z2947 57),(R Z4418 u93 93)⟩,⟨⟨(R u65 Z851 65),(R (R Z6448 u64 64) u128 128),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u42 Z2243 42),Z3352,(R (R Z4783 u78 78) u87 87)⟩,⟨⟨Z1296,(R Z6865 u46 46),Z1296,Z1296⟩,Z2583,Z3763,(R (R Z5232 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5679,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1853 68),(R Z7184 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 (R u86 Z2789 86) 117),(R Z4234 u87 87)⟩,⟨⟨(R u4 Z564 4),(R Z6158 u47 47),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z2058,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2058,Z2058⟩,(R u57 (R u27 Z3012 27) 57),Z4534⟩,⟨⟨(R u4 Z986 4),(R (R Z6530 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,(R Z2294 u106 106),Z3540,(R (R (R Z4824 u78 78) u93 93) u126 126)⟩,⟨⟨(R u96 Z1438 96),Z6917,(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2665,Z3808,(R (R Z5305 u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5408 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z6970 u64 64) u128 128),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,Z2713,Z3876⟩,⟨⟨(R u4 Z346 4),Z5843,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1946 u46 46),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2878,(R (R Z4305 u90 90) u126 126)⟩,⟨⟨Z653,(R (R Z6290 u64 64) u128 128),Z653,Z653⟩,⟨(R u121 Z2125 121),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3099 u128 128),Z4677⟩,⟨⟨(R u94 (R u86 Z1116 86) 94),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u94 (R u86 Z1116 86) 94),(R u94 (R u86 Z1116 86) 94)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3671,(R Z4884 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5540 u93 93) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1750,(R (R Z7036 u64 64) u128 128),Z1750,Z1750⟩,(R (R u53 Z2736 53) u61 61),(R (R Z3985 u78 78) u90 90)⟩,⟨⟨(R u65 Z421 65),Z5966,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1977,(R (R Z7369 u64 64) u128 128),Z1977,Z1977⟩,(R u121 Z2931 121),(R Z4396 u93 93)⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z6378,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,Z2221,(R (R Z3237 u47 47) u61 61),Z4720⟩,⟨⟨(R (R Z1208 u22 22) u32 32),Z6774,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,(R Z2505 u128 128),Z3727,(R (R (R Z5194 u87 87) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5578 u93 93),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1818,(R Z7141 u46 46),Z1818,Z1818⟩,Z2753,(R (R Z4190 u87 87) u90 90)⟩,⟨⟨(R Z541 u79 79),(R Z6086 u46 46),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z2026,(R (R Z7478 u64 64) u128 128),Z2026,Z2026⟩,(R u57 (R u42 Z2952 42) 57),Z4494⟩,⟨⟨(R u27 Z935 27),Z6474,(R u27 Z935 27),(R u27 Z935 27)⟩,Z2267,Z3359,(R (R Z4792 u78 78) u90 90)⟩,⟨⟨(R Z1313 u30 30),(R (R (R Z6882 u47 47) u64 64) u128 128),(R Z1313 u30 30),(R Z1313 u30 30)⟩,Z2607,Z3780,(R (R Z5256 u87 87) u126 126)⟩⟩,⟨⟨⟨Z225,Z5704,Z225,Z225⟩,⟨(R u68 Z1860 68),Z7196,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2809 53),(R Z4242 u87 87)⟩,⟨⟨(R u68 Z581 68),Z6190,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z2065,(R Z7783 u46 46),Z2065,Z2065⟩,(R u121 Z3026 121),Z4541⟩,⟨⟨(R u68 Z999 68),Z6630,(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61),Z3566,(R Z4842 u78 78)⟩,⟨⟨(R (R Z1470 u30 30) u61 61),(R Z6928 u46 46),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2671,Z3830,(R (R Z5328 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5354 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u27 Z1564 27),Z6940,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2693,Z3840⟩,⟨⟨(R u15 Z301 15),Z5797,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u53 Z1874 53),Z7202,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2820 53),(R (R Z4257 u90 90) u93 93)⟩,⟨⟨(R u68 Z592 68),(R Z6224 u47 47),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z2071,(R (R Z7807 u64 64) u128 128),Z2071,Z2071⟩,(R u121 Z3039 121),Z4597⟩,⟨⟨(R u68 Z1012 68),(R (R Z6652 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R (R (R Z2400 u78 78) u106 106) u126 126),Z3579,(R Z4853 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5523 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 Z1640 96),(R Z7005 u46 46),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2718,Z3881⟩,⟨⟨(R u68 Z361 68),Z5859,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1961,Z7298,Z1961,Z1961⟩,Z2904,(R Z4312 u90 90)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6318,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R (R u42 (R Z2159 u41 41) 42) u46 46),(R Z3104 u128 128),(R Z4686 u126 126)⟩,⟨⟨Z1132,Z6716,Z1132,Z1132⟩,Z2485,Z3691,(R Z4889 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5557 u93 93) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1764 u106 106),Z7062,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2741 117),(R Z4028 u78 78)⟩,⟨⟨(R u65 Z430 65),Z6006,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z2001 u47 47),(R (R Z7392 u46 46) u47 47),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z2937 121),(R Z4406 u93 93)⟩,⟨⟨(R Z784 u32 32),Z6418,(R Z784 u32 32),(R Z784 u32 32)⟩,Z2236,(R Z3261 u128 128),(R Z4729 u126 126)⟩,⟨⟨(R u86 Z1224 86),Z6788,(R u86 Z1224 86),(R u86 Z1224 86)⟩,(R u121 (R u117 Z2544 117) 121),Z3738,(R (R Z5223 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5583 u93 93),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z1833 4),(R (R Z7162 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2759 53),(R Z4217 u87 87)⟩,⟨⟨(R u4 Z548 4),Z6110,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z2032,(R (R Z7488 u64 64) u128 128),Z2032,Z2032⟩,(R u121 Z2974 121),(R Z4506 u126 126)⟩,⟨⟨Z970,Z6498,Z970,Z970⟩,Z2285,Z3456,(R (R Z4815 u78 78) u93 93)⟩,⟨⟨(R u27 Z1353 27),Z6901,(R u27 Z1353 27),(R u27 Z1353 27)⟩,Z2623,Z3787,(R (R Z5283 u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5371 u90 90) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1568,Z6946,Z1568,Z1568⟩,Z2701,Z3860⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z5808,(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨(R u117 Z1903 117),(R Z7261 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2834 117),(R Z4270 u90 90)⟩,⟨⟨(R u45 Z609 45),Z6246,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z2077,(R (R Z7837 u46 46) u47 47),Z2077,Z2077⟩,(R Z3074 u64 64),Z4609⟩,⟨⟨Z1023,Z6666,Z1023,Z1023⟩,Z2444,Z3594,(R Z4858 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5528 u93 93),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 Z1649 96),Z7020,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u53 Z2725 53),Z3885⟩,⟨⟨(R u68 Z371 68),(R Z5866 u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1970,(R Z7304 u47 47),Z1970,Z1970⟩,(R Z2910 u128 128),(R Z4378 u93 93)⟩,⟨⟨(R u15 Z710 15),(R Z6334 u46 46),(R u15 Z710 15),(R u15 Z710 15)⟩,Z2198,(R (R (R (R Z3181 u30 30) u46 46) u61 61) u64 64),Z4694⟩,⟨⟨Z1146,Z6740,Z1146,Z1146⟩,Z2493,Z3712,(R Z4895 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5569 u93 93),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1787,(R (R Z7067 u64 64) u128 128),Z1787,Z1787⟩,(R u117 Z2745 117),(R (R Z4041 u78 78) u126 126)⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z6022,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z2010,(R (R Z7433 u64 64) u128 128),Z2010,Z2010⟩,(R u121 Z2942 121),(R (R Z4413 u93 93) u126 126)⟩,⟨⟨(R u65 Z840 65),(R Z6440 u47 47),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2240,Z3337,(R (R Z4775 u78 78) u87 87)⟩,⟨⟨(R u57 Z1242 57),(R Z6814 u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2576,Z3758,(R (R Z5229 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5676,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z1838 4),(R (R Z7172 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 (R u86 Z2783 86) 117),(R Z4229 u87 87)⟩,⟨⟨(R u4 Z560 4),Z6146,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z2044,(R Z7585 u47 47),Z2044,Z2044⟩,(R u57 (R u27 Z3003 27) 57),Z4526⟩,⟨⟨(R u4 Z980 4),(R Z6522 u47 47),(R u4 Z980 4),(R u4 Z980 4)⟩,(R Z2291 u106 106),Z3470,(R (R Z4821 u78 78) u93 93)⟩,⟨⟨(R u27 Z1367 27),(R Z6913 u46 46),(R u27 Z1367 27),(R u27 Z1367 27)⟩,Z2660,Z3800,(R Z5297 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5401 u90 90) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 (R u15 Z1572 15) 27),Z6964,(R u27 (R u15 Z1572 15) 27),(R u27 (R u15 Z1572 15) 27)⟩,Z2707,Z3873⟩,⟨⟨(R u4 Z340 4),(R Z5816 u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1924,Z7276,Z1924,Z1924⟩,(R u117 Z2846 117),(R Z4290 u90 90)⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),Z6274,(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z2081,(R (R (R Z7845 u46 46) u64 64) u128 128),Z2081,Z2081⟩,Z3092,(R Z4666 u126 126)⟩,⟨⟨(R u94 (R u86 Z1110 86) 94),Z6682,(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,Z2454,Z3620,(R (R Z4874 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5535 u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z1694 65),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2731 53),Z3970⟩,⟨⟨(R u68 Z379 68),Z5954,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1974,(R Z7350 u47 47),Z1974,Z1974⟩,(R u57 Z2922 57),(R Z4388 u93 93)⟩,⟨⟨(R u15 Z717 15),Z6350,(R u15 Z717 15),(R u15 Z717 15)⟩,Z2216,(R (R Z3233 u61 61) u64 64),(R Z4714 u126 126)⟩,⟨⟨Z1182,(R (R Z6747 u64 64) u128 128),Z1182,Z1182⟩,Z2502,Z3719,(R Z4900 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5575 u93 93) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1815,(R (R Z7081 u64 64) u128 128),Z1815,Z1815⟩,(R u117 Z2750 117),(R Z4046 u78 78)⟩,⟨⟨Z493,Z6077,Z493,Z493⟩,⟨Z2023,(R (R Z7460 u64 64) u128 128),Z2023,Z2023⟩,(R u57 (R u42 Z2949 42) 57),(R Z4420 u93 93)⟩,⟨⟨(R u86 Z903 86),Z6450,(R u86 Z903 86),(R u86 Z903 86)⟩,(R u42 Z2245 42),Z3353,(R (R (R Z4785 u78 78) u90 90) u93 93)⟩,⟨⟨Z1302,(R (R Z6873 u64 64) u128 128),Z1302,Z1302⟩,Z2584,Z3775,(R (R (R Z5233 u87 87) u93 93) u126 126)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5691 u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u68 Z1854 68),(R Z7185 u47 47),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2806,(R Z4237 u87 87)⟩,⟨⟨(R u4 Z566 4),Z6162,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z2059,(R (R Z7722 u64 64) u128 128),Z2059,Z2059⟩,(R u57 Z3013 57),Z4537⟩,⟨⟨(R u4 Z987 4),(R (R Z6532 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61),Z3547,(R (R Z4825 u78 78) u93 93)⟩,⟨⟨(R u96 Z1439 96),Z6919,(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2666,Z3823,(R Z5307 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5413 u90 90) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z6980,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,Z2714,Z3877⟩,⟨⟨(R u4 Z347 4),(R Z5848 u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1949 u46 46),(R Z7290 u47 47),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R Z2880 u64 64),(R (R Z4306 u90 90) u126 126)⟩,⟨⟨Z654,Z6294,Z654,Z654⟩,(R (R Z2131 u106 106) u109 109),(R Z3100 u128 128),Z4678⟩,⟨⟨(R u86 Z1118 86),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u86 Z1118 86),(R u86 Z1118 86)⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3677,(R Z4885 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5541 u93 93),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1760 u106 106),Z7038,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2737 117),(R (R Z3996 u78 78) u93 93)⟩,⟨⟨(R u65 Z422 65),Z5970,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1984,(R Z7384 u46 46),Z1984,Z1984⟩,(R u121 Z2932 121),(R Z4397 u93 93)⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z6394,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,Z2222,Z3257,(R Z4721 u126 126)⟩,⟨⟨(R u96 (R u86 Z1219 86) 96),(R Z6775 u46 46),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,(R Z2506 u128 128),Z3729,(R (R Z5204 u87 87) u90 90)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5579 u93 93) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z1822 4),Z7145,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2754 53),(R (R Z4198 u87 87) u93 93)⟩,⟨⟨(R Z543 u91 91),Z6094,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z2027,(R (R Z7483 u46 46) u47 47),Z2027,Z2027⟩,(R u57 Z2953 57),Z4496⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z6478 u46 46),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,Z2274,Z3373,(R (R Z4795 u78 78) u90 90)⟩,⟨⟨(R u27 Z1342 27),(R (R Z6883 u64 64) u128 128),(R u27 Z1342 27),(R u27 Z1342 27)⟩,Z2608,Z3782,(R Z5257 u87 87)⟩⟩,⟨⟨⟨Z250,(R Z5741 u126 126),Z250,Z250⟩,⟨(R u68 Z1862 68),Z7197,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2810 53),(R (R Z4245 u87 87) u126 126)⟩,⟨⟨(R u68 Z583 68),Z6206,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z2066,(R (R (R Z7793 u46 46) u64 64) u128 128),Z2066,Z2066⟩,(R u121 Z3027 121),(R Z4545 u126 126)⟩,⟨⟨(R u68 Z1002 68),Z6634,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R (R Z2395 u106 106) u109 109) u126 126),Z3569,(R (R Z4847 u78 78) u126 126)⟩,⟨⟨(R (R Z1471 u30 30) u61 61),(R Z6929 u47 47),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2672,Z3833,(R (R Z5333 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5361 u90 90) u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u27 (R u15 Z1565 15) 27),(R Z6942 u46 46),(R u27 (R u15 Z1565 15) 27),(R u27 (R u15 Z1565 15) 27)⟩,Z2694,Z3854⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z5798,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u53 (R u45 Z1879 45) 53),Z7220,(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R u53 Z2821 53),(R (R Z4258 u90 90) u93 93)⟩,⟨⟨Z595,(R (R Z6230 u64 64) u128 128),Z595,Z595⟩,⟨Z2072,(R (R (R Z7814 u46 46) u64 64) u128 128),Z2072,Z2072⟩,Z3052,Z4602⟩,⟨⟨(R u68 Z1013 68),Z6654,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2432,Z3589,(R Z4854 u78 78)⟩⟩,⟨⟨⟨Z35,(R Z5525 u93 93),Z35,Z35⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z7006 u47 47),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,(R u53 Z2721 53),Z3882⟩,⟨⟨(R u68 Z365 68),(R Z5860 u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1965,Z7301,Z1965,Z1965⟩,(R Z2906 u128 128),(R Z4373 u93 93)⟩,⟨⟨(R u15 Z706 15),Z6322,(R u15 Z706 15),(R u15 Z706 15)⟩,(R u42 (R Z2160 u41 41) 42),(R u121 (R u117 Z3142 117) 121),Z4689⟩,⟨⟨Z1134,Z6719,Z1134,Z1134⟩,Z2487,Z3696,(R (R Z4892 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5566 u93 93),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1765,Z7063,Z1765,Z1765⟩,(R u117 Z2742 117),(R Z4029 u78 78)⟩,⟨⟨(R u65 Z431 65),Z6010,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z2002 u47 47),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u121 Z2938 121),(R Z4408 u93 93)⟩,⟨⟨(R u96 Z803 96),Z6422,(R u96 Z803 96),(R u96 Z803 96)⟩,Z2237,Z3263,(R Z4730 u126 126)⟩,⟨⟨(R u96 Z1226 96),(R Z6789 u46 46),(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3739,(R (R Z5224 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5586 u93 93) u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z1834 4),(R (R Z7167 u46 46) u47 47),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2761 53),(R Z4218 u87 87)⟩,⟨⟨(R u4 Z551 4),Z6122,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z2033,Z7495,Z2033,Z2033⟩,(R u57 Z3000 57),(R Z4508 u126 126)⟩,⟨⟨(R u4 Z973 4),Z6506,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2287,Z3458,(R (R Z4817 u78 78) u93 93)⟩,⟨⟨(R u27 Z1358 27),Z6902,(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2634,Z3789,(R Z5292 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5386 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z1569 15),Z6953,(R u15 Z1569 15),(R u15 Z1569 15)⟩,Z2703,Z3861⟩,⟨⟨Z334,(R Z5812 u126 126),Z334,Z334⟩,⟨(R u117 Z1907 117),(R Z7262 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2835 117),(R Z4277 u90 90)⟩,⟨⟨(R u45 (R u15 Z615 15) 45),Z6250,(R u45 (R u15 Z615 15) 45),(R u45 (R u15 Z615 15) 45)⟩,⟨Z2078,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2078,Z2078⟩,(R Z3075 u64 64),(R Z4613 u126 126)⟩,⟨⟨(R u53 Z1038 53),(R (R Z6670 u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z2448 u109 109),Z3595,(R Z4869 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5529 u93 93),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z7023 u46 46),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R u53 Z2726 53),Z3886⟩,⟨⟨(R u68 Z372 68),(R Z5868 u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1971,(R (R Z7306 u64 64) u128 128),Z1971,Z1971⟩,(R Z2911 u128 128),(R Z4380 u93 93)⟩,⟨⟨(R u15 Z711 15),(R Z6338 u47 47),(R u15 Z711 15),(R u15 Z711 15)⟩,(R (R Z2210 u41 41) u47 47),(R (R (R (R Z3182 u30 30) u46 46) u61 61) u64 64),Z4698⟩,⟨⟨Z1151,Z6742,Z1151,Z1151⟩,Z2495,Z3713,(R (R Z4896 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5570 u93 93) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1808,Z7076,Z1808,Z1808⟩,(R u117 Z2747 117),(R (R Z4042 u78 78) u126 126)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z6026 u64 64) u128 128),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z2012,(R (R Z7443 u64 64) u128 128),Z2012,Z2012⟩,(R u121 Z2945 121),(R (R Z4414 u93 93) u126 126)⟩,⟨⟨(R u65 Z845 65),Z6442,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2241,Z3341,(R (R Z4780 u78 78) u87 87)⟩,⟨⟨(R u57 (R u27 Z1248 27) 57),(R Z6852 u46 46),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2581,Z3759,(R (R Z5230 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5677,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1848 68),Z7173,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2785 117),(R Z4230 u87 87)⟩,⟨⟨(R u4 Z561 4),Z6150,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z2052,(R (R (R Z7629 u46 46) u64 64) u128 128),Z2052,Z2052⟩,(R u57 Z3010 57),Z4529⟩,⟨⟨(R u4 Z982 4),(R Z6524 u47 47),(R u4 Z982 4),(R u4 Z982 4)⟩,(R Z2292 u106 106),Z3471,(R (R Z4822 u78 78) u93 93)⟩,⟨⟨Z1394,(R Z6914 u47 47),Z1394,Z1394⟩,Z2661,Z3801,(R (R Z5301 u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5406 u90 90) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z1573 15),Z6965,(R u15 Z1573 15),(R u15 Z1573 15)⟩,Z2709,Z3874⟩,⟨⟨(R u4 Z341 4),(R Z5841 u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1937,(R Z7279 u46 46),Z1937,Z1937⟩,Z2859,(R Z4294 u90 90)⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R Z6278 u46 46),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z2082,(R (R (R Z7847 u47 47) u64 64) u128 128),Z2082,Z2082⟩,Z3094,Z4674⟩,⟨⟨(R u94 (R u86 Z1113 86) 94),(R (R Z6686 u64 64) u128 128),(R u94 (R u86 Z1113 86) 94),(R u94 (R u86 Z1113 86) 94)⟩,Z2472,Z3642,(R Z4875 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5537 u93 93),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1712,(R Z7034 u47 47),Z1712,Z1712⟩,(R u53 Z2732 53),(R (R Z3982 u78 78) u87 87)⟩,⟨⟨(R u65 Z415 65),Z5958,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1975,(R Z7366 u46 46),Z1975,Z1975⟩,(R (R u57 (R Z2929 u41 41) 57) u61 61),(R Z4393 u93 93)⟩,⟨⟨(R u15 Z719 15),Z6354,(R u15 Z719 15),(R u15 Z719 15)⟩,Z2219,(R (R (R Z3234 u47 47) u61 61) u64 64),Z4717⟩,⟨⟨(R (R Z1203 u22 22) u32 32),(R Z6760 u46 46),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,(R Z2503 u128 128),Z3721,(R Z4902 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5576 u93 93),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1816,Z7098,Z1816,Z1816⟩,(R u117 Z2751 117),(R Z4047 u78 78)⟩,⟨⟨(R u27 (R u15 Z512 15) 27),Z6078,(R u27 (R u15 Z512 15) 27),(R u27 (R u15 Z512 15) 27)⟩,⟨Z2024,(R Z7470 u46 46),Z2024,Z2024⟩,(R u57 Z2950 57),Z4472⟩,⟨⟨(R Z914 u90 90),Z6462,(R Z914 u90 90),(R Z914 u90 90)⟩,Z2248,Z3355,(R (R Z4788 u78 78) u90 90)⟩,⟨⟨(R Z1311 u30 30),(R Z6879 u46 46),(R Z1311 u30 30),(R Z1311 u30 30)⟩,Z2585,Z3776,(R (R Z5234 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5692,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z1857 68),(R (R Z7187 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2807 53),(R Z4238 u87 87)⟩,⟨⟨(R u68 Z577 68),(R (R Z6166 u64 64) u128 128),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z2061,(R (R Z7726 u64 64) u128 128),Z2061,Z2061⟩,(R u57 (R u27 Z3014 27) 57),Z4538⟩,⟨⟨(R u4 Z989 4),(R (R Z6598 u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61),Z3550,(R Z4838 u78 78)⟩,⟨⟨(R (R Z1444 u90 90) u91 91),Z6923,(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,Z2667,Z3827,(R (R Z5308 u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5414 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z6981 u64 64) u128 128),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,Z2715,Z3878⟩,⟨⟨(R u4 Z351 4),Z5849,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1950 u46 46),(R (R (R Z7291 u47 47) u64 64) u128 128),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R Z2883 u64 64),(R (R Z4308 u90 90) u126 126)⟩,⟨⟨Z657,Z6298,Z657,Z657⟩,(R u42 Z2151 42),(R Z3101 u128 128),Z4679⟩,⟨⟨(R u94 (R u86 Z1119 86) 94),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,Z2481,Z3680,(R Z4886 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5552 u93 93),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1761,Z7048,Z1761,Z1761⟩,(R u117 Z2738 117),(R Z4004 u78 78)⟩,⟨⟨(R u65 Z424 65),Z5974,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1990,(R Z7385 u47 47),Z1990,Z1990⟩,(R u121 Z2933 121),(R Z4398 u93 93)⟩,⟨⟨Z758,(R (R Z6398 u64 64) u128 128),Z758,Z758⟩,Z2225,(R Z3258 u128 128),(R Z4722 u126 126)⟩,⟨⟨(R u86 Z1221 86),(R (R Z6778 u64 64) u128 128),(R u86 Z1221 86),(R u86 Z1221 86)⟩,(R u57 (R u53 Z2512 53) 57),Z3733,(R (R Z5205 u87 87) u90 90)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5580 u93 93),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z1827 4),(R Z7148 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2755 53),(R Z4206 u87 87)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z6098 u64 64) u128 128),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z2028,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2028,Z2028⟩,(R u57 (R u42 Z2954 42) 57),Z4498⟩,⟨⟨(R Z966 u87 87),Z6486,(R Z966 u87 87),(R Z966 u87 87)⟩,Z2275,Z3375,(R (R (R Z4797 u78 78) u90 90) u126 126)⟩,⟨⟨(R u27 Z1343 27),Z6888,(R u27 Z1343 27),(R u27 Z1343 27)⟩,Z2609,Z3783,(R Z5261 u87 87)⟩⟩,⟨⟨⟨(R Z254 u22 22),(R Z5748 u126 126),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u68 Z1863 68),(R Z7198 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2817 53),(R (R Z4246 u87 87) u126 126)⟩,⟨⟨(R u68 Z586 68),Z6210,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z2067,(R (R (R Z7795 u47 47) u64 64) u128 128),Z2067,Z2067⟩,(R u121 Z3028 121),(R Z4546 u126 126)⟩,⟨⟨(R u68 Z1004 68),(R Z6638 u46 46),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R (R (R (R Z2397 u78 78) u106 106) u109 109) u126 126),Z3570,(R Z4848 u78 78)⟩,⟨⟨(R (R Z1472 u30 30) u61 61),(R (R Z6931 u64 64) u128 128),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2677,Z3835,(R (R Z5336 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5362 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z1566 27),(R Z6943 u47 47),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2697,Z3858⟩,⟨⟨(R Z329 u79 79),Z5802,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R Z7237 u64 64) u128 128),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R u53 Z2822 53),(R Z4265 u90 90)⟩,⟨⟨(R u15 Z602 15),(R (R Z6232 u64 64) u128 128),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z2073,(R (R Z7817 u64 64) u128 128),Z2073,Z2073⟩,Z3072,Z4605⟩,⟨⟨(R u68 Z1015 68),(R Z6658 u46 46),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2433,Z3591,(R Z4855 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5526 u93 93),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z7007,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,(R u53 Z2722 53),Z3883⟩,⟨⟨(R u68 Z366 68),(R Z5862 u126 126),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1966,Z7302,Z1966,Z1966⟩,(R Z2907 u128 128),(R Z4374 u93 93)⟩,⟨⟨(R u15 Z707 15),Z6326,(R u15 Z707 15),(R u15 Z707 15)⟩,(R (R u42 (R Z2161 u41 41) 42) u46 46),(R (R (R Z3179 u46 46) u61 61) u64 64),Z4690⟩,⟨⟨Z1135,Z6725,Z1135,Z1135⟩,Z2489,Z3707,(R Z4893 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5567 u93 93),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1771,(R Z7064 u46 46),Z1771,Z1771⟩,(R u117 Z2743 117),(R Z4032 u78 78)⟩,⟨⟨Z436,(R Z6014 u46 46),Z436,Z436⟩,⟨(R Z2003 u47 47),(R (R (R Z7396 u47 47) u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u121 Z2939 121),(R Z4409 u93 93)⟩,⟨⟨(R u96 Z804 96),Z6425,(R u96 Z804 96),(R u96 Z804 96)⟩,Z2238,Z3331,(R (R (R Z4770 u78 78) u87 87) u93 93)⟩,⟨⟨(R u96 Z1228 96),(R (R Z6792 u64 64) u128 128),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3741,(R (R Z5226 u87 87) u93 93)⟩⟩,⟨⟨⟨Z175,(R Z5661 u126 126),Z175,Z175⟩,⟨(R u4 Z1836 4),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2780 117),(R Z4220 u87 87)⟩,⟨⟨(R u4 Z555 4),Z6126,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z2035,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2035,Z2035⟩,(R u57 Z3001 57),Z4512⟩,⟨⟨(R u4 Z976 4),Z6510,(R u4 Z976 4),(R u4 Z976 4)⟩,(R Z2289 u106 106),Z3462,(R (R Z4819 u78 78) u93 93)⟩,⟨⟨(R u27 Z1363 27),Z6908,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2635,Z3791,(R Z5294 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5397 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 (R u15 Z1570 15) 27),Z6957,(R u27 (R u15 Z1570 15) 27),(R u27 (R u15 Z1570 15) 27)⟩,Z2704,Z3866⟩,⟨⟨(R u4 Z335 4),Z5813,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u117 Z1909 117),(R (R Z7264 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2843 117),(R Z4285 u90 90)⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),Z6266,(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z2079,(R (R (R Z7841 u47 47) u64 64) u128 128),Z2079,Z2079⟩,Z3076,(R Z4614 u126 126)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z6674 u46 46),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,(R (R Z2449 u79 79) u109 109),Z3596,(R Z4872 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5530 u93 93) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z1689 65),(R (R Z7026 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2728 53),(R Z3966 u126 126)⟩,⟨⟨(R u68 Z373 68),(R Z5871 u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1972,Z7323,Z1972,Z1972⟩,(R u57 Z2914 57),(R Z4385 u93 93)⟩,⟨⟨(R u15 Z713 15),Z6342,(R u15 Z713 15),(R u15 Z713 15)⟩,(R (R Z2212 u41 41) u47 47),(R (R (R Z3183 u30 30) u46 46) u61 61),(R Z4702 u126 126)⟩,⟨⟨Z1153,Z6743,Z1153,Z1153⟩,Z2498,Z3716,(R Z4897 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5571 u93 93),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1813,Z7077,Z1813,Z1813⟩,(R u117 Z2748 117),(R (R Z4044 u78 78) u126 126)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z6030,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z2018,(R Z7457 u46 46),Z2018,Z2018⟩,Z2946,(R (R Z4416 u93 93) u126 126)⟩,⟨⟨(R u65 Z849 65),(R (R Z6446 u64 64) u128 128),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2242,Z3351,(R (R (R Z4782 u78 78) u87 87) u126 126)⟩,⟨⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R Z6859 u46 46),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,Z2582,Z3762,(R (R Z5231 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5678 u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1851 68),Z7179,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 (R u86 Z2786 86) 117),(R Z4233 u87 87)⟩,⟨⟨(R u4 Z563 4),(R Z6154 u46 46),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z2056,(R (R Z7632 u64 64) u128 128),Z2056,Z2056⟩,(R u57 Z3011 57),Z4530⟩,⟨⟨(R u4 Z984 4),Z6526,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2293,Z3538,(R (R Z4823 u78 78) u93 93)⟩,⟨⟨(R u27 Z1398 27),(R (R Z6916 u64 64) u128 128),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2663,Z3806,(R Z5302 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5407 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u93 93),Z6969,(R (R (R (R Z1605 u79 79) u87 87) u91 91) u93 93),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u93 93)⟩,Z2710,Z3875⟩,⟨⟨(R u4 Z345 4),Z5842,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1945 u46 46),(R (R Z7282 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2871,(R Z4302 u90 90)⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z6286,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u121 Z2123 121),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3098,Z4676⟩,⟨⟨(R u86 Z1114 86),(R (R Z6688 u64 64) u128 128),(R u86 Z1114 86),(R u86 Z1114 86)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3651,(R Z4883 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5538 u93 93),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u42 Z1729 42),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u53 Z2735 53),(R (R Z3984 u78 78) u87 87)⟩,⟨⟨(R u65 Z418 65),Z5962,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1976,(R Z7367 u47 47),Z1976,Z1976⟩,(R u121 Z2930 121),(R Z4394 u93 93)⟩,⟨⟨(R u15 Z722 15),Z6358,(R u15 Z722 15),(R u15 Z722 15)⟩,Z2220,(R (R (R Z3235 u47 47) u61 61) u64 64),Z4718⟩,⟨⟨(R Z1207 u32 32),Z6773,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R Z2504 u128 128),Z3722,(R (R Z4903 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5577 u93 93),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1817,Z7099,Z1817,Z1817⟩,(R u117 Z2752 117),(R Z4048 u78 78)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z6082,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z2025,(R Z7475 u46 46),Z2025,Z2025⟩,(R u57 Z2951 57),Z4490⟩,⟨⟨Z917,Z6470,Z917,Z917⟩,(R u42 Z2254 42),Z3357,(R (R Z4790 u78 78) u90 90)⟩,⟨⟨Z1312,(R (R (R Z6880 u46 46) u64 64) u128 128),Z1312,Z1312⟩,Z2602,Z3778,(R Z5249 u87 87)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5700 u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u68 Z1859 68),Z7193,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2808 53),(R Z4241 u87 87)⟩,⟨⟨(R u68 Z580 68),Z6174,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z2064,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2064,Z2064⟩,(R u57 (R u27 Z3015 27) 57),Z4540⟩,⟨⟨(R u4 Z990 4),(R (R Z6626 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z3563,(R Z4840 u78 78)⟩,⟨⟨(R (R Z1469 u30 30) u61 61),Z6927,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2668,Z3829,(R (R Z5310 u87 87) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5417 u90 90) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1637 96),Z6990,(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2716,Z3879⟩,⟨⟨(R u4 Z352 4),(R Z5850 u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1954,(R (R Z7292 u64 64) u128 128),Z1954,Z1954⟩,Z2891,(R Z4309 u90 90)⟩,⟨⟨Z663,Z6302,Z663,Z663⟩,(R (R u42 (R Z2157 u41 41) 42) u46 46),Z3102,Z4682⟩,⟨⟨(R u86 Z1125 86),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u86 Z1125 86),(R u86 Z1125 86)⟩,Z2482,Z3684,(R (R Z4887 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5554 u93 93),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1762 u106 106),(R Z7049 u46 46),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2739 117),(R Z4008 u78 78)⟩,⟨⟨(R u65 Z427 65),Z5986,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1998 u47 47),(R Z7389 u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z2935 121),(R Z4402 u93 93)⟩,⟨⟨(R u15 Z762 15),Z6402,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2233,(R Z3259 u128 128),Z4725⟩,⟨⟨(R u96 (R u86 Z1222 86) 96),Z6781,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,(R u57 (R u53 Z2518 53) 57),Z3735,(R (R (R Z5206 u87 87) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5581 u93 93),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z1828 4),Z7150,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2756 53),(R Z4209 u87 87)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z6100 u64 64) u128 128),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z2029,(R Z7486 u47 47),Z2029,Z2029⟩,(R u57 Z2955 57),Z4501⟩,⟨⟨(R Z967 u91 91),(R (R Z6490 u64 64) u128 128),(R Z967 u91 91),(R Z967 u91 91)⟩,Z2276,Z3451,(R (R Z4798 u78 78) u90 90)⟩,⟨⟨(R u27 Z1344 27),Z6892,(R u27 Z1344 27),(R u27 Z1344 27)⟩,Z2610,Z3784,(R (R Z5266 u87 87) u126 126)⟩⟩,⟨⟨⟨(R u86 Z270 86),Z5749,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u68 Z1864 68),(R Z7199 u47 47),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2818 53),(R Z4249 u87 87)⟩,⟨⟨(R u68 Z587 68),Z6214,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z2068,(R (R Z7796 u64 64) u128 128),Z2068,Z2068⟩,(R u121 Z3036 121),(R Z4548 u126 126)⟩,⟨⟨(R u68 Z1006 68),Z6646,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R (R (R Z2398 u78 78) u109 109) u126 126),Z3575,(R Z4850 u78 78)⟩,⟨⟨(R Z1473 u61 61),Z6934,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2683,Z3837,(R (R (R Z5338 u90 90) u93 93) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16599 ok16599)
