import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s32828 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 8560145030894435418160) (lf 90117)) (node (lf 15637749927) (lf 1035941170838618140) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 117660227125306) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 1044938474623098940) (lf 1941675) (lf 1941675))) (node (node (lf 1384601) (lf 95666437472284) (lf 140750642462788) (lf 1384601)) (node (lf 3288719405) (lf 1144016570537721914) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192783) (lf 138552290541646) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023651) (lf 7231916387398939181068) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 12080021511) (lf 10403094675) (lf 10403094675)) (node (lf 466997) (lf 927853678659469356) (lf 466997) (lf 466997)) (node (lf 972895731106496662) (lf 9372081023002843512934) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153061709118619838) (lf 6789077440436839301140) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 4093878299) (lf 139647037456496) (lf 4093878299) (lf 4093878299)) (node (lf 140200551866527) (lf 125356003328046) (lf 140200551866527) (lf 140200551866527)) (node (lf 811043) (lf 846761398985261082) (lf 811043) (lf 811043)) (node (lf 3440941) (lf 7010555466210603302938) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1138823) (lf 3457381) (lf 7231970454783723536440) (lf 1138823)) (node (lf 3959775243) (lf 123151745499164) (lf 3959775243) (lf 3959775243)) (node (lf 5302214723) (lf 7896134317226884448332) (lf 5302214723) (lf 5302214723)) (node (lf 7315693613) (lf 1022435875957178438) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476885643) (lf 8926396444) (lf 11476885643) (lf 11476885643)) (node (lf 3959840803) (lf 1026937273877037140) (lf 3959840803) (lf 3959840803)) (node (lf 14430150867) (lf 126458065109076) (lf 14430150867) (lf 14430150867)) (node (lf 16980549861) (lf 882782498147827724) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516071190675) (lf 963883575726948357) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178124557991190806554) (lf 117653784674348) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709622493385) (lf 1022424876948422668) (lf 123709622493385) (lf 123709622493385)) (node (lf 3482023) (lf 6936768486617095995412) (lf 3482023) (lf 3482023))) (node (node (lf 794653) (lf 1294364) (lf 794653) (lf 794653)) (node (lf 4765294659) (lf 918833287546896436) (lf 4765294659) (lf 4765294659)) (node (lf 134705543946405) (lf 90168208523300) (lf 134705543946405) (lf 134705543946405)) (node (lf 3391803) (lf 6936768495413189017636) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1220741) (lf 3441009) (lf 855787288662622268) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 138546787516444) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12248998395249496195084) (lf 1026932872743518284) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523735087) (lf 7010402336126691033100) (lf 8523735087) (lf 8523735087))) (node (node (lf 9961593089371192508422) (lf 1294469) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103916265447603) (lf 125354929684580) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311307530389) (lf 1135024762163953750) (lf 119311307530389) (lf 119311307530389)) (node (lf 139654554501334) (lf 6936669404126758780942) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 963857191877664902) (lf 117656804786262) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 68723570860085) (lf 17046683692) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980385997) (lf 1022435872199081998) (lf 16980385997) (lf 16980385997)) (node (lf 3211535) (lf 1153025968144105492) (lf 3211535) (lf 3211535))) (node (node (lf 125906229469349) (lf 963865983540641820) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377182403) (lf 98963563429940) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 846773495223779376) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162439) (lf 792724800190939174) (lf 3162439) (lf 3162439)))) (node (node (node (lf 598033) (lf 3416479) (lf 140750105591868) (lf 598033)) (node (lf 97318524510351) (lf 927837191353778222) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232104501263) (lf 117661569302606) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312604388730732592) (lf 6493929530858903093260) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5435957263) (lf 139647037456428) (lf 5435957263) (lf 5435957263)) (node (lf 9002839869819446395028) (lf 837768490630152236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232775720983) (lf 125359358771296) (lf 52232775720983) (lf 52232775720983)) (node (lf 141304224653501) (lf 846754801579950094) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14563877013) (lf 15033171975) (lf 14563877013) (lf 14563877013)) (node (lf 138551150198964) (lf 8486430111093989425198) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364451407) (lf 1022435872601735188) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244315) (lf 1153018271696814102) (lf 3244315) (lf 3244315))) (node (node (lf 1035923583082487942) (lf 927843783054671900) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127007486189767) (lf 918836584605384762) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108407095464) (lf 1022424879901212728) (lf 128108407095464) (lf 128108407095464)) (node (lf 3260753) (lf 7969822198936891752496) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 155655) (lf 3162463) (lf 1153029268558086192) (lf 155655)) (node (lf 12416589993) (lf 963886874261880860) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 102262098313274) (lf 7047094345) (lf 7047094345)) (node (lf 1859787) (lf 140750105829436) (lf 1859787) (lf 1859787))) (node (node (lf 1138699) (lf 112155286536199) (lf 1044943972181082182) (lf 1138699)) (node (lf 7583703081) (lf 1008918477321011276) (lf 7583703081) (lf 7583703081)) (node (lf 62127843418129) (lf 963886876006727764) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056371) (lf 7010591487311040937996) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 963872580610506757) (lf 12013723795) (lf 12013723795)) (node (lf 3825639465) (lf 1144026463994478636) (lf 3825639465) (lf 3825639465)) (node (lf 1108003719927611542) (lf 139654889193596) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304291885280) (lf 6789095454835348815892) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 4093878293) (lf 17046741118) (lf 4093878293) (lf 4093878293)) (node (lf 139650796044446) (lf 1135002771931398190) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859747) (lf 124804905173018) (lf 1859747) (lf 1859747)) (node (lf 3408175) (lf 1153022670011826202) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1204363) (lf 3457383) (lf 8560136028093227171896) (lf 1204363)) (node (lf 12550758539) (lf 139646433181724) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 9298086866831360507980) (lf 13893214411) (lf 13893214411)) (node (lf 16980484325) (lf 15234482256) (lf 16980484325) (lf 16980484325))) (node (node (lf 42332338626571) (lf 1105948) (lf 42332338626571) (lf 42332338626571)) (node (lf 12148170899) (lf 117658348109910) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 139652204838996) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 140746884251660) (lf 16443547829) (lf 16443547829))) (node (node (lf 954846693886673028) (lf 113258758275150) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399583387) (lf 7516930092) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008925627905638552) (lf 124803965763596) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178761) (lf 8560081965106489327636) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 102258474057756) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 927840485325258804) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 1022418281623388198) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522875) (lf 1153018272636338212) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3539313) (lf 7969876248729490063420) (lf 188423)) (node (lf 26941189349415) (lf 1144052852273938460) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 1135019264605814860) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 1152999579327774732) (lf 16040911023) (lf 16040911023))) (node (node (lf 113811198713999) (lf 138549069406332) (lf 113811198713999) (lf 113811198713999)) (node (lf 103915996995733) (lf 1294448) (lf 103915996995733) (lf 103915996995733)) (node (lf 16443449557) (lf 9372081014206750490710) (lf 16443449557) (lf 16443449557)) (node (lf 1007675) (lf 7305658328797149446158) (lf 1007675) (lf 1007675))) (node (node (lf 204823) (lf 14362402902) (lf 204823) (lf 204823)) (node (lf 4094074925) (lf 810743597954924590) (lf 4094074925) (lf 4094074925)) (node (lf 16913268948) (lf 140754333843470) (lf 16913268948) (lf 16913268948)) (node (lf 3178773) (lf 81370169344020) (lf 3178773) (lf 3178773))) (node (node (lf 1026919682161262724) (lf 95665028186140) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670170696942895236) (lf 1008905280094470196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 1022424879364341808) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 8560118003799113007142) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760605869320014184452) (lf 3539325) (lf 972881979022901310) (lf 79791760605869320014184452)) (node (lf 131404458762415) (lf 12080889908) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644899552838074382) (lf 13825163342) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958515) (lf 6493947545257412608012) (lf 958515) (lf 958515))) (node (node (lf 401425) (lf 963865986829303854) (lf 401425) (lf 401425)) (node (lf 3825623079) (lf 98963563118636) (lf 3825623079) (lf 3825623079)) (node (lf 65427317907479) (lf 139653010145376) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445872513900345131196) (lf 1153025967741452302) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10404224881745549475850) (lf 15301640197) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1564735) (lf 954858786031042606) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1022408384944848918) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 7305757412386998288406) (lf 3244321) (lf 3244321))) (node (node (lf 3288670247) (lf 1135009369000722460) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 7822347331036307374138) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 1044959920468590648) (lf 892971) (lf 892971)) (node (lf 3473749) (lf 7010609521500759752752) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286739) (lf 3342687) (lf 1153030368069730352) (lf 286739)) (node (lf 1400875) (lf 14227767324) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 9371972912422530613306) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 1022425980218163268) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812062219) (lf 116553869918213) (lf 1153049061244076102) (lf 1812062219)) (node (lf 97318457376912) (lf 954876381304094798) (lf 97318457376912) (lf 97318457376912)) (node (lf 101553901350691461298454544) (lf 1035944469373599828) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9224480056518695862450) (lf 846753701128798220) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7748434236364146507923) (lf 12483338298) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716906541208) (lf 113257214492716) (lf 101716906541208) (lf 101716906541208)) (node (lf 12691760790363645214744) (lf 1022398488668962828) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249059040) (lf 8559982885914686996500) (lf 17249059040) (lf 17249059040))) (node (node (lf 105014032031887) (lf 102265185058844) (lf 105014032031887) (lf 105014032031887)) (node (lf 516153) (lf 9372080992216517935150) (lf 516153) (lf 516153)) (node (lf 107598678076773038304280644) (lf 140752723329050) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 1153025968546758682) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3342697) (lf 8560145035292481929272) (lf 1597587)) (node (lf 33538393350181) (lf 1135030259721961500) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893197963) (lf 9371900864724097204300) (lf 13893197963) (lf 13893197963)) (node (lf 7584211047) (lf 17181925456) (lf 7584211047) (lf 7584211047))) (node (node (lf 81000833945388945089052676) (lf 113260301967438) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 1135024764445753430) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1135024762163773526) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800663) (lf 666610815545278478) (lf 8523800663) (lf 8523800663))) (node (node (lf 1237015) (lf 1144027563506122757) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 15301640236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909840411) (lf 1022398488803180558) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 1153022669609173012) (lf 3293449) (lf 3293449))) (node (node (lf 11476983971) (lf 6040158236) (lf 11476983971) (lf 11476983971)) (node (lf 46734412128323) (lf 9298086853637220974644) (lf 46734412128323) (lf 46734412128323)) (node (lf 108203214782563847118798918) (lf 1022424878693253158) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522881) (lf 1153024869706203172) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3473779) (lf 891816086621175868) (lf 1237127)) (node (lf 34637770743823) (lf 113260301500460) (lf 34637770743823) (lf 34637770743823)) (node (lf 15906480269) (lf 7896161339924160348238) (lf 15906480269) (lf 15906480269)) (node (lf 62129856913489) (lf 6789068428839538032652) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6420178585566483398790) (lf 95666571690028) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973625493) (lf 17046945918) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 126451354222682) (lf 134704738771093) (lf 134704738771093)) (node (lf 2072701) (lf 6936768483318561112078) (lf 2072701) (lf 2072701))) (node (node (lf 5972893717) (lf 1089626) (lf 5972893717) (lf 5972893717)) (node (lf 8389107757) (lf 837765194242801710) (lf 8389107757) (lf 8389107757)) (node (lf 53332690034775) (lf 1022413882368851988) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293461) (lf 6936669408524805292054) (lf 3293461) (lf 3293461))) (node (node (lf 88859811084653856798556166) (lf 1008905279020367900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 126455917625396) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227529) (lf 1044959919931719728) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457357) (lf 855775194034716710) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1646727) (lf 3441023) (lf 891820483728162884) (lf 1646727)) (node (lf 131404458746023) (lf 954865386187817018) (lf 131404458746023) (lf 131404458746023)) (node (lf 113813011087502) (lf 1026933972255146062) (lf 113813011087502) (lf 113813011087502)) (node (lf 811091) (lf 693631313797922828) (lf 811091) (lf 811091))) (node (node (lf 11879456911) (lf 11678031918) (lf 11879456911) (lf 11879456911)) (node (lf 7986470969) (lf 918836583665713196) (lf 7986470969) (lf 7986470969)) (node (lf 119311441748167) (lf 1144039658134306916) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902398014) (lf 1153029266276384782) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 837756402512576650) (lf 126452897808486) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 516143) (lf 963865985285799982) (lf 516143) (lf 516143)) (node (lf 6510288977) (lf 1022425977131155478) (lf 6510288977) (lf 6510288977)) (node (lf 3227941) (lf 891795194960723990) (lf 3227941) (lf 3227941))) (node (node (lf 3825541157) (lf 112156226453532) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 113262180548666) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811083) (lf 1022424880169648188) (lf 811083) (lf 811083)) (node (lf 3178841) (lf 7969840213335401267248) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1153040263674527792) (lf 1138821)) (node (lf 3020251147) (lf 1026938369496236060) (lf 3020251147) (lf 3020251147)) (node (lf 1044953874296258756) (lf 138550948364346) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584194637) (lf 1044959921273897028) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476770955) (lf 123151744991239) (lf 140753058463824) (lf 11476770955)) (node (lf 1466419) (lf 13825720398) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 1144030862041104468) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 1153024868095590412) (lf 8389566517) (lf 8389566517))) (node (node (lf 83417800140907063963435012) (lf 13690830853) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665770) (lf 116554273030188) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441764553) (lf 1022413881831981068) (lf 119311441764553) (lf 119311441764553)) (node (lf 3227907) (lf 1153011674492731412) (lf 3227907) (lf 3227907))) (node (node (lf 104464276209806) (lf 10603937820) (lf 104464276209806) (lf 104464276209806)) (node (lf 499761) (lf 9371783757939645825076) (lf 499761) (lf 499761)) (node (lf 134705812644037) (lf 846766896543399972) (lf 134705812644037) (lf 134705812644037)) (node (lf 3408183) (lf 1153049058291286042) (lf 3408183) (lf 3408183)))) (node (node (node (lf 172037) (lf 3539307) (lf 140749837041720) (lf 172037)) (node (lf 59926403915789) (lf 1144039658134208540) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 9371909871923351961676) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 17181728862) (lf 8523735143) (lf 8523735143))) (node (node (lf 112159649513604) (lf 123155906297863) (lf 112159649513604) (lf 112159649513604)) (node (lf 31339638464533) (lf 138549069316186) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623764) (lf 9371972927815693402198) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974935) (lf 6936651389728249266190) (lf 974935) (lf 974935))) (node (node (lf 118208171532435) (lf 14228168788) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124085) (lf 917548) (lf 4094124085) (lf 4094124085)) (node (lf 12765696388194831515674) (lf 1022420479036063758) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244301) (lf 846758100114833428) (lf 3244301) (lf 3244301))) (node (node (lf 55528894341157) (lf 138546786959388) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 117659824472116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 1044959919260631078) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227973) (lf 6789194543922755797030) (lf 3227973) (lf 3227973)))) (node (node (node (lf 335879) (lf 3187075) (lf 1044938474622943292) (lf 335879)) (node (lf 91277957943850287122169870) (lf 10604118060) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232238784583) (lf 9298113889528636407886) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510992464) (lf 666609716033650700) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600842271574514024582) (lf 123154228576300) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134702322458773) (lf 963865983540641836) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 139646433362010) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711436586065690684) (lf 1153018271159943182) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10268893333) (lf 139646433181703) (lf 10268893333) (lf 10268893333)) (node (lf 68723570810909) (lf 918829989012013102) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701911) (lf 1022424877485293588) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227927) (lf 6789194535126662774806) (lf 3227927) (lf 3227927))) (node (node (lf 127005338427555) (lf 12080021532) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821732469624815622) (lf 138550545711156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542568) (lf 140754334122032) (lf 128108541542568) (lf 128108541542568)) (node (lf 3457359) (lf 6936804530807277813808) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1646725) (lf 1089543) (lf 107758448410692) (lf 1646725)) (node (lf 8781505959783715651726) (lf 1035930179480633402) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071970524325265550) (lf 126457662455886) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023669) (lf 1153011673955860492) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 1144009971924451374) (lf 1543675923) (lf 1543675923)) (node (lf 4228177943) (lf 102260621656108) (lf 4228177943) (lf 4228177943)) (node (lf 135804250415255) (lf 15435956326) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358953151) (lf 972855591146553358) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 102264984453258) (lf 1135033558861054054) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341883) (lf 11677679662) (lf 8523341883) (lf 8523341883)) (node (lf 1859683) (lf 1044959918186889238) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 140747555454998) (lf 3162407) (lf 3162407))) (node (node (lf 7046897705) (lf 954876376337989660) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 116560715481146) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 972880880249536572) (lf 1958125) (lf 1958125)) (node (lf 3293529) (lf 7305766433879904206896) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 1153025970023153712) (lf 155653)) (node (lf 11879653541) (lf 113257214492700) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 9298122885732774887482) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 1044959920737026108) (lf 1958115) (lf 1958115))) (node (node (lf 1646745) (lf 98959536390151) (lf 1153049061109858372) (lf 1646745)) (node (lf 62125695688749) (lf 927853684028194892) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434513) (lf 139651802185806) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023635) (lf 792710505600253964) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 12080701492) (lf 12013707411) (lf 12013707411)) (node (lf 3825639465) (lf 112156226453548) (lf 3825639465) (lf 3825639465)) (node (lf 1108004270019068054) (lf 16912449648) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153061709118554302) (lf 1153003977911222292) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 15944730714125) (lf 16912449541) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551768223) (lf 126455514972206) (lf 140200551768223) (lf 140200551768223)) (node (lf 1876195) (lf 1022420479841370138) (lf 1876195) (lf 1876195)) (node (lf 3457325) (lf 1153018271965249562) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204359) (lf 3506533) (lf 846777890384609336) (lf 1204359)) (node (lf 12550791339) (lf 7516930076) (lf 12550791339) (lf 12550791339)) (node (lf 6107553867) (lf 927853679464792140) (lf 6107553867) (lf 6107553867)) (node (lf 8389501005) (lf 124807858077766) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624369291) (lf 229381) (lf 13624369291) (lf 13624369291)) (node (lf 3959840787) (lf 116558836662356) (lf 3959840787) (lf 3959840787)) (node (lf 14295916739) (lf 14227996756) (lf 14295916739) (lf 14295916739)) (node (lf 16980549845) (lf 8560172032700990390284) (lf 16980549845) (lf 16980549845))) (node (node (lf 117110136283283) (lf 963883579015348302) (lf 117110136283283) (lf 117110136283283)) (node (lf 105016045559987) (lf 117655261069356) (lf 105016045559987) (lf 105016045559987)) (node (lf 123709622493337) (lf 1022425976460066828) (lf 123709622493337) (lf 123709622493337)) (node (lf 3514795) (lf 7010555462912068419604) (lf 3514795) (lf 3514795))) (node (node (lf 794649) (lf 138549069316124) (lf 794649) (lf 794649)) (node (lf 13356277955) (lf 112162266251316) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229124) (lf 1044959919126413348) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440955) (lf 7010555471708161441828) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1351813) (lf 3457393) (lf 7969849227131725791292) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 139646433361948) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124497688531386380) (lf 125358016593996) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449731119) (lf 7305550241306580729868) (lf 7449731119) (lf 7449731119))) (node (node (lf 81605370723237347941498886) (lf 1294471) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716973740197) (lf 15302115428) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916741) (lf 1144031961552912470) (lf 14295916741) (lf 14295916741)) (node (lf 1024123) (lf 738668409583337486) (lf 1024123) (lf 1024123))) (node (node (lf 963857191810515078) (lf 14362001413) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33539064438813) (lf 1144052852273938476) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980287693) (lf 124804099981326) (lf 16980287693) (lf 16980287693)) (node (lf 3244303) (lf 1153029266679037972) (lf 3244303) (lf 3244303))) (node (node (lf 810740302977712260) (lf 95663551791132) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 125908377247941) (lf 12080332852) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394310) (lf 1130506872374657072) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211591) (lf 8560081975002093977638) (lf 3211591) (lf 3211591)))) (node (node (node (lf 335897) (lf 3441021) (lf 1153049060572987452) (lf 335897)) (node (lf 105015240155303) (lf 95668115734574) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465414) (lf 9298122896727891165262) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 974965) (lf 6936651388628737638412) (lf 974965) (lf 974965))) (node (node (lf 139277) (lf 810743599364210734) (lf 139277) (lf 139277)) (node (lf 9002857884217955877012) (lf 918833285130780716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 126458870415456) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249050813) (lf 1153024868229808142) (lf 17249050813) (lf 17249050813))) (node (node (lf 14564139161) (lf 15033491552) (lf 14564139161) (lf 14564139161)) (node (lf 138551150198964) (lf 113261375242286) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364418639) (lf 124804502634516) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277083) (lf 828744800177422358) (lf 3277083) (lf 3277083))) (node (node (lf 1035923583015338118) (lf 954865381221548060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 918836586081779770) (lf 127008023060679) (lf 127008023060679)) (node (lf 909421) (lf 1022425979412856888) (lf 909421) (lf 909421)) (node (lf 3342673) (lf 828759094768107568) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548871) (lf 3244383) (lf 891809488611885104) (lf 548871)) (node (lf 15637815465) (lf 1026937269984591900) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 12482986042) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 140754334220348) (lf 1859755) (lf 1859755))) (node (node (lf 1006739467) (lf 112159246352412) (lf 140750776565830) (lf 1006739467)) (node (lf 91882494582086001678942224) (lf 112160790151244) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192777) (lf 117661971955796) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859795) (lf 7231952416195958210572) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 963872580610506759) (lf 14161207443) (lf 14161207443)) (node (lf 101716906541208) (lf 954876376337989676) (lf 101716906541208) (lf 101716906541208)) (node (lf 1777753) (lf 138001326563388) (lf 1777753) (lf 1777753)) (node (lf 17249059068) (lf 6936669407425293664276) (lf 17249059068) (lf 17249059068))) (node (node (lf 4093878285) (lf 17046683655) (lf 4093878285) (lf 4093878285)) (node (lf 139650795946142) (lf 1144009971320356910) (lf 139650795946142) (lf 139650795946142)) (node (lf 1876069) (lf 1022435873004388378) (lf 1876069) (lf 1876069)) (node (lf 3440943) (lf 7010609509406131847194) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1335435) (lf 3539303) (lf 1153024871048380472) (lf 1335435)) (node (lf 837765199679471754) (lf 1026943867054456860) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13758980291) (lf 9371873843126332932172) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 127558583386192) (lf 15906676941) (lf 15906676941))) (node (node (lf 24740957921293) (lf 138546786828295) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550824099) (lf 1008923974879150166) (lf 12550824099) (lf 12550824099)) (node (lf 963886882651390098) (lf 1035945568885227606) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16443416757) (lf 140746884366348) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230218758660702340) (lf 13825515598) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015911276699) (lf 737324) (lf 105015911276699) (lf 105015911276699)) (node (lf 977398781112287384) (lf 1044959917515800588) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3211529) (lf 1153018271562596372) (lf 3211529) (lf 3211529))) (node (node (lf 2885984291) (lf 112155286667292) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 8265069185507607035956) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 846767996055027750) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3350935) (lf 7231952429390097743908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 319495) (lf 3359091) (lf 8560172059089269456956) (lf 319495)) (node (lf 26941189349391) (lf 95668115193900) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980237) (lf 1144026463994773580) (lf 13758980237) (lf 13758980237)) (node (lf 17114718415) (lf 5682263784414951669772) (lf 17114718415) (lf 17114718415))) (node (node (lf 113810124955787) (lf 139648581017726) (lf 113810124955787) (lf 113810124955787)) (node (lf 99517816152213) (lf 138549069316208) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564368533) (lf 15033172058) (lf 14564368533) (lf 14564368533)) (node (lf 2072827) (lf 747675608838094862) (lf 2072827) (lf 2072827))) (node (node (lf 5972893719) (lf 1144031962157006934) (lf 5972893719) (lf 5972893719)) (node (lf 4094074909) (lf 98967723868206) (lf 4094074909) (lf 4094074909)) (node (lf 16913268940) (lf 1022401787740766228) (lf 16913268940) (lf 16913268940)) (node (lf 3195157) (lf 140747421122580) (lf 3195157) (lf 3195157))) (node (node (lf 1368103) (lf 11677319196) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 123157382692916) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243941) (lf 96763667677232) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342663) (lf 7010609516003201613862) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1187975) (lf 3359103) (lf 104459913527358) (lf 1187975)) (node (lf 131403519221903) (lf 1135006072748081204) (lf 131403519221903) (lf 131403519221903)) (node (lf 113813078204559) (lf 1135020364117262414) (lf 113813078204559) (lf 113813078204559)) (node (lf 974947) (lf 6789095450437302304780) (lf 974947) (lf 974947))) (node (node (lf 663569) (lf 95665028186117) (lf 663569) (lf 663569)) (node (lf 3825623063) (lf 12080021548) (lf 3825623063) (lf 3825623063)) (node (lf 103367511432038939215151174) (lf 126459138850916) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089087) (lf 7305793436785970806798) (lf 2089087) (lf 2089087))) (node (node (lf 10404368996933625331722) (lf 15301910628) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 516155) (lf 116559910174766) (lf 516155) (lf 516155)) (node (lf 53332690018385) (lf 1022418280549646358) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 7969840199041750106134) (lf 3277089) (lf 3277089))) (node (node (lf 3825541159) (lf 1144016568389681180) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 7896134307331279798330) (lf 127008023109831) (lf 127008023109831)) (node (lf 909411) (lf 140752723574840) (lf 909411) (lf 909411)) (node (lf 3490133) (lf 7231970450385677025328) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 96763332132912) (lf 548883)) (node (lf 3154485291) (lf 1144030862041055260) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 126456320278586) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 124807723745348) (lf 1941613) (lf 1941613))) (node (node (lf 5033287691) (lf 116553869918215) (lf 118753564754000) (lf 5033287691)) (node (lf 11879694480) (lf 963883580558852174) (lf 11879694480) (lf 11879694480)) (node (lf 101553901350691461164236816) (lf 116555749474388) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007157) (lf 7969840193544191967244) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 12482723847) (lf 1220629) (lf 1220629)) (node (lf 12416516248) (lf 13825065004) (lf 12416516248) (lf 12416516248)) (node (lf 12691792317210438467608) (lf 1022399588180606988) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17249042656) (lf 1153006176934510612) (lf 17249042656) (lf 17249042656))) (node (node (lf 105014031999119) (lf 112160789856284) (lf 105014031999119) (lf 105014031999119)) (node (lf 516145) (lf 8264979113515059462196) (lf 516145) (lf 516145)) (node (lf 107598678076773038304280612) (lf 1022408385884373028) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375413) (lf 891797394923503642) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597603) (lf 3359083) (lf 1153025970560024632) (lf 1597603)) (node (lf 26941055082509) (lf 1144037459110920220) (lf 26941055082509) (lf 26941055082509)) (node (lf 927853687049044106) (lf 963882476483821644) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523751535) (lf 124809066037336) (lf 8523751535) (lf 8523751535))) (node (node (lf 81000834017453136398098436) (lf 116558836850772) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 29140480991253) (lf 123155906297946) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 1144031961552732246) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040503) (lf 666610816484802574) (lf 1040503) (lf 1040503))) (node (node (lf 10256777027746147745798) (lf 1144027563506122759) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224218816401005428890) (lf 1144039658134208556) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696389844703002698) (lf 1022401787338113038) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326217) (lf 7010609506107596963860) (lf 3326217) (lf 3326217))) (node (node (lf 12013854883) (lf 123151745122332) (lf 12013854883) (lf 12013854883)) (node (lf 55530505150531) (lf 9371873829932193398836) (lf 55530505150531) (lf 55530505150531)) (node (lf 108203214782563847118798886) (lf 1022425978204897318) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 855774094523088932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3506547) (lf 1153030368875036732) (lf 1368199)) (node (lf 34637770711055) (lf 116558836432940) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062962225558880396) (lf 8265096221399022469198) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856716849) (lf 6936642381429482881036) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7600770206283894702214) (lf 98964972404780) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702591025317) (lf 918829986595848236) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443416773) (lf 15435874394) (lf 16443416773) (lf 16443416773)) (node (lf 1711436586065756268) (lf 7010555459613533536270) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 466969) (lf 737287) (lf 466969) (lf 466969)) (node (lf 8389107741) (lf 837765195719196718) (lf 8389107741) (lf 8389107741)) (node (lf 53332690034767) (lf 1022418280415428628) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326229) (lf 1153006177068728342) (lf 3326229) (lf 3326229))) (node (node (lf 96218610196643) (lf 1026919677798285340) (lf 96218610196643) (lf 96218610196643)) (node (lf 56630687948871) (lf 9371981916323250487348) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227497) (lf 140749300326448) (lf 62129454227497) (lf 62129454227497)) (node (lf 3490125) (lf 891803991993270310) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1187973) (lf 3473791) (lf 891820484667686980) (lf 1187973)) (node (lf 7010555477762724118670) (lf 963872585442574394) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071970524325265550) (lf 125358150811726) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 811059) (lf 8559982881516640485388) (lf 811059) (lf 811059))) (node (node (lf 11879456909) (lf 11677319175) (lf 11879456909) (lf 11879456909)) (node (lf 3825524759) (lf 927843783054671916) (lf 3825524759) (lf 3825524759)) (node (lf 119311441748119) (lf 138553766936676) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544365527102) (lf 7969885230639977381902) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 86871821664394) (lf 15435874309) (lf 86871821664394) (lf 86871821664394)) (node (lf 1040447) (lf 117659421818926) (lf 1040447) (lf 1040447)) (node (lf 1585320401457315920) (lf 124804636737558) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260709) (lf 891795195900248086) (lf 3260709) (lf 3260709))) (node (node (lf 7046766629) (lf 1008918473160097820) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 7896161328929044070458) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811051) (lf 891816086956720188) (lf 811051) (lf 811051)) (node (lf 3211609) (lf 846773493277622320) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 140749300285488) (lf 1204357)) (node (lf 3154468899) (lf 14362001436) (lf 3154468899) (lf 3154468899)) (node (lf 1663051) (lf 139650460008506) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 140752723673156) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624254603) (lf 125353251864604) (lf 140751984640088) (lf 13624254603)) (node (lf 434227) (lf 1135020366399242318) (lf 434227) (lf 434227)) (node (lf 6107619411) (lf 123159530176596) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 855760900383555596) (lf 7852564565) (lf 7852564565))) (node (node (lf 83418980732527781374738436) (lf 13691297868) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665754) (lf 116555749425196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441764505) (lf 1022418279878557708) (lf 119311441764505) (lf 119311441764505)) (node (lf 3260675) (lf 6494001592850987663380) (lf 3260675) (lf 3260675))) (node (node (lf 104464276177038) (lf 123155906297884) (lf 104464276177038) (lf 104464276177038)) (node (lf 466993) (lf 7600977391653600460852) (lf 466993) (lf 466993)) (node (lf 134705812644005) (lf 1022420480512458788) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473719) (lf 747687703466000420) (lf 3473719) (lf 3473719)))) (node (node (node (lf 303109) (lf 3285391) (lf 1044936275599802424) (lf 303109)) (node (lf 90671650296583557193433100) (lf 15435874332) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388872717) (lf 13690945612) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 17181925470) (lf 7449927759) (lf 7449927759))) (node (node (lf 112159850864772) (lf 126454441500774) (lf 112159850864772) (lf 112159850864772)) (node (lf 33538661720085) (lf 139648580960346) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308434414017740820) (lf 1035945569556414550) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783975) (lf 7305586271203111387150) (lf 17114783975) (lf 17114783975))) (node (node (lf 711652314142883974) (lf 14227767303) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094124077) (lf 138546787516460) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825607806998102042) (lf 1022424877082640398) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260685) (lf 8560136008302017871892) (lf 3260685) (lf 3260685))) (node (node (lf 88253503491431971867082756) (lf 139646432804892) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115941660810297348) (lf 9298122882434240004148) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805324288199) (lf 1022418282294476848) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260741) (lf 6936768496512700645414) (lf 3260741) (lf 3260741)))) (node (node (node (lf 598023) (lf 3219847) (lf 140750105477180) (lf 598023)) (node (lf 91277957943850287122137102) (lf 1294380) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523106831) (lf 9371900865823608832078) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992432) (lf 666609716973174796) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1187857) (lf 9060614188) (lf 1187857) (lf 1187857)) (node (lf 6936804533563976614036) (lf 95663551791148) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 16912449626) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14020088513050675347516) (lf 6936804512115580141582) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416393367) (lf 1026943867054456839) (lf 12416393367) (lf 12416393367)) (node (lf 68723570745373) (lf 112161863598126) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825498701903) (lf 1130511268542185492) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277079) (lf 6936768487716607623190) (lf 3277079) (lf 3277079))) (node (node (lf 783718705347707014) (lf 1135006070465789980) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98531217821735768226848774) (lf 139650057355316) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1049465172316979368) (lf 846777891659677752) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3178833) (lf 7010591507102250238000) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1253521) (lf 10603429895) (lf 1044942872669454404) (lf 1253521)) (node (lf 8781505959783715618958) (lf 102265185501242) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412365) (lf 13825343566) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007267) (lf 6789194529629104635916) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 954862082686615559) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544570687526) (lf 102262098051116) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 118211661586583) (lf 1135033558256975974) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358887615) (lf 1153040261392826382) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 837756402512576650) (lf 1144040758115811430) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341871) (lf 1135002771931217966) (lf 8523341871) (lf 8523341871)) (node (lf 827491) (lf 140754333909014) (lf 827491) (lf 827491)) (node (lf 3326247) (lf 1153049058022850582) (lf 3326247) (lf 3326247))) (node (node (lf 11342766245) (lf 963883575726948380) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 9371900854828492554298) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 1022435875286089788) (lf 1941731) (lf 1941731)) (node (lf 3342681) (lf 855780691592855600) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 7969876242132420296752) (lf 548869)) (node (lf 12416524453) (lf 13825064988) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 9371909862027747311674) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 140750105632828) (lf 1958091) (lf 1958091))) (node (node (lf 1646761) (lf 102258473926661) (lf 972886377069412422) (lf 1646761)) (node (lf 7583703087) (lf 963882481047224396) (lf 7583703087) (lf 7583703087)) (node (lf 62127843418185) (lf 9372081009808703979598) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023603) (lf 1153018271025725452) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 1135006071070359604) (lf 14161191059) (lf 14161191059)) (node (lf 466985) (lf 112157702848556) (lf 466985) (lf 466985)) (node (lf 9076770979996205891734) (lf 17046683760) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1148555360443678910) (lf 6125012668180596998164) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 33537051025429) (lf 16912523388) (lf 33537051025429) (lf 33537051025429)) (node (lf 105015844126878) (lf 9298194936729743179822) (lf 105015844126878) (lf 105015844126878)) (node (lf 1892579) (lf 1022424877887946778) (lf 1892579) (lf 1892579)) (node (lf 3522861) (lf 6936804518712649908250) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335431) (lf 3408231) (lf 7969840217733447778360) (lf 1335431)) (node (lf 11745452171) (lf 737308) (lf 11745452171) (lf 11745452171)) (node (lf 5302214667) (lf 927853680941187148) (lf 5302214667) (lf 5302214667)) (node (lf 8389500973) (lf 1044959921408114758) (lf 8389500973) (lf 8389500973))) (node (node (lf 7453250302387237781643) (lf 1089564) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550840499) (lf 14228373588) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 1144030862041284692) (lf 14295916691) (lf 14295916691)) (node (lf 16980549813) (lf 1153030365653811212) (lf 16980549813) (lf 16980549813))) (node (node (lf 117110136316053) (lf 1035941173053407310) (lf 117110136316053) (lf 117110136316053)) (node (lf 105016045559963) (lf 14362001452) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008925627905638600) (lf 124803965648908) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3547567) (lf 7231916391796985692180) (lf 3547567) (lf 3547567))) (node (node (lf 1297089471120080912) (lf 139648580960284) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 13624713411) (lf 9371864822732938641460) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229092) (lf 140752723410980) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473723) (lf 792723699739787300) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1613957) (lf 3482023) (lf 855787289602146364) (lf 1613957)) (node (lf 90673421238059478307602444) (lf 16912449564) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124496039062568972) (lf 126457528238156) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718439) (lf 639588118269378572) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961593105863934074886) (lf 138549069316101) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 101716973740181) (lf 15436333158) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916693) (lf 138552827412566) (lf 14295916693) (lf 14295916693)) (node (lf 1040507) (lf 1153011674090078222) (lf 1040507) (lf 1040507))) (node (node (lf 1253401) (lf 14362386518) (lf 1253401) (lf 1253401)) (node (lf 68723570860077) (lf 7896017207143898185774) (lf 68723570860077) (lf 68723570860077)) (node (lf 138553499222220) (lf 1044959917650018318) (lf 138553499222220) (lf 138553499222220)) (node (lf 3260687) (lf 891794096388620308) (lf 3260687) (lf 3260687))) (node (node (lf 1026913085091496068) (lf 1008901980485435420) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7822338331541218279556) (lf 1135006070466101300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266394278) (lf 855780692867924016) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227975) (lf 1153018272770555942) (lf 3227975) (lf 3227975)))) (node (node (node (lf 598041) (lf 3473789) (lf 882809986878046270) (lf 598041)) (node (lf 97318524477583) (lf 11678236718) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364581849158054887438) (lf 9371909873022863589454) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 958563) (lf 1153003977374351372) (lf 958563) (lf 958563))) (node (node (lf 3288473613) (lf 927837189676056622) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424645268) (lf 927840484519739436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641470487) (lf 15033303136) (lf 52232641470487) (lf 52232641470487)) (node (lf 16980549821) (lf 7231979438893234110478) (lf 16980549821) (lf 16980549821))) (node (node (lf 1269787) (lf 1144037459580928096) (lf 1269787) (lf 1269787)) (node (lf 16912982202) (lf 9298086850338686091310) (lf 16912982202) (lf 16912982202)) (node (lf 12913288357932669026382) (lf 1044959918052671508) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3178785) (lf 8560117995003019984918) (lf 3178785) (lf 3178785))) (node (node (lf 1384489) (lf 102260621656092) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 112162668904506) (lf 118211393151171) (lf 118211393151171)) (node (lf 893027) (lf 124806918438968) (lf 893027) (lf 893027)) (node (lf 3375445) (lf 8560118009296671146032) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 155659) (lf 3277151) (lf 891809489551409200) (lf 155659)) (node (lf 15637881001) (lf 1035944469373550620) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 123157785346106) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 1022424880303865918) (lf 2056395) (lf 2056395))) (node (node (lf 1812045835) (lf 113254932381703) (lf 972886377472131142) (lf 1812045835)) (node (lf 97318457376912) (lf 13691502668) (lf 97318457376912) (lf 97318457376912)) (node (lf 62128917192721) (lf 9298122900026426048596) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859763) (lf 1153022669072302092) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 1008908580038639674) (lf 12013756563) (lf 12013756563)) (node (lf 12416614568) (lf 963883575726948396) (lf 12416614568) (lf 12416614568)) (node (lf 53332287348821) (lf 124807724097604) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304291885280) (lf 7010456383720266088468) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 87421577519247) (lf 10603560988) (lf 87421577519247) (lf 87421577519247)) (node (lf 516157) (lf 138550143057966) (lf 516157) (lf 516157)) (node (lf 64328477483045) (lf 124804905287706) (lf 64328477483045) (lf 64328477483045)) (node (lf 3457327) (lf 846761397710192666) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597579) (lf 3260777) (lf 855785089639366712) (lf 1597579)) (node (lf 33538124898341) (lf 123152819290140) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980235) (lf 116561923440716) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 17180680272) (lf 16980484301) (lf 16980484301))) (node (node (lf 42334217805837) (lf 139646903238684) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824083) (lf 117658348290134) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 117655261102166) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1153049057351761932) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 13825064967) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227824150620029098) (lf 139646433181740) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008925627905540248) (lf 140746884407308) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3227913) (lf 6936804515414115024916) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 113254932512796) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 927840486801653812) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1022420480646676518) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 8560118002699601379364) (lf 3375425) (lf 3375425)))) (node (node (node (lf 581639) (lf 3391859) (lf 1153029269363392572) (lf 581639)) (node (lf 26941189316623) (lf 102265185058860) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480325) (lf 138552156323916) (lf 15906480325) (lf 15906480325)) (node (lf 17114718383) (lf 6124985642184786214924) (lf 17114718383) (lf 17114718383))) (node (node (lf 113811198697611) (lf 139648581034110) (lf 113811198697611) (lf 113811198697611)) (node (lf 103916265447589) (lf 139648580960368) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771141) (lf 15301640282) (lf 134704738771141) (lf 134704738771141)) (node (lf 2089211) (lf 7969741115451901263886) (lf 2089211) (lf 2089211))) (node (node (lf 204821) (lf 9060614234) (lf 204821) (lf 204821)) (node (lf 8389107765) (lf 9297969756748374245422) (lf 8389107765) (lf 8389107765)) (node (lf 16913170636) (lf 1022407285298987028) (lf 16913170636) (lf 16913170636)) (node (lf 3227925) (lf 140747421237268) (lf 3227925) (lf 3227925))) (node (node (lf 3154452519) (lf 837768490630152220) (lf 3154452519) (lf 3154452519)) (node (lf 8412670172896167501956) (lf 125356405981236) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454243913) (lf 124806381568048) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375437) (lf 846767995719483430) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1253511) (lf 3383707) (lf 140750239694910) (lf 1253511)) (node (lf 105015105904807) (lf 918836589168787514) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405532684431) (lf 1144027563506221134) (lf 131405532684431) (lf 131405532684431)) (node (lf 974931) (lf 6936669403027247153164) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 95666438012974) (lf 5436219409) (lf 5436219409)) (node (lf 4228325415) (lf 1135006070465789996) (lf 4228325415) (lf 4228325415)) (node (lf 103367511432038939215151126) (lf 9371981942711529554020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902529118) (lf 882783597659455502) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 102815008776339) (lf 15301640199) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341807) (lf 9298113871936450363438) (lf 4228341807) (lf 4228341807)) (node (lf 6510338137) (lf 846759199962005526) (lf 6510338137) (lf 6510338137)) (node (lf 3326241) (lf 846759199626461206) (lf 3326241) (lf 3326241))) (node (node (lf 7046766631) (lf 927853678659469340) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 927843783860142138) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909387) (lf 855787289937690684) (lf 909387) (lf 909387)) (node (lf 3424599) (lf 7305757426680649449520) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 140749300170800) (lf 548899)) (node (lf 3020251171) (lf 117653784674332) (lf 3020251171) (lf 3020251171)) (node (lf 15638012101) (lf 12483166266) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 1022435875822960708) (lf 7584194661) (lf 7584194661))) (node (node (lf 9597722763) (lf 116557292929052) (lf 140751984590928) (lf 9597722763)) (node (lf 97318457376912) (lf 113260301598798) (lf 97318457376912) (lf 97318457376912)) (node (lf 1728595) (lf 14227816532) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 846753702068322316) (lf 8389566565) (lf 8389566565))) (node (node (lf 46731190542357) (lf 12483354682) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716906541208) (lf 1135020364117164076) (lf 101716906541208) (lf 101716906541208)) (node (lf 12691792317210304249880) (lf 1022401787203895308) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3162371) (lf 6493992585651732906004) (lf 3162371) (lf 3162371))) (node (node (lf 87421510402190) (lf 113260301500444) (lf 87421510402190) (lf 87421510402190)) (node (lf 4094107697) (lf 102266661453876) (lf 4094107697) (lf 4094107697)) (node (lf 107598678076771388835266596) (lf 1022413883442593828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424565) (lf 140747823775770) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3391851) (lf 891813887597920312) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 1035953265466703900) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 117661435084876) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 1044959922616074328) (lf 7584211023) (lf 7584211023))) (node (node (lf 79174300680324) (lf 117658348478550) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538930286629) (lf 10604118106) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327403610133) (lf 123159664394326) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986798679) (lf 1153002877996924942) (lf 7986798679) (lf 7986798679))) (node (node (lf 118207768879251) (lf 1144027564110495822) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224227823600260169882) (lf 15435874348) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696389844703002650) (lf 1022408384407977998) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178765) (lf 846758099175309332) (lf 3178765) (lf 3178765))) (node (node (lf 12013887651) (lf 7516553244) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 116560312827956) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563297027211302) (lf 91266109538342) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178821) (lf 140748494864420) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1630343) (lf 3252619) (lf 972880879511273532) (lf 1630343)) (node (lf 91276186993368266130636814) (lf 117658348077100) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1695823) (lf 954876378217087054) (lf 1695823) (lf 1695823)) (node (lf 62129722695761) (lf 7010429357724455305228) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7600842263877932630150) (lf 113258757996588) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702591025301) (lf 927837185984806956) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295802005) (lf 917594) (lf 14295802005) (lf 14295802005)) (node (lf 14020088513050675347516) (lf 792711605111881742) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 729113) (lf 1106010) (lf 729113) (lf 729113)) (node (lf 33538661785629) (lf 102266258800686) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825498701915) (lf 846758100450377748) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 6789149499130388987926) (lf 3162391) (lf 3162391))) (node (node (lf 127004935774371) (lf 1035926877187244060) (lf 127004935774371) (lf 127004935774371)) (node (lf 98530627489893313900199942) (lf 12080513076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282128667113555558440) (lf 140752723509296) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3539277) (lf 140748629196838) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1253509) (lf 3506559) (lf 8560181070686570725444) (lf 1253509)) (node (lf 8781505959783715651750) (lf 102265185321018) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130855776895118) (lf 9371972923417646891086) (lf 130855776895118) (lf 130855776895118)) (node (lf 679987) (lf 1153006176397639692) (lf 679987) (lf 679987))) (node (node (lf 96766755192972) (lf 1135002771930857477) (lf 96766755192972) (lf 96766755192972)) (node (lf 7986421799) (lf 954865381221548076) (lf 7986421799) (lf 7986421799)) (node (lf 135804250415303) (lf 139653278580836) (lf 135804250415303) (lf 135804250415303)) (node (lf 115457101795695841518534718) (lf 1153030365788028942) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 102265185853586) (lf 15436128358) (lf 102265185853586) (lf 102265185853586)) (node (lf 8523341871) (lf 9298122879135705120814) (lf 8523341871) (lf 8523341871)) (node (lf 17248821465) (lf 1022435872735952918) (lf 17248821465) (lf 17248821465)) (node (lf 3309861) (lf 82469680971798) (lf 3309861) (lf 3309861))) (node (node (lf 3825606697) (lf 13690830876) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 954865381624414266) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 103360737443900) (lf 614443) (lf 614443)) (node (lf 3227993) (lf 8560136023695180660784) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1153049059767681072) (lf 1335429)) (node (lf 3959808043) (lf 1135024762163740700) (lf 3959808043) (lf 3959808043)) (node (lf 5302231115) (lf 9372080998813587701818) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 140754334285892) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403045515) (lf 125353386082332) (lf 140753058463838) (lf 10403045515)) (node (lf 3959857203) (lf 1144027565653999694) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 125358553464916) (lf 6107586627) (lf 6107586627)) (node (lf 7852564533) (lf 855760901323079692) (lf 7852564533) (lf 7852564533))) (node (node (lf 83418980840614172431630340) (lf 13690830855) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550600218) (lf 14227767340) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622509769) (lf 846753702403866636) (lf 123709622509769) (lf 123709622509769)) (node (lf 3416479) (lf 6789149498030877360148) (lf 3416479) (lf 3416479))) (node (node (lf 237593) (lf 126454441230364) (lf 237593) (lf 237593)) (node (lf 1441185969646010416) (lf 7896125296833490157620) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 128108474179749) (lf 1022424878559035428) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522871) (lf 8560036937906308562980) (lf 3522871) (lf 3522871)))) (node (node (node (lf 565253) (lf 3375473) (lf 140749837156408) (lf 565253)) (node (lf 90673421238059478307651620) (lf 1144040757645852700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162573) (lf 1144026463994593356) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927727) (lf 140753059471464) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 10604290160) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 15033679968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564368595) (lf 126458199326806) (lf 14564368595) (lf 14564368595)) (node (lf 17114783959) (lf 675618015739559950) (lf 17114783959) (lf 17114783959))) (node (node (lf 7895918115861830975622) (lf 1008923973335646294) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094124061) (lf 139646433361964) (lf 4094124061) (lf 4094124061)) (node (lf 15101239501) (lf 78071970005006) (lf 15101239501) (lf 15101239501)) (node (lf 3326221) (lf 1153024868632461332) (lf 3326221) (lf 3326221))) (node (node (lf 88255274414891845003001860) (lf 918829986595848220) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904068) (lf 9371909858729212428340) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805324288167) (lf 846773493613166640) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293509) (lf 7010555472807673069606) (lf 3293509) (lf 3293509)))) (node (node (node (lf 204817) (lf 3375485) (lf 972880879913992252) (lf 204817)) (node (lf 91277957943849737030778894) (lf 138549069316140) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232238784527) (lf 963883575995449422) (lf 52232238784527) (lf 52232238784527)) (node (lf 111225344864161882050265136) (lf 8559955859918876213260) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1140973581) (lf 360453) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759972) (lf 11677319212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 17046683738) (lf 1761367) (lf 1761367)) (node (lf 17249050869) (lf 828740402130911246) (lf 17249050869) (lf 17249050869))) (node (node (lf 14563877015) (lf 15033171973) (lf 14563877015) (lf 14563877015)) (node (lf 139100906021045) (lf 7896134300734210031662) (lf 139100906021045) (lf 139100906021045)) (node (lf 52232909938767) (lf 1022425976996937748) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326231) (lf 7010555464011580047382) (lf 3326231) (lf 3326231))) (node (node (lf 8486285992611741450374) (lf 1144013269854748700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113812943986883) (lf 9372080995515052818484) (lf 113812943986883) (lf 113812943986883)) (node (lf 1049465172316979368) (lf 1022420481854636088) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211601) (lf 7231952435987167510576) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1384593) (lf 10604306460) (lf 140750642348100) (lf 1384593)) (node (lf 8781505959233624260750) (lf 12483543098) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 1135020364117442638) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007251) (lf 6936768482219049484300) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 98964972896308) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544167936022) (lf 12482723884) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 135804116066455) (lf 138553901154406) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061709118619886) (lf 140747018584078) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1946378261) (lf 1144040758250029158) (lf 1946378261) (lf 1946378261)) (node (lf 105015911243935) (lf 1144009971320176686) (lf 105015911243935) (lf 105015911243935)) (node (lf 843875) (lf 1022413882771505178) (lf 843875) (lf 843875)) (node (lf 3375405) (lf 6789194537325686030362) (lf 3375405) (lf 3375405))) (node (node (lf 11879653543) (lf 113255738097692) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 963872580879171642) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 103360737558588) (lf 2056429) (lf 2056429)) (node (lf 3359067) (lf 7969849220534656024624) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90119) (lf 3539291) (lf 8560172052492199690288) (lf 90119)) (node (lf 15637749925) (lf 1144027563506122780) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 1026922976333479994) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 140752723607612) (lf 1958059) (lf 1958059))) (node (node (lf 7379454317793767374980) (lf 102263507337244) (lf 108857960038470) (lf 7379454317793767374980)) (node (lf 7583703085) (lf 112160789971020) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192781) (lf 963886874530332756) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056419) (lf 6936804511016068513804) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 927843786880041018) (lf 10403111059) (lf 10403111059)) (node (lf 466969) (lf 13690830892) (lf 466969) (lf 466969)) (node (lf 1108004270018969750) (lf 1144052852273938544) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304359002337) (lf 6493947549655459119124) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1946329101) (lf 17046683653) (lf 1946329101) (lf 1946329101)) (node (lf 139650796044462) (lf 11677859886) (lf 139650796044462) (lf 139650796044462)) (node (lf 1859779) (lf 1022425977399590938) (lf 1859779) (lf 1859779)) (node (lf 3359023) (lf 7010591495007622332442) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597575) (lf 3424615) (lf 846777891324133432) (lf 1597575)) (node (lf 12550758563) (lf 138546787336220) (lf 12550758563) (lf 12550758563)) (node (lf 6107521035) (lf 113263388508236) (lf 6107521035) (lf 6107521035)) (node (lf 7315497005) (lf 124809065988176) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 229383) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 1144030864188883028) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 138552693194836) (lf 14430134467) (lf 14430134467)) (node (lf 16443547861) (lf 1044912086343876620) (lf 16443547861) (lf 16443547861))) (node (node (lf 810731505810817156) (lf 113258624057422) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399648923) (lf 1144031961552699436) (lf 103916399648923) (lf 103916399648923)) (node (lf 8265118743802991411352) (lf 1022435872064864268) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3383707) (lf 792714903646765076) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 98959536521244) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 7896134304032744914996) (lf 13624729795) (lf 13624729795)) (node (lf 8707908163813707907236) (lf 1022413883576811558) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3506491) (lf 8560081973902582349860) (lf 3506491) (lf 3506491)))) (node (node (node (lf 122887) (lf 3506545) (lf 1153025970828460092) (lf 122887)) (node (lf 1433647) (lf 17046683676) (lf 1433647) (lf 1433647)) (node (lf 12249124497688531337228) (lf 13691125836) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040911055) (lf 639588119208902668) (lf 16040911055) (lf 16040911055))) (node (node (lf 113810124972175) (lf 138549069389948) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915996995749) (lf 1135033560538775654) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564368581) (lf 139652339056726) (lf 14564368581) (lf 14564368581)) (node (lf 1007707) (lf 6494001589552452780046) (lf 1007707) (lf 1007707))) (node (node (lf 1677910037) (lf 14362001415) (lf 1677910037) (lf 1677910037)) (node (lf 68723570860061) (lf 810743596478529582) (lf 68723570860061) (lf 68723570860061)) (node (lf 15034122444) (lf 140752723230734) (lf 15034122444) (lf 15034122444)) (node (lf 3326223) (lf 1153030366190682132) (lf 3326223) (lf 3326223))) (node (node (lf 8412526037914533249156) (lf 1035923578652311580) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 1144013269855060020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 1022421580829409328) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 7010591501604692099110) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598057) (lf 3506557) (lf 891817186132803646) (lf 598057)) (node (lf 105015240155279) (lf 1135002774213197870) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465358) (lf 113257214591054) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958547) (lf 6125012663782550487052) (lf 958547) (lf 958547))) (node (node (lf 5435957261) (lf 927837189810274350) (lf 5435957261) (lf 5435957261)) (node (lf 4228325427) (lf 98962086723628) (lf 4228325427) (lf 4228325427)) (node (lf 52232641372183) (lf 138553498501216) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980484285) (lf 855762000834707470) (lf 16980484285) (lf 16980484285))) (node (node (lf 50031738724379) (lf 125353251962980) (lf 50031738724379) (lf 50031738724379)) (node (lf 16912982196) (lf 954858784554647598) (lf 16912982196) (lf 16912982196)) (node (lf 12913288357932668993614) (lf 140752723279892) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3211553) (lf 1153022669743390742) (lf 3211553) (lf 3211553))) (node (node (lf 2751782949) (lf 12482723868) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 9371864826031473524794) (lf 127007486173379) (lf 127007486173379)) (node (lf 893003) (lf 1022435875017654328) (lf 893003) (lf 893003)) (node (lf 3424597) (lf 1153022671488221232) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 8560181059691454447664) (lf 548875)) (node (lf 8560118009301034123428) (lf 116555749425180) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270279) (lf 125356808634426) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 1044959920871243838) (lf 1663147) (lf 1663147))) (node (node (lf 5033271307) (lf 113258757996572) (lf 140750776680518) (lf 5033271307)) (node (lf 11879694504) (lf 1144026466142371916) (lf 11879694504) (lf 11879694504)) (node (lf 101553310987325458780586000) (lf 9371909876321398472788) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 7010609501709550452748) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 102263507779642) (lf 14161240211) (lf 14161240211)) (node (lf 12416614552) (lf 113255738097708) (lf 12416614552) (lf 12416614552)) (node (lf 103971162662587912732344344) (lf 127558583541864) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304291885280) (lf 693635711844433940) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 105014032031895) (lf 98966650126364) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228325425) (lf 139649654702126) (lf 4228325425) (lf 4228325425)) (node (lf 57731139018789) (lf 1044959918455324698) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522863) (lf 1153024869035114522) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1335443) (lf 3309929) (lf 7969849224932702535736) (lf 1335443)) (node (lf 24741897609229) (lf 15033171996) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198019) (lf 9298113888429124780108) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 17181728848) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 112160790339660) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837768498751226002) (lf 14362591318) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48933972369429) (lf 14362034262) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800679) (lf 6936642382528994508814) (lf 8523800679) (lf 8523800679))) (node (node (lf 954862087250813060) (lf 13825531982) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9224227824150620029082) (lf 15033172012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008925627771322520) (lf 140752723214348) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3260681) (lf 7010591491709087449108) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 116553870049308) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 113261777895476) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1022421580158320678) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408193) (lf 1153022670682914852) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1171591) (lf 3424627) (lf 7969885255928744820796) (lf 1171591)) (node (lf 34637904994319) (lf 112160789856300) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758931085) (lf 139651667968076) (lf 13758931085) (lf 13758931085)) (node (lf 16040714415) (lf 6493920523659648335884) (lf 16040714415) (lf 16040714415))) (node (node (lf 113811198828687) (lf 95666437472300) (lf 113811198828687) (lf 113811198828687)) (node (lf 103916265447573) (lf 16912728188) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307415701) (lf 1144039658134208602) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056379) (lf 1153012773601722382) (lf 2056379) (lf 2056379))) (node (node (lf 3825410069) (lf 737285) (lf 3825410069) (lf 3825410069)) (node (lf 4094009373) (lf 7896044228741662457902) (lf 4094009373) (lf 4094009373)) (node (lf 138553499222220) (lf 1022408384810631188) (lf 138553499222220) (lf 138553499222220)) (node (lf 3277077) (lf 1153049057888632852) (lf 3277077) (lf 3277077))) (node (node (lf 6912598055) (lf 954862082686615580) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 9371972909123995729972) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 96763667791920) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440973) (lf 1153024869840420902) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1384583) (lf 3408255) (lf 140750239809598) (lf 1384583)) (node (lf 105015105872015) (lf 927843788423544890) (lf 105015105872015) (lf 105015105872015)) (node (lf 130855776895174) (lf 123159127523406) (lf 130855776895174) (lf 130855776895174)) (node (lf 974899) (lf 7010456379322219577356) (lf 974899) (lf 974899))) (node (node (lf 9731956877) (lf 95666572230702) (lf 9731956877) (lf 9731956877)) (node (lf 4228325399) (lf 1144013269854748716) (lf 4228325399) (lf 4228325399)) (node (lf 103367511432038389123694614) (lf 15301738596) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902529086) (lf 882783598598979598) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 102815008776331) (lf 1135032459349426276) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341883) (lf 963865983809404974) (lf 8523341883) (lf 8523341883)) (node (lf 6510338129) (lf 1022424877619511318) (lf 6510338129) (lf 6510338129)) (node (lf 3195173) (lf 1153024868766679062) (lf 3195173) (lf 3195173))) (node (node (lf 3288670245) (lf 963882476215304220) (lf 3288670245) (lf 3288670245)) (node (lf 8486430125394151096454) (lf 927843785336537146) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909355) (lf 882808887701962812) (lf 909355) (lf 909355)) (node (lf 3490135) (lf 846773492338098224) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 972874282844225584) (lf 77978150488493595035746308)) (node (lf 3959791659) (lf 1008923970718318620) (lf 3959791659) (lf 3959791659)) (node (lf 15638143177) (lf 1144016568390123578) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 124807723860036) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403029131) (lf 6040027143) (lf 17180639312) (lf 10403029131)) (node (lf 11879645328) (lf 1008919576832639054) (lf 11879645328) (lf 11879645328)) (node (lf 5839167571) (lf 1135023662652145748) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 8560136003903971360780) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801187861) (lf 1135009369605242938) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 1144027563506122796) (lf 1531963) (lf 1531963)) (node (lf 123709622509781) (lf 1022407284762116108) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195139) (lf 6936714443421567451156) (lf 3195139) (lf 3195139))) (node (node (lf 104464276209814) (lf 117658348077084) (lf 104464276209814) (lf 104464276209814)) (node (lf 499769) (lf 9297996781644673400884) (lf 499769) (lf 499769)) (node (lf 130307766132933) (lf 1022418281489170468) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359031) (lf 140747823890458) (lf 3359031) (lf 3359031)))) (node (node (node (lf 106501) (lf 3457387) (lf 101161378644024) (lf 106501)) (node (lf 33538124849165) (lf 15301640220) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921869) (lf 9298122895628379537484) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 127558583386206) (lf 7584210991) (lf 7584210991))) (node (node (lf 918813498284261508) (lf 10604306522) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538930286613) (lf 1294426) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063486623812) (lf 125358687682646) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 974951) (lf 6124994650483552600078) (lf 974951) (lf 974951))) (node (node (lf 118208171548823) (lf 14227767301) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548349) (lf 1144040757645852716) (lf 1548349) (lf 1548349)) (node (lf 12765696389844702937114) (lf 846754801915494414) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195149) (lf 7969840197942238478356) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 360476) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 963869283820683316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777095) (lf 124805710479398) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195205) (lf 140748494979108) (lf 3195205) (lf 3195205)))) (node (node (node (lf 204807) (lf 3449251) (lf 103360401899580) (lf 204807)) (node (lf 91277957943850287122169894) (lf 10603937836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523139599) (lf 116562057658446) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129454063665) (lf 7231790286609372577804) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7600842271574581174406) (lf 117656804573228) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103915996881045) (lf 954858784151683116) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443416725) (lf 138546787516506) (lf 16443416725) (lf 16443416725)) (node (lf 1711436586065756220) (lf 792711606051405838) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 5973155865) (lf 139646433181701) (lf 5973155865) (lf 5973155865)) (node (lf 68723570810925) (lf 9371783754641110941742) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690001999) (lf 1022420479438716948) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211543) (lf 7305658333195195957270) (lf 3211543) (lf 3211543))) (node (node (lf 127005338443943) (lf 98963563118620) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217785703672605851654) (lf 1144013269855240244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542600) (lf 140749300523056) (lf 128108541542600) (lf 128108541542600)) (node (lf 3440975) (lf 1153049059096592422) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1384581) (lf 3539327) (lf 1153030369411907652) (lf 1384581)) (node (lf 8781442908838841073806) (lf 1026922980225876026) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130855776862350) (lf 1035941171509903438) (lf 130855776862350) (lf 130855776862350)) (node (lf 111830139851395718072385586) (lf 7231862344203410636812) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 1135002772535476270) (lf 1204243) (lf 1204243)) (node (lf 4228276263) (lf 963872580610506796) (lf 4228276263) (lf 4228276263)) (node (lf 119311441649815) (lf 9372081021903331885156) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358953199) (lf 140747018469390) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 102265185853578) (lf 15435874311) (lf 102265185853578) (lf 102265185853578)) (node (lf 4228341807) (lf 95665028546606) (lf 4228341807) (lf 4228341807)) (node (lf 17181712600) (lf 124804636852246) (lf 17181712600) (lf 17181712600)) (node (lf 3326245) (lf 140747555340310) (lf 3326245) (lf 3326245))) (node (node (lf 7046832169) (lf 1144026463994478620) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 954865383100809274) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 124807186874428) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3277145) (lf 1153024870511509552) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 7010609525898806263864) (lf 1597573)) (node (lf 3154468875) (lf 1144031961552699420) (lf 3154468875) (lf 3154468875)) (node (lf 6107537483) (lf 7822347340931912024140) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 124807857963078) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476787339) (lf 126452763508764) (lf 11476787339) (lf 11476787339)) (node (lf 483379) (lf 963886879093735508) (lf 483379) (lf 483379)) (node (lf 6107586579) (lf 1035944470044786772) (lf 6107586579) (lf 6107586579)) (node (lf 7852433461) (lf 1153025967607234572) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840616371656237060) (lf 1135019265209892940) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 94905178115550791936065562) (lf 1144030862041055276) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622509721) (lf 1022420478901846028) (lf 123709622509721) (lf 123709622509721)) (node (lf 3449251) (lf 6789194534027151147028) (lf 3449251) (lf 3449251))) (node (node (lf 237585) (lf 10604118044) (lf 237585) (lf 237585)) (node (lf 1597507) (lf 8265060178308352278580) (lf 1597507) (lf 1597507)) (node (lf 130307497435301) (lf 90166597910564) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359035) (lf 6789194542823244169252) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155205) (lf 3408241) (lf 1153049060304551992) (lf 1155205)) (node (lf 90673421184014633310388236) (lf 917532) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124497688531386436) (lf 123158993305676) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735119) (lf 140754334580840) (lf 8523735119) (lf 8523735119))) (node (node (lf 9961448974183116652550) (lf 10604306544) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337364) (lf 1144037461258649696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530437) (lf 14362214486) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781975) (lf 1153003977508569102) (lf 16577781975) (lf 16577781975))) (node (node (lf 963853893275631750) (lf 1035945571099918422) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107771) (lf 16912449580) (lf 8389107771) (lf 8389107771)) (node (lf 16980386005) (lf 124804099866638) (lf 16980386005) (lf 16980386005)) (node (lf 3162383) (lf 855765298430066708) (lf 3162383) (lf 3162383))) (node (node (lf 125906229436579) (lf 927837185984806940) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 1035926877187555380) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 1022420481317765168) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342661) (lf 792724799251415078) (lf 3342661) (lf 3342661)))) (node (node (node (lf 335889) (lf 3391869) (lf 1153040264479834172) (lf 335889)) (node (lf 105015240155307) (lf 139648580960300) (lf 105015240155307) (lf 105015240155307)) (node (lf 43435743043599) (lf 963883577471844430) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577312605488510795824) (lf 1153002877862707212) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 139279) (lf 1089580) (lf 139279) (lf 139279)) (node (lf 9002857885867424759956) (lf 1144009971319816236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775721031) (lf 1144052852273938522) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249050861) (lf 1153022669206519822) (lf 17249050861) (lf 17249050861))) (node (node (lf 12416393365) (lf 15033475168) (lf 12416393365) (lf 12416393365)) (node (lf 12685099188) (lf 927837186790375470) (lf 12685099188) (lf 12685099188)) (node (lf 69825364451415) (lf 124804502519828) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 7231916392896497319958) (lf 3162395) (lf 3162395))) (node (node (lf 1035920284480454790) (lf 918836583665713180) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 118211393167559) (lf 7896125300132025040954) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108541313192) (lf 1022421581366280248) (lf 128108541313192) (lf 128108541313192)) (node (lf 3244369) (lf 828759093828583472) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646737) (lf 8925839388) (lf 8560262135479863541828) (lf 1646737)) (node (lf 1450033) (lf 1135009371282964538) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 1144027563506401358) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007219) (lf 7010555458514021908492) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 12080685108) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 1144016568389681196) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068102) (lf 139653412798566) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445881521099734106302) (lf 1153049057485979662) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1946378253) (lf 138547391594608) (lf 1946378253) (lf 1946378253)) (node (lf 140200551866543) (lf 123156980039726) (lf 140200551866543) (lf 140200551866543)) (node (lf 811075) (lf 1022418280818081818) (lf 811075) (lf 811075)) (node (lf 3391789) (lf 6936768489915630878746) (lf 3391789) (lf 3391789))) (node (node (lf 12416524455) (lf 1008919572671741980) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 963872582355566650) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 124807186989116) (lf 1941707) (lf 1941707)) (node (lf 3391835) (lf 855780692532379696) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p32828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16d62da91670ddd4646218842f0069463e2af8bc2a31b1b14369911f23131b1435786390ddd209e10585dc8e3f1acc32086c50dde21c438f88272312462e3238bd517a20a140e79140a3131e3423b83cf07d62f448c2c57d0b691e360e581cf230a2f42390ca6906d20df45a586410d6607545d786c50dde21cc390878d1786157c5dc8aeb04260a0412b81cb039e2f448c3c5850c8e46161f586bf0b8d460e5da853d174546061bf86fea26f1824042820103f644da8bfc5850b1207728bed0b10dd945ee39388330bed20d62fb8257106a21843c447238e4620128bcc85d0da545de31191758ac21b148b986d310ba1c9c3fe886b219545ce2b084230c7e1b1433186670dda4354299517190c21ffa216c42d085600d28b7c6ed21ab43543ff516d806205ca1d5c0a30756043c01a516b850e196a8b4c5cb0b65459e8a28870a2cb19b437651638b0e162401a51618d62158c376515f90ca1f4642287d0a2bb1acc376515b8c3611f420e80ad0885456631991578d8a1acc37751558cb6454e42f8861107d4546852883ca29f14fc388514d8c66452636286eea26f17fc214842f0b4a169c35383c4a25b0a1c32f5125a26e1bba3d0c5830d4218a42d2478f8d8a0dcc37741d7819e088c1be827883a71e3c5ed914903a60dec5a541d3a25a1e3c5ed86b303a62f640fd82010c5e072c0eb864f17a22ebc5ea81d5224a1bb438e887110be1c7c41387a0a293074c5ec91490c4a2baa88fd11f10d545262fc8603225a08040fd81d317b245243c78bdb0d661b0c31786ef10d61c9c42e86d522972bac1ad89d8a2931a4c34a85a517991e8630b86c30c5e180c2fc857d0b66172c5e685a50d261b4a3c7c1d317b244b40fe808500fa18bc0e589030c9619343228baf17aa2d2c5e8861703c600ac01980d507de0dc43c78b950f4244f61c08a688f432f543268b4b0c962ebc1428ed31ff211847ff478f8d6e1b0c10e829f04ba0c6422fc34515d509762be87a10f4a1c743908789104a20dc12e85b508be17da392c7250f1d074e48181d3227a2f6c326864503c544f68a486b306e6074c481913d03c607543278baea2931acc1b98647227a450e0ea8baea27b1b1489681fb040244ac5e6857b0c5e072c37a887110e61c7c39088270f1a44f45a581d717a22f548a185b2a27b44f45ea41d383a62f528a3c39505f507562b08bc283a744b40e98b4b06e207545e886b703f608048958bcd0af618bc0e59143227a16cc3c5c78b228b215c413513d8c5e072c89e5139843a095a897c2130506095a896c1cb225a06b45e1913916960764327864d175e2f6c2118561225d450e2e485cb22562f32897cbd517a2449438e87ff0d5e15f431786ed215a21c45da871f104e16cc2e58bcd0d4e44ba89cc903048e44e45ed864503c10c3e18785f6a27f0f4c2da5139848e2f0c48191390ac244fa8a0c57d0c5e1814377887110e61c7c39088270f1a16d412d83cf017a11c289fcbaf0c8e078289ccbc30d6644e289ed13b04ae084c575513b85062baa89cc6c70c5e072c575821317aa0a141bd86f5226f446c12b51358bee200c4228836a2671b1c29986670dad44c614f83188643087414f8320a25f180c2fc912ea257180c2fc912a8ddb1b14376512f8b4a42dc2d5512d92064462892c6af0d8a18bc892512b8d421692894c5330886449e3fe886d0f99449643786eca24708741428256a2431ff488fc86d10b94476422878ca2371e344228872a233076c32481de8e5f20ec397511787460fba172c04303f606b40e342db85b619fc172511580a607f413181daa2271d2c888c85b0ecd443e08281030d214436152832ca2171a1434784fea21301040af8086a20f16fc20890eaa20b1aa416f5103835a0712880c2df05b61aa410385dca1ff0b7c3558599079143f602a83a708520fb287dc5830b0e0f1a87cc163082e43d287bc64708521842875c05321d543d602981ff010d43ce0808126a1e30e143268388a1df04040af8126a1db01fc03e806b21d7077c01983f0a1d301542088086a1cf161436686bb0d21439608082d1024d438e1928170816b00fc05a476f90b61dba86fc05321bd43860fd8053035a077a86fc1df003a021a000c00f000e000403483d50e521f0642c87c0a1bb0c7c33a853886ab06e41aa8242a1b71b2c31486a10dd11b6e86d86db10ba1c9c3cf884b063217cc33b50db8bca17a433b83190f47213c42b87a28f0303fc0964243876a1a6c056857b0b2a207c38f87810f9e090c2fa8444a1b3125c28684eaa1af21b43cf50d58e3a21ba869c66f0ddd090e3138242a1a30a9417150cf8ffa12641da87270fca12da866c19704ce06522d1c5830b45432e362863f08461bb43368532a193045c78b47b18e4a1ec2863c6d90bd20c62862c3bf0069430e2c183c30b55430634c862506ae1b5285fc6c50d661bc285cc31b0cd242e285ec86f217721843d04243815a090a14ec29d063142e618e85e90da942de20a85dea16b1b143fe87ff0e4e1c7442e886f0da6178c37647db8e7e21643ed50b38d8a190410986ef216317dc437830f90c220d2186c30f01020c32857c29f063d42b636390ab893214ca854c2810c820dd41ce86ef214f1eb4852c86d10d5428e1d383f4a143155c20e83d308c5427e03d8081052d176610e821715b9175e2eb80850bb1) (ReplayFast.packedGroup 6 0x216439f51b5834a1fd48c0c8550ed131ae6359181196131ae2af856318d546ce42d8736a3631cdc42d8756a35f1dbc3954799a1761e628d6c5150e5f01a439787f6a35346a439651ab8fea46a642a87dea34f013c13e477190aa1dc2853d0a7073920160b1808682ef1ac42af849b0a6a201440c87a710ea0c742f786f482eb05dc0148174a3031584631517da15a1a5c2f386d2a1a70c743d4853aa10318941a886d89f6f0ab4155842c90671b3432691808f531ea43d9880688bf0dbc869831a83a7117c0e98b948fdb215c3f6445f88be2f0a292d07d0b1e3ed222fc45f17b218b45d1841f15d6085c3148bcd0af62f5436485250c2617f42fc88330b962f447db8bb922fa2f6c35d86fc9f6f117c5ec8bd50c522f3441985cb17a2172431685250bfa17ec2fc88ff22661afc5ed85c50b860b941f583e907c62ebc1e385612102163c7db483388be2f643168ba3083e2bac10b8629179a15ec5ea86c90a4a184c2ff85fd0bf2469c5dc913317b618cc2fb883310da20f432c865b08fa0a0c5d78b4b08ea033c53451a788be2f643168ba3083e2bac10b8629179a15ec5ea86c90a4a184c2fe85f922fa2f6c37e91a70d761e945e888450c6220da8bec6330abe1ac48be51a795d6085c36485250bfa17e43818369053e0cec18c50dd8d92059c86e51a58f661ea28d1c79b1053211441451318d920de489851a1850209628cfc37322b11bbe36286ef0cde0c628cdd0d710b914962928b950dbe2f6422fc45f10ba21b43cf833f23364676364836b2261466e10b8aea88bf1b24309845f0db1466624d85510a65465e0428296a32b186c896513f8afa44fa8c9c0f101a51e361e985b08b6b16d43c6518f8b96196a8c1c209062945e605683b50889459620a80868ebf21643af514b8e5e01a2892c2070bbd13b624d84ec851f145c89241d383a60a3c1b351438d9e0dfc38151418b7e1772393c7270ef942ae3ff86ec83a7074c4ec47fd8c661bb20e9c28f17b214940e9835320c10a3e5e18525051e074c2a0853f215627645d18bb50ffa107c39387cd2282436c5e6861f076a11140568aeaa283074c1478bc321561ff439387cd0efa14fc5da85411746107c4ec83370dca1b9c57580ad0c4e11141d783b5179a160c2d581b7048a0a1c5ea4837906e17da899c6bd0df9217e36186b10de114962928bc28e3b1c7442f486b88fa197a3c3c2231695149629287870e151ffe363886b10de1c9c38e885d0ffe44cc2f386d88a4b1e1c5ed86c7051e074c5ea86330a4a21bc38e87ff21571b1c2a0853f17462ed420f90aaa27b088c3084787851e1e1c383816512062f640e983672279240e367822306fe1934382868506691e1e363828f03a61e1c19b890317b61c1c5ea8bd90c2e1b6442e87270ffa14dc29a841f0932460a481c6eb1205411606784749fa31b1c2da8fd10f191e1e4ec8a6903a61e1c4818bd91faa0e041a98b4b06e2411289ecbd516960a1457581d506a23fca892c4a10a053f56367822306fe193419686850e093f463fe86ed0e4e198c8bc4fcb90da1ff2481c1d30f0e2f642da86c717b61e343fe872710ba14942f1914b0db11e3636385370a6a17b48b247878d8e0a3c0e9870717b62f54319852510de1c743ff8537083e15045d1452583a61492379c6c50de51c8631f86f28e3f217c43087ae8b6b1b0c435886f0e4e1c7442e87ff0a6e14d42f386670da5050e08381428a533f541798f788a4b0dcc37945078a1a13b2147c28f1795129629280830a51128e25184a500690a4e36783810e090a3e0d089d883a72f0c1478bdb0abe2ee42b08baf03a62bac1118b4b05020dd432086c50c16181c10886b30f1a4492147c1d30446089c30386cf227a2d2c57589030e0a1aec5e881e3039e0a041b88fbd03ab0a4c03e828e83a7141c0e98bb903aa2f6c3678bc30aa22f2c53483810e0a1c0c342870706ce0cb2283c1d3177207545ed864b175e15745e141d394d207545ed86bd0d9e0e0438287010c5e074c325864d0c8a2ebc5ea8b4b17a2141c0e78bc30aa62f2c3838bd906e2185c36181d517b60e0436785b506620cdc14286d910ba1c9c0cc8787017a096a2dac381064e452c7e5450783aa2f6c35e86cf07021c143228bd10c9a2d2c5ea864b175e1c040e9862f065a0cdc1428bc3039e1b1c2a98bcb0e0e2f6430b86d906e221743938fd10f0e117412d41d58d8a07545d785070c8e193c5e88bd516961abc14281cf06f64502283ca6903aa2ebc283846f0d9e1c8438f8335231e2ee40ea8baf0a0e05bc0b688ff1206458c1e783eb17a211d40678b4b0c721abc2be86c506f61e342da45078e421b3c38f81d5175e463c5dc832d0c1210a45e18ba30aaa29a45e58507232613dc8a151938e421c7c0ea8baf231e2ee45e18a690aaa2f2c283846b0335450e1f58bd10d9e13f427d85770d221b8c3498bd90c460dcc8c645078d9e0cd430291932286140628386830a01464e5e186cf066a181420d81650d8a145c5da84990a721ffc38e886f08ee033c5a5918b8c821b14359837b0ddd450e0c684768e3f240c47f82ab055a1c7c8c891428e3f450c8c78bb90d660ab415586c5120623fc534871f006a0f9423880cf16960dec8c5846e8e3f1c84534918f17721a3448180cb06e6464c38f8b4aa3270aac32781d708f209f40fe83eb03bd)) (q (ReplayFast.packedGroup 6 0x14ca91ac3590da948ce1db87bf00d1485e3149216a4630274068522f820e056c09d522d82c614ba915c20d0bb548a60f6872ca44f057c093522584460cb206cc09d01b1488e8878126a44347bc80d512f8c3e44ba90fc86f22e242b290ed1210da942068b8871d2101486e38b8740a4331a9c2d152178d42168a8c9c09d2325485604e80d2a42710a42375211883e212a907c64d2265483632687028fd7164425b87eb1045482e31186d2a41318ac35383c30b45216623d8858a40f448436951e38fb2200a8e8c64b2265472620f8532a377150c1e45199884614ca8bec107027544be1da8590a253082c2ef50ff8c961bf23ebc7d70fda13aa872c0f101ad438e109883088e3181423850dd87460fc2869c4c70a5542b620f90ac84bb190c12e50cb806e474222fc6c908bd431e36490d2a1731b1c89450af808a43fa36dc6c30db542a636190c6a143107c86e41778d9205da840c6c322f921b636190b890c31b14854478d8d6a1e32121c6270485216e2b090ca90b318ec85048578312477a14ec6c90539215602491ba90a715f48e448518d8a478a425c6c72331211636190809087056c185483b8c6e44ba190c377064120e60af90e4906f025c871482d81e60a5a18ec6c9063916462bd8590823300e408c45b18afa16c20dec03b037906ee01d81ba877300f41dc43b7807a0eda1ddc03d077502be01b80ae816300dc05840b3806e02ca099c0490265047601c811c817f011c05f40c3808e030a062c0470189074602581d0823f00e408f43bd807a0ef208dc0390235207636490ae87af01341eb43d9809a0f621eac04d07a90f6e02683da8de31b1437845b38afa16ca3bfc8610efd2066430881c8e6321b4398479790da1e5a00bc83b002d1eee41d87ba8ee720ec3b9473b90761cea3f0c83b10591d1641d87448f8f20ec3f047c590761f1a38cc8550e311ee642a87b88eb321543ac474d90aa1d323d9c8550f891e763d9879c8f0b1ecc3c247ef90321fba3f5c8190fd51f4e40c87d29063211441b4811908a210a3cac8570f291f9e42b87e68f571eac40847bf8f561efa417c7ab10611fee3d587fa8fc71eac3f147cb8f561f2a407c80f105d1e4640787908eeb203c3ba471790b61c5a3dbc85b0f6d1c5642c871490132164404477990b21de233bc8530ced1cce42886768e63212c33b45f7907217da034c73300d11cae39880688e531cac034471b8e5201a200bc71b002d1c6638c80168e2f1c5c00b51698c6215f48b447218d8a1c8218cc6c906310c6e364831a863f1b2418f46d38d861b4a36cc6c30db11bd636286f48a6f1b1c29b453b8d8e14ea299c6c70a6514d636385348a731b1c29c45938af6164a2cac57b0b290d563138354a22301448885193809e464a8a1c64d228544ce3669132a233014c88c520581e602d289bc077226d445e02a911683af193c0eb414380a2050a8b0c63f22c14436367910ca20707ec88150ef808243ba883c201220d43ce02090f2a2ff025c05a41db80a6076a0eec05303b9077e02981de83c7014c0f143f180aa0fc21fac05507e90fbe02a83ee87db01541f643f380aa0fca851c05521451c0636687008dff1b3437f47038d9a1c0a37ec6cd0df91c16366870483c3014c0f041c58086071219ac6cf066902e601f80b8875b161c1d6412d808204b2094c0410251049e020812681ab013c06a40d9809e03622e3c5850b8d1e060208780827b014409e413f80a204fa0a0c0510281035e02780d681a3013c06840d3809e034a05bc03f016d02ee01f80ba82570104095413b80a204ea097c041025d16962c185a48b53160c2d445c58b0a17122e1c5850b85070e02181c2838f010c0e341c9808607221e3c045078d0f1602283c4879701141e543c9808a0f221e6c04507990cb6367832c865f1b3c19743318d9e0cc2199c6cf0665430636190c08b4f160c2d345ab8b0616aa374c6cb0dd143ee029917e9cf3011487d4235846a08c473c47158e2a005a901c1cf158948065c682851a0547fe1f8858707521a428fec60b0452089c34891fb894e12a401a51f98c1618240529162a3ef3eec7ec82f31eb547d6815839b1fed47ce31081b9047947c602a8500a3df0e6c81e51ed9f120e6c835cf8302fe3a127c4cf3102fa3e22833c4a109b53d260b1830a9e8b10a423a4eb39e923acc22d8f449dcf3b9c835845b20cd1e7e2be863d0d6e073c2d947278e4e1e7a8f5c78b04ad47a634a861d0dab1b0c36a4783908a1e0a8f3c4232159479610e919c8daf1b0c36b429d843a0a728f1c49b0abe14d23ecc8450fb147862af86eca3bf05f40c38e6ca3bb21a43d8839c89e313c43484fc786023f1a8d1d1a323b1476e10b833b2339472e14091caa3b30a6c18082faa3af09648ead11d0f491e8e3d18676a3a7079c6dc51bda37a01a28e8c069237a02ca8e7d0d70f594736020804509b6142c2b951cb8426095a410c8451041030602380c0a39318e42d8472d90aa1cb4034476d8fc606943d5876ca38f12448d4d1a900d146be03491af0375207e40f885710c5471627b819aa3871fc43aac8590ea947064148802909b21844268676a30306948c08758a37f1fcc3a5c85b0e9546f68d9872aa37703e4099511182ba04ea39bd1110e6d2bb61a5834f15d9213e42b884f0ced46e63a187f590aa1fd28dbc7650e7f) (ReplayFast.packedGroup 6 0x15da9d4d17b0ef9208e41887328b23164421f87d38fa6208a9d3c41507994e968cc93a38e46219c36c51cfa39e0e72423c7d3108d4e86143839ca73f056c1068312a73b1a1416e539b854a434416e815f02514e6630b9272a72f167426d4819903220fa9cad0a522914e4e1a386d886831a641a086d4a7234544376538f867e1b62956c6cf25594e3634b86d2826b00bc014813522cd4b761f883ed21fa4b729c5c13f2713042c0848690a70f025407780b48027004c006845b01820f543a3c7cb0e8d4e160ec864904e94e0e259938181f204729bfc5f90c0a114a225c451089618423b6c0eb0eda123a9bec2ab044e0cca9bdc76903494de60718037029a047c3a7873b2296001c058537782b607fc188477b8b5e07441ed87cb0ef54dd601b80e70e354dce2dd84f507e14dc60718037009203e4394874b26b94d9e017802b02f14d760c3811aa69b03ec0be811aa3df1aa42d547918f961d7223bc4b307420eda238c47108ed1cae322870485171cac3c8828a8a534d9c9ae8083010a14a480d831323dd426e2b8909a8a534d74042808300fe4d9c9a682950c9a4d841898703028240f41318528a6bb4d9c9a6925b0ad2425c2b8909b26d214b49ae808100f60a5c80d536d848e07529b4d36d0bbd4d9e9b3828726d24d8452d5369a6c64d9e9a693670aae12049b4937326c22aba9b4d36708aa4d3492d83f326ce120480a908b08c24da477b5367a69a15a42b7856d26e24d9c84a852d213e40529b3d09526c2020c0a0864d081e40548458f7726ce139c23b8a92a6e34dc49ba937380fe02149b953758a5a020403d9373852a40529b8c1d520314dbe042936d810214b2966c08125994dae104909f06254da60ea93678c9a099c38153658c963d129b1c285050e2b729b0c64d07061c0a9afcb1d0a1a2c929a6d34d050e0a1490791d126be425c56a855315b54d7e9a68287050a483c8e8848115a94d7684b935b8cae42729acc4170bbd4d5e0b18312a6ab1d5442a53538b960ee29a8c10722214d36907934ca69f132c29751558c2e45529a6c1d52697406c2b79014a6930ffc3965347810a0a529a2c6170d320d3436a44cd841a1a7225fc4bf099a1a429a1c10d012e0c9c0bc534185520c4299fc59d07914cf60868690a67703e408d53398b36071a99bc4f50a554cd60fd81daa66713dc09f53318b761772997c4dd0a4d4cb60808128a657025c05b53298b3217823a8c7750ea14c9e8d98740a64b046496f81328187022c0615323899604a2990c07b0a594c7e2cc84cd07914c7604a80ef01a51bbe85290d70ddd1ebe3d787ad21764294377531b8d924c6c41887a510e61bba98dc66b0ce64c668a490bd063145568aa86d2a62f08140e2475982924c2407e87430eb204ca8b2c04522c94c56203857101d6471a6adc039007a356a989c387019e0e22988c49b092e325a82ad05d0ade4152987c6ab0946136a40fc81f0b214c363378318a617057c1678314a61302440605005880e10048025307880e38aa982c15f05c54c0e133838aa60335cc2708e28a5ff020c0428312a5ef01f497b52fd80fa01ec18a52fb82b60c4a97cd2f9167e0cfc57e52f986a20cec60c5167a3f6140a429c6af2312459c42952f780f60c4a97ac0830625437620690dca5e706a40dd52f19aca0aec6d152ef86720d241a589a8a5db099c078828ca5d70d6c974c6250db14b9e0b0812ea5cb32946258bd719e20d5459e52e3a23e1b62970c2ad06654b7e3a58756a5bb191c30852db81de02ea96bc34b25ad4b66352835d054a1ba43008332a5af1e5496ac69f06020a6c08b82bea5a707cc8a552d186fe088c41986850669165630f8594a59f1cec3a752cd80f60a52965c223066912ae1d484aaa593107c22252c78c461b6295bc353256d4b16083813ca58719b42f68532a583181c19a52bf8d561a4295ec07b02514aee32386bf07d6170a34ec4170bc1164e0dc869d0b254ae61a0829ca56f1a5c36b52b58d4a1ba2959c5e90da94a4e3119292a563126429a52af8c9a0dfc3824595876a16525d0cba108f62eb2956c2a523fa4432955c3270d214aa686a8536a54f1b4c88f86f0a54b47f419952778e021c0c3429276a4bb10a4323925ca5471aa42d1528390ba107c94152a18be214ca94fc09500694a7635b8cf8a5370d1c94cc16702ed48d634c9234a52f056409d5295839e095a949c62516094a462be86b7109d4a3e152832ea1c7190c871528d84520cc2945c5c90b894a261ac86990dad4a1e34b8ca2a50b1cc442e52839f9614da940c72d0e85141e24b8506a4ff126c24c8c88a4fb0a7c18d527b82ba050293cc1ff03c149de303832ca4eb01fc1e3527386a61b62938c2a505bd49be1928174a4db01ec297526b8676085c18e52698c9e1842933c497096d49961528690a4c71c8c43a86f0a4c321bc38e86d2a4bf187434a86d2a1031264840525d87d611ba92dc6bb0c8a1bf292cc1650669495e31283510da942d685a85330bce17b4369911f0dd9494634f884ea1031a5c84090b50a6621bc92852558f661f7a929d0a50a6649462f686eca49f00ac157524da23e1b52925c6490b8549260d781c2a48f0e8c1f652458fa21fa2921c7ef0ced490632286bb081e105c2e1523f8c8a1aec2e385c30402178291ec61d22e948ee10081daa473057c1855237a2e2))) (q (q (ReplayFast.packedGroup 6 0xe5c1c88e8ea8933a1c1c68e88a85750ac0c581811a29511e2718d78908708244215445813a458a3acc0df0eb1510e6c585711b11510670181811b1d35366a68d971bba0aec6a9543f81be34faa1ec68b0cf60ebc25984db141550ee2659422a8731f041eb40b38876039c05954379022200a9fbc58527ee0ed462394358b963112a0fc5831799506ea0d8e19080238aa8e9d41f23a6368aa19c155029a3582a18d14b285f1d3c08d542d81de0254068542b9b0605fc68f5355a6aa1c6aa14cddd0316346aa13c0e3011a02baa12d4251bba0e646dd5425872e0e6c6df534f82c24d3a8ddd1bb078d508e0ac80ff02514fbe1c1870497a34fbc5e84d4da846355c15a8d4ca8470adc15c8d9aa84337dc2b88dfaa5eb16142c1820d25ea177216cc3a105b14c1618693050625507e0f981ed1b25507601e803b1b39506e20484051c2546be0d491aea83350640c481811a9550666ab817d1b05505e07180eb1a49505626a844f0795504e01c803d1ab15046a038d1f030e355aa03c189280d503e010806b016d31de301860908de31dc6b14d4985a23522a06c2090625502e71585711c6934d602580471a69502604a80d4a80f062c688540585c60c32a01d4031c4e15b471454038ae215bc7194d519ac215c46af4d4f8eb604ca63bc5851aca357c6a88d4f0cae357422c85af18ed50060be8d8ca7ff05f46c253fd82fa36229fdcee91c794fe6041808506294fde2c1858519464fd664e85cb19414fce0a584e1238704cc8e1850e85b3137c16c53f1820204b29f7c5cb17a94fb60bf93ec824b056409253ed81c6023405787378e6e06926a4c5830b1235229f2c029016d4f760a48132a7af01340248d70a7ab16142c481dea6ef160c2c285d6a667160c2c48207038d1fae30f83b50fd539e62c185870792150c73c51a38b06161c26383c8a283160c2c2922b104e24ea875c6b706e21e7c0e791a29df70c045e1454f8082153a774c5830b0a3b7e51b8a3f0b9628ea767c15f025d282e2c18585141e28342e58a0a9d8b21bc75fd0bb063535de6f4839b1ba1352610281c6927737ac1cd8dd49203388c71984e31aed1f860c884788e5f0834185454f8202025c8b144fd89964b9a26cc4112281015e02480571d7d12ae397850e85b3101c2b5845907aa4954247405b87fa0e8425983d90a2201663e287f680af015c2c5804b1d9e351c6a4804d1dea12ac2e082d9271216fc77f85ad00b601642ea87e10fee13f42a7813e80af015c0258ecf26ee3b7c6a38d49009a3bd425585c105b24e241728ec512024f5415c81271d690abe0d982ae85b3013477a804b1d9e12ac2df8eff00ae0b64353937705ca3b7c26c8ec48957012c767804d1dea35246a384ab03be00bc0d9893b09f643ac09f493b809a3bd40258ecf09564384762805705b21a9c9bb8edf09b23bfc20885dc89b31a9c9ee8ef11202136415c8eb491f7057499944ab80963b3c87084ab1d891686018813e8957012c76781ff1dbe020402b890105723ad4092c0ff024d015e0268ef500ae351c6a482d90d563ba427d405785b20ac4256800900ae12ac092854f1d6a1fcc3a5811c895712ac16c86ab00963b3c0268ef51a92351c9f2454f85b212b402b805b02ba3bec9eb851489fb0b64256804d1dea015c02d84dd09ee144477d44ab85b20214041807f0d5613f21f1c15d09ee4f9a16cc4ab009a3bd449d84f71df60f8c16c8eb50a9e3bc41d1895b0d5216822a7c2d91d6a013477a893b09ee3bec77e84dd0956012c76784b30a9e23ec9f693eb0b160b9476282b926ee3b7a9f6c56b1ded153e25984dd0016002402b805b05621a9408e874f0ea61eec3fd83b70a1e10d42b4854e85b30f8c0268ef50956012c767878105b21aa4762895b1de24f7477f9141840245024adc3a307910f8e0268ef5127613dc77d8efd09ba12ac0258ecf07c6104420690e11dfe3bdc7788ec50ad6163c9f584b31d6a1e04354857712b54fae005805700b6143c1dd93e98f761fda49dd3e91df624ec4a3850d0aee25822d0c4ab00963b3c9bb8edf1276240425982b91de23b142d083c8a7d3013477a815d27cf103c29553e5827e00c49c485c107e14f7e2e081de89fb012c767804d1dea35246a384fd03be00bc0d9887989f604fa27ec04b1d9e013477a80511a92351c2e09389027e21e41f180868957012c767804d1dea35246a38ee909f64f7c2e0938909561a4227dc4fb09fa1a42774c04b1d9e4f940d98ee925f63b7a774c39b07223b6488a8ee8a7cb07f40ff93e39db20e6c76f53e18ece1d2c08c53df80963b3c0268ef521ba3bc487091071d8a16a477f93dd8b1e25b2875c083010243aa9edc1ff03bd4f6607f8159027d4f5e2b68efca7ab05640ad8eb505723b7a9e9c1ad03854f46155822706594f3e2e3923b0b854f362d582070b4516461da8590a797161435f92bea793113c26d52b586ba4ad295fc4a1257d4f1e29d872310ea458285ac49b0d6242d23c6c57d0f194f168908538a7871b4c8909198a783192c14953bfa4ae454c8b553bd85361ae439853bb9ffe0e347f9511187d64aec9db85090b8e444410093b9805e076a9dbc3eb0d7e13fa8f0c6b123c143de2c290f6a76b469443b9148a1871a9c86153b38b9618c48b553b18c9611ba9d7c28704794eb635f85c2a2d7186c8b553ab8a3e) (ReplayFast.packedGroup 6 0x452c1de80db086a02dca4dc0e31cf952266e18dbf0b823fb491c8feb1e42051c024803900b600bc0e382b127061d3ca43d14b266303ac7f7530f8052008c00d802f261d48e620880290046006c0178031267e167425181c705521aac99886908b833c840a380490072016c07b80290046006c01780310b7217047f892391fd6105499f859d28e212b425181c705621aac08e93c90e9e39f48a5939781ce3fba91cc14701ee00bc1d084b324724e0c15881c70b160eec86987b4a47303dc3a490d38eaa51722e0c5b91e42105c23b8feb0f2217042f047918262008c00d802f01b6021c0b18fd923ee0bbc0ed80df21a517062c583a1028e0124098803900b600bc38d80690f821efc1dd84ad0b821e440ef90af862647da3c8c4170b5a0f6426e852a8b8304c40b18fd923ee0bbc0ef81db1fd216b413783d71da216ee22d8fee8b730ff41fc8ff108ee3faa2cdc4e71fe513663c883d888ef105c0178031267e16740e382a909b242ba16ac1470092016c01484151fde3fac9ba84771cf9016e02d83051fb1018e2dc85de80b70b547fa81f31f4200bc0f281c303ca00bc16a8ff503da3eec0ef81f31f42008c00d802900b6128c256806700c603dc6df8dc305620aa409182d327963c842e0811d1fda1d243a787bb0b363fc40b185230a5a01fc2098feb1fde0e841db8435293652b22cdc7550b363d6c03180f728b90b56011801b005e00a402d84a303ca00c46df8dc324723c8416a8fed082216fc7dd81e71f42521c35582d30b764dcc9cb85dca90f3d240e39339272d48e6091923885ab0b549a0c2b106190b56089805b095a166c7ad806303ca03dc08e87490eaa0b547f584d928ba3fc226cc4150062370c0b194bb263e3d249a082e3279616742ee42d581ee018c02d84ad023a1d3c3dd859b1eb6019c0f28dc3074252241dd8ff10b16058ca5d84171e9217749a093ca80b7166c7ad81e5006213647f6830d05620aa402d82d51e425314171933f290d531616a8f2100b60c3415884d91fda166c7ad81e500621aa4a5f94879fd65224a6642d580b60c3415481e5005e36fc6e1810505aa521c3488fbb0b7a077aa44c4e300ce018c9c184b30e921d3c3a987c10f761feca62850e80b700bc26c81e51fea07b47dd81df0b5a0c342cd81f31f420b447908fed1eb652247f5805b299b4d5c7f8405b80c6138c02d548983ca0c4c01784d903ca3fd40f68fbb03be16b4186859b03e63e841688f2105623fb47ad806700c6017c07b8031010601ec0b183c51fe210d427194c71cfa061c08c87490e9e1f0439d948907b1531e01480b4a7d34fa4287546587b251941dd53df8fb612422dfc5bf03bd1366031805f03ca03dc0178dbf1b86531c7f884d927be3c8418682b105520b8ca668ff503da3eec0ef85c10d22043ca648f7f02fa4f869f081a4a99b166c7ad806301ee00c499f8feb27061d243aa93dd0b363d6ca65c4e11fe54f7e0f2802f1b7e370c0af910f0622521c9ef8fbaa99315b47f944d9861a19f433c8dbf1b860b4c3548fa103ce07cc7dd84d91fe9531e0f29356a98b019c1d083d5076e11ec7f754c3889e39f4a60c183294152fe20a83c8a97b10441f854bb82c6105ca5a94b98a4614b2a5bc44f016d52d60b194b1882e14aa2cdd4b103f23fd40f2802f03d63eec0ef85bf1fda00c40f88fa11b7e370c2de938928b61aac99f8feb07420ac42d680ff1e42019c03180f70b363fc4259811d0e921f041ec94b389be3fca2cdc1f11f4207e47fa8dbf1b86079401781eb1f76077c2de93890b361a72a58cfd902b6079418950d3a1a63b42a57c435087652b605b8e7ca957042c017938905a64ce2a54c1df1f75529e25684b3078a3faaa52c3a3081a0f12a51c0e7087602c2a50c08d0161527e35e94628fbb1f7c3ee87b323665224a4ec3fb07a946060a491810265526e21d84c71fd5525e04580dd0181434e1378fe88a47148c7f948cda70e3b42291c8cd0a42145c2918569095a15d426590d30a7a3c847f78feb01d6524c73e94971eb652647bf817d01f65132a4cc107027d525e07c944d02fa3dfc995949580fa0c4c8fa5493880210ec0c389f10eda15744f75491831a4b12a47c4e707a9233628b8523029a05247908f5b01fe04fa465c8cd1196021aa46c64b0e05522e200848ea913003c058548783d6079c7ec82d11f4152160809322a69301349a454838036008c043548180320084043547fa21e04a2169c2d305861a42a3ec3fb08b2123aa3dc44f28f3131c1e25477809a0e84919412b82560b1416a8690a8eb191c2e2534d829a4d32a39c2cf21dd026604c809b0c2151c62ce83c6a8df1174060533f882a4cfaa36c1fb27a551ae22d80c0a86300e4a185469807205442039430a8cf064491852c582ba4b12a32c7b70f85518e3258704853b0ce41b6829ca8c30e0c0ed46ef86de085c377545f8d660dcc18090a722911f8632587e10e0511b6235846d0c2109ae130826b0c2111de1fb807f0f6a11dc21a80b6a8bb138c099424581f60ae408c423b847617a4122545b8b360b92a2cc6e30e19515e1f983f500fe00b406a532382c24c8aa2ac1e7035206f2a29c20d040a1692a28c07b00fe14aaa27c7c5229600141ea409f813e098406a544d834a444c08d544b807a100c8a54e4b812202fa42bc8571c9606047295449a892)) (q (ReplayFast.packedGroup 6 0x21eea5b8e7c8e773d6c39d808f1fea04547f882d30eba1fec7f984e11fde102c3c8c56b0a251cee7ad81151fe20b4c07b85b9a99604ca08ac2d3011e3fd4790803900b603dc0178031022a3fb42078fef01d610242dc90d3030e3d6c73e80490e361cfc3aa813309ba0fb422a873b03b6091c06288cc8e7747dc0b184b48b73023c7fa8fef081203ac08a8fed081e142c1698f210072016c018873b07da11543c88f5b020e05747bf94830b72208e768804725024c223c8c0eb0072016c07b8dc11b7a012438d914b28621d543a781190d3e166409984970d7213ac14d92428b3303ac2cc473b81d613dc7ad8ff30b3315bc2cc45b981d63c8401c805b018e3fcc2b7887b095d166602484afa29611de3b581a4822b3fbc026805b011e3fd41ff82d31e4200e4075914b0e9e00c423b808300f6058c7ec81151fd616640c384ae8b330b4c79080f7005e046415882b903863e82257d47b1cf904567908039009a023c7fa83ff00b60b4c07587290f6e00a408a44779e4200e4026808f1fea0ffc02d82d301d61ca43db802908ee520c2098feb022b0e84a5783b9011e3fd4017811488ef013402d808f1fea0ffc1698f21007203ac38d875526921da403f8477095e3d6c2cd88548a4705f40d244af8ad20b4c79090d3034911de026805b011e3fd41ff82d31e4203ac07b84771eb6434ca1884ad0a5d11de0478131079e00bc18991f72232077c9d6852c86231d0c06042d3829a3c8211cc40f05a904562c5858f038a3e82047cf21029a023c23b811505a63e84790803900b603dc011801b04723fc420b8311010e12d406d80ef09ba3b447f784af10aa3d6c08384f71efe3fb404883fb250251aa257c7570eaa1d2c3b2811b034a0f4625685690a5d0c4620b84770072016c07b802f02ba058c7ad8fd9057204643a4874f0e7e1d54a4483911fda3fa48fb879103b6452c123826f1da203141e888548473023c23b81151e42016c07b80310566046c3a78239089e3fac998944a84733c8408a8477011e00c415993e500b603dc06d8238856712b42598feb082a113c1e2408f9e42045423b8e7d011e0acc1888ff102a2148c07b811b0e9e016c9cb84ae8a47016c07b83f7272e50c2257d44b26523faa188c47700b603dc011801b0062105c98f8feb095e3d6c0a3811b0e921d54291808701b60c44a184523828e016ca568fed07f24dc225ad4b90a5512be20b847700b603dc011801b02ba021c06d814d28620fe47f682d589ee52e41f142b39e4236fc6e182b3028e05440a78f5b1fe23f642dc9388856739f49cb8e7d011e045407b8f2108ee016c11c8f21022a39f404782b3086a11dc07b805b28620fdc0188ff1062251e47f542b388ee03dc02d943107ee046c3a7873b006236fc6e180b1011a3dfc087810d0d220acc7f893730a450ace07b805b047351a47f7408f88ee04541698fa11e4200e402d80f7006237046de8dbf1b8612b416a8ff102a212cc25a84af1fd610541e483c50b3210d47f780e7080e452c394872d21961d3c8d987df047208bc08c80b1056602340478f7f021e043434886ad0ae2208c2498635091d0b56256811505a63e847908417006236fc6e182d51eb60574295852f07c613e42b48fed27123fcc7f7814d263e11641fd8feb08761db216ac147007203dc07182d502320ac415c8fd90e5f058c39742d58092105c02d80f70e921d3c3aa914b05aa52b4291cfed07f63fba16ad3790a5504567908523022a12b401c805b01ee00c40be81871efe39f408393311eb6012416a85c11fe251ec7f58fef0802452c3ad93dd09ba52d4252857523e9170625994a7089e3faa291c2d31f423c842e090d31eb605f40c38f7f1cfa043c08685231fe24cc48808147009200e402d80f722961d3c08e82b1057244161868fd88a47051c024803900b603dc014803128f63fac91c8fed07f24ce405b807b01b644148a585230eb614b49bcc4dd27b94ce61fc8435266251da91ccdbf1b86051c07b803126e61a442649105295a058c3ab8fd90e960ae408e5105a90614bc2ba9494a203101c7f750d3820e05f47bf45c180fe0fdc2088417082a3fb47f78ff11fd6054416a85c11eb50b5620b8ff102a210447f683f701ee434c16a45c18072016c01481071efe060c73e9387016e3b4421a80e128ed16e627c94ba88ef00bc88042d38b720b4c7ad81071efe042c790805b005e00c40be85c11fd6105499f859d28e211dc25681c7086a0ac43559379279239f22e0c5c11fdd4406026804b1fda16fc7dd45c185a63d6c0838f7f1e4203ac8748ff102ba105c2e050e981d605f40a680f7096615c4a2645c19e420b4c7ad81071efe05f40a685b900b603dc2e084ad0a4650c4296804d09ee3fb22e0c2d31eb636fc6e185b902123c8401c805b005e0f8c2958fed09ba13e4026938929563fcc38d9339220211643e085ad07b516e66df8dc30b723fb491c83111fd50b4e6df8dc30b823fb491c8feb05a60c462008fee85a717047f684111e4200bc018938326e643a403d82d303860714154910485a700a4011801b005e36fc6e194bb23f60b4c18850e9828e012401c805b003643a4a5694870eb552b60b1948981ee04c49ee84dd220e47da9c1c02f1fe2070ca44858b1e42370c6df85c11fda48e47f584b3028e012401c805b00520ac49c1874f0f76) (q (ReplayFast.packedGroup 6 0x40c7ad80ff1e4200e40838f7f010a016c01892430566529c3948e7d086a46cca60410b802a3fb411c805d02063d6c07f8f210072041c7bf8005010a016c07b803105a63fc40858feb05aa12fc0fd8fbb0096440492194a70e5210d48d994c2897f042c7f582d505a63fc400a8fed047201740818f5b01fe3c8401c81071efe0014042805b00623e8425f9243294e10d42278e7d29821ce43a6872d048a012c7ec81ff1f7512fe0858feb05aa0b4c7f8823900ba040c7ad80ff1e4203dc08d84b58ea61feca64850e85ab040c7ad80ff1e42041c7bf800500fa00a40c1887a8217042c0818f5b05a63fc407f8f21096608e402e8039000a016c07b81fb05a9042e0818f5b1b8600547f681091b7e042c27d82d31fe203fc79084b3000a3e842c784b503fe3f6416d82b9179a1a9c5da44b582063d6c1698ff101fe3c84259823900ba00e402d80f705ab3eec02591010a2204343fb8ed12472452a085c2d31fe2040c7ad80ff1e4212cc1d785c9002a3fb40858005010a00c416a933d0cf2136c64542d582063d6c07f8f21000a07fc0fd8fd91f420b6c15c8bb885a700541078fec847300c40818f5b021604241698fee841f040c7ad80050102021416a401582063d6c0028081010a00c46df8dc3002a0ff41fc83ff1fe23fac7fa931f096a13e49c4401582063d6c07f8f21020e3dfc0be81031eb603fc7908005041e3eec0ff8fd903f63e8415c804d00ba041c7bf81090102021402d80311b7e370c12287490e9e1d4c3e087730ff63fcc11c83d5002a0e840de8feb0b160f2425685bb0a2205047f884f9097d08e6026800500fa00a422a84611da216ec069410d82063d6c07f8f21020e04347bf420f8ef63f6411c8ed100ba040c7ad80ff1e42041c7bf8005041e081c7d090c3048a04360c1810ca187001410782071f42040c7ad80ff1e421dec7ec82b904723b4403e8029009a16ec06980d10c9e11541e7808500621d243a787c10ee60f54a2a83a10b163fac90983c6841f1dec11c8ed1000a01f4014804d0b76034c22a81cb00ba040c7ad80ff1e42016c07b802f1fea083c2d783db0f861f243a5880f2186046415885d50b160722861c1031eb603fc8698f208ef708e47688029000a01f402685bb01a2091c069845500b608141068fa11fea06a43bd45bb80ba040c7ad80ff1e4200e40838f7f000a0204042805b01ee04e47f9817d2662452ca18876b095a06942b4856d0a4e3fc211cc5bb009a01740818f5b01fe3c8401c81071efe001403e805b005208e41ed85af1fea081c1068fa11fb248e48a5874f048a02d40c18e7c8473040c7ad804d00ba03fc790803900b61f0491c871a80bb040c7ad80ff1e42041c7bf8005010201f4042805b0052019402e8151029e3fc47ec81ff047208141068fbb1fda3e847fa85af035212d426e81391fe6430c768809108c203043a383daa187034c0688455048e1dea081c103000a021426e808121864d5625a8ff0a67b0fb4a3a83f0821f043c99e50c3a996040a2dcc08b0b7142be2eb88cd8c56430a2dcc0dd0161166e31585a4838f0e84a4e411588b25272086d3871cf9040e024805b006205240818f7f021e04340808f2100723fbc07582d326a9040e7f78049029203dc9ee875b02061d5c8d98005010a016c01880eb230215c47f881051fd651ec2638e7d022a0f12082c03d0802452a081c00500fa016c014803102fa05fc7908e7d02060414a5b8feb007a3fbc07582d3229500160028fee811f11541f64005811e03fc7ad81011efe0414081805b01ee00a401882d30b3239f42cd803d1fd6001407794b6800b166c00281c71fea00c40478103020a0b4c07581011efe00bc76885b91fda43a422d87430f6623341eb45b98b3600f47f5808f006210342dc84d5078916e62cd803d1fd603dc02d808f02023dfc07f8f5b0062040c08282d30b32113c73e459b8062023c081810505a603ac07f8f5b029204047bf804900b603dc017871b0e7e1d5409984dd0b363fb42dc8ed12612392c22a824707da076c04190ae8b73023c07f8f5b029201240188103020a0b4c075805b0e36166c7f680f702023dfc2cc8e7d0046006c07785b91fe2058499cc40f010d16e607b805b011e03fc7ad8031020604141698149009203ac38d87550b71166e04780ff1eb603dc0a487550b3604ca874c09128d5071e018808f0206041416980eb01fe3d6c0a4804900b603dc0e3871b0eaa43a40998fed09ba51747f88161082e12d20e3c08f005e00c401e803b1fd63e8499f859d0246071a874c41101ee016c04781011efe03fc7ad80310206041416985991cfa03ac0a48023005e1cfc3aa813309ba16fc1f691f708aa442498480ef1da10b4e1fb840907f63fd41698fec8b3305fc046803701d60524024871b0e5216643aa875f236604cc0b58169284e02c424d873ba3b61ea48e442d39b7e370c20084071fd63fc498f93730d21045621a94a0811f4cc439d81071efe023c7fa81151fe20b4c7908fef267243a47f553398ae2041c7bf817d01ee51342b881071efe05f401c805b267210347f6934926f54ce62b881071efe05f401894a70b8210d473e808d0e6f1cdc0585329a9663fb2921c4b31fd610342e0949aa47303847f751bfa2961fdc2895119886a123a880c11b237e14426e0c7cb00d123362d685af2951) (ReplayFast.packedGroup 6 0x2cf45218cf106aa312aa71c05507d200d2081c349020553860ff81dca977018c37194dd06ce0da4a5d8acf0b67088c32694df054a0cd4256816d0e564abc33c86ad0d0221e46408cfd0b66072c681863b19e6172c8b49145108245ac59f54dfa20609d413e820329715376371870a8b2718542e593b31032164aa6dc20b052d2e2e14382811715530e0878172a2572f6c5a08cf5148e0d546274063a9861c1c89586e300c5536624c8538a9af0144027819a80c70da4031947729ad47dea5285a304e71044a67406386d24f4431486a10b0612b4a5794cd29ae4894111830d1f6e0cc4324909300c609cc0c68bdb1a0a2d041a4828723ed535e1b88b8ea9ab3374641855d198d2b7e1428adea2571c1c56850938d4218a4a669129212644aa7dbc04504461b3c30883a5078a3edca69c053234d53461e294cfa79a177c2d14063a8da018c89554cda95e021420a81c30b49530ea6194cb8e163f54a5d54c3a9862b3aa64c5c922d5531630d8240a9871c2c1b382a5298652aca5d54c386d205940b68329079252ee1b88b8c87930a94354872b0b0612b43268879255e1ab464081c10b6633f431d8cdb095a126421183c88b6709d413e909f01e204a414b820905c10f2635481cb2976077c01985b3216e0f24041812923830c4c17045b38d5216a42e485b3238214e2a5dc08103fe04a417041c18382438413a827d297303c414b54b3819e0662862c1bf218921e6a55816d0d9e075c067909f033621e423854af8b564f340e154ad8d62322a822c64f208952ae111837d066917de20f85f71062469440190a0a46f478424d855f246e21baa54d3b5290d529e04b80b8a93745aca4ad17b1079521e1529486a9131a949e882a5065e521ea3d810121a24c5c16f547b854a4e6c0e28081040a04a416f42fb85f6095c88e879aa73b19e49ce547986d60dcc5fd547784464432a38c63d050a47aaa37c0c708e104f607f813ca8d71acc85290d7229217bc8ce5469942230b40568b1c85ab18dc16a545d808601dc020807506260b6a1d4c03307524a12a27d3b526f9513634a8ca6a3d7073c8f5879e99272fdc50781671925512e3198349050e517aa1ec3490502084c8f9542786020dac80f540986020dc480f53e9867e08748f4919b23394f2619f86d510ba435c1b786b3233a17bc926518f850a463a9dac02b005e05ca95cc28304264ea4120524da49a45221a0c34123364ae23cfc5cb0f3d4eb6285943ca54b1b3c95250b18d8a42c2930c61724c1499630b92648b77100c2dd53a5829a513202dc0e700b54e5e1fc94768257057c0955383809a513a9bdc55327494c560aa9314a3fb1b3c8fe51ff80aa47fa85cc41f21714c6635993188f230ff43c852678d2e499a188c61706210b5630b82d48ddf0cec377518181fa46022ccc0fd0b31148e0a4852280270384009413580ea04d294bc0ff252d4d661069358a6d3105c9b452a3853e4a8a942c6452509370e1fe8dc282af102c0ab4245829e0912874c0e121d14de6070946aa6e70384a3740638402018a9aec14d26b94cde20b9336a18703cc861459b82ba166a987c123261d16fe10085bea6e3104ca3d53558d7a4aba979c1e725e54cee0bf94268f1b18ec3c65335882e4dca061c0dd01854cc610181c4a527185c9494855828e2152190c6c9064120e60208838a6530824416409f81e2027a02bc04700ad256e206895aa64303bca0451a38826468a395c6bb0e55491e2069246a22f103488b51038086440a98fc64f019e09f298cc379276a44c2951c21706f20c62942c6bb279d42c62be90b12311473e19c8285239d47761a6828523ba4d12930d26122ad1cf6154873ca4cb49348ab5243830e3cb291fc6eb0e21473e1b691cf053948e62b08536a203435437a50fd8bc617a498c50d3882e14ba402c2091009430e1018296a127080c0e1459b89f204fa1e4c3c50b360f22846c6a70b513be632780d080b3137c2b58dc300b2143a6e1c4df08b20f525e6c04902961cb243dc1c325460712411c08500fe0a5a3eec45d01891f6e2ff84748f23137c3c8415782ae14523ccc03d0f721cb400583b68ef703cc8bf477381ba022c22e856f28de1f6c247474da47e175a0dac1b50455028605180a10c211cf615380348dff082c2f045c1835a4cd217ec29f05fa1e6418c45bba7d20eda288c6cf24c913ee32683830dfd12fe15382a9232112d620e843e86230a1c92b91530cbd0b56142865a85a748d414d92848567037c3a18375018909ee03f932084e709ec3038272847318dc12c420f8afa18c48bd41fb8b0e160c1e4410b9df2424c22d908c820706e47d0408f88020e8422c948e80bb051c99d405ba8fa11643ee401588e24374a5290fd0c8e11d2002c005010a020400a84dd26aa005426e805d02063d6c07f8f210072041c7bf8005010a016c01882390216529c2868fef086a170473e80e729821ce439e872d0fc60134247808f1fd9042e00a9329002a137402e81031eb603fc7908039020e3dfc002808500b600c41f684552662042c411410d8e5a0c42085c05d02063d6c07f8f2101ee3fbc7f9856b021a046c3a987fb0a29005602e81031eb603fc790800501ee00547f6823902163fd4103820d041e3e847ec8ff1057207ec25a811c83f700140858ff504023eec02580151fda083c7f8823900ba))))) (q (q (q (ReplayFast.packedGroup 6 0x46fa3c3c6970c2e1b4c42e8fcb10c6126436195230e561e1c225829b252231145c194cb02ca240a3c3d5230d2e185c36988690f6221747e586c30e56112c10787872741083e3958fcb093212b4152820f0446240c0b285b3299614e42118c2703ae2a32107cfcb16b62e0c20f94cb041e059410883348897091c142837103aa1c7c7ed8b3524f2112aa91c6972a430da41c0871f14b54e865d194cb02ca240c5a5828506e20e7419b8a6907020cc238fd2570e3e4e82a8fd1b703491cde04680e302fe1cdaa8ec62b0b454f8607d814d27c1444e88981a4aa3700e401e84ba8b4f18ac2d34ae588fa2b929d0c351274154662049280aa1b059c19e9508a9cb18d432d50c58afa5392031d0c500c61504684406380c6431460d8c4f148e0cf4a868cdcaa2f11f425a48198d36186440c912eaa2b1b2414f91db0d721e8a328c3b50d3615ec20f861910421f44418912f0ca210faa89c36d043a0c72a88cc171896290c66c950f867a54360b394f9100e4694a84550b867a085c219839324d554261b5927c8fa71f4c9645507867a0db410e950582ce53e43d4831caa0745c485d95018a7253fe2fa831ca9fb00140be81871efe39f4a7dc09702f153e60b394caa9ef00a409454f58fbe51f2a79d1ef05c20ebc08984baa9e3193c23754ef821e05e2a76c0810bc153ae3c18240a84f3f2c29c539d830612ea862c0630e0e43149ce83611832340c5ec8339061a14c48e7942707062e32a74c339284d539e1c1872aa73b340c59f82871832085c30d833b06d6476c3d290d70f061eb411e839d036e0bfca738b8d0c9a0e0c38283652739539e88e883b039e33f432286bb251718dc88e881110764a2c8b554e58d6a213aa66d11d1022095c32d928b83964a2a9ddc6450d761712863c413078943163838ace9ff7126421185389ff3108c8634fa3886e197a73fd1ef1cfe16927c0c33d067626e25eec02d17b939fe20a83c497bb00c40bd4a6b8ce620c2219c0ad0c4e09020ffc6271061018e03181ff17b90e961d2843294cf057c9964a5d869629aa50ec4230a7521ae31a886a8a630c045ec41ff8e0e07fc2988fd5240114c638394cd03fe3f5429881ff0e0e12b40ea8fe9143a268c1a78a5c943b3fa41cb8fdb27a205b49dd830d221a180430382930cf21af4a43945327360c4c168816302b63c8c7fe8f5d0312138450e453183fe1c1c298920106fe088c198453183fe39fc1bf83810e0e268c0ea8ab91596297453386c70c360d3c31b8ff31efe36f42984ed38d52431273fc331065e181c1e4c6850e0907fe256870706ce3e0419283290b661cac15283c924021934957827904ea19e404e81fe8b671cac15281d5213e1934957932d0cf253921e4c7070aea3e0419285691ffa0c9419483c88897073c7de43c9895a15343678a451ff603ac0aa84071ffe371c3958367095a0f242258e7f006e061c79182d7059e508c7d18fdb1eba07c402484e1237d0f267fd864b1902117422c8ed31ff24e1c88b937e83ff43841e493b502e6077c08081ff05c10f260b2816d079216caa72d40d05c20704a6f4feba846066a7c0c7070ad215d41b382a5259648040ea84ad0a9a533496583350e563ff430382270e0a1af40f18fbd1f022b1c0e78a669f033fec7c08fff086a06647f5938721ba39fc7fc817f09be016aa66c381159d4b2e1bf92caa9971264a3d54a98312062c72e547b883e14e29f6c099016d4e9e0c4818b1ca1206640c865a97bb2f7438550c988524112298c53102fe4ae27f5c33503321804307938708a5370e07980ba97bb2f7403186cf095a1b8c6e181d5044615d42a086dd0dbe3fac152948929520cca7f5d09f281a07542568bdb025e2d04864901f1bba409479682690966184481083a50795370e37184ad28f615d42a086dd1682370c5218cf129ca312c1a79487048600bc0db939a9b8712b41438dc3290e00ac9f6944e9b8712b49f890c91e423fcc7f88fef0072055420384b301d63fac4ad83cb079a4e9c7f6839f27f23fd40268dc31fb207e46e050c9a9964322a3dc6e326fa12b42a086dd299a0a94a3d8333006200a411183cb01722b7c00294e7069e291aa73cb3313762c241da818b1d0153360e494e5225612b45a08287000a3dfc7d0812d1e4205f451c81b913b944ae89594cb869e0d2c5774fb78c6e196a5eec06317ba3edc38550c58c56168c86285a4a97706fc01a4fb79f6e2b428b6d4af299a0f12849c02d22d93ede2ba85411f6e522456f81d5212605bc9f6c0b927da291aa44c37d28ed4fb65a0834f1fe63fa47f88fef1cfa064420380ad0ee63b42849c2a529560ccc0ea82290172291c5a0834f1fc339f40bf8f7e9f6f15d435085410c5215a42568fb7061a2f6c7f08adf06fa0e6480f4fe19fc24fc49f64fb78c521a842c181d504460df419693d1295e53347db864921254fb67ec8f1f031244ae4ee834913753f862c186cf26fa52bca6683c5005a0e9405c8fe103aa09ac1be81989fc33f847be8fd91cf605540c093ed21930d244ee4cf78a72106c3084bdd97ba0d743854b8b80d21f8c2474adf97162b7c59e4bdd8dc60d9a5edc30117b5018ea5d80630e0e532a031c36929764f4403184ad225633dc5a19489044651dc1988bdd039206e41a48a4927e24322a44c371172144ae1b48541095a522489554e597ae) (ReplayFast.packedGroup 6 0x29aaabac5850bae38f213cc0cf0c9e41143078278a2f7190c20e917a99ef108c67b5573a6420662a71d4e3077f0efc1d655718c724612ab7d0e310c9481e90391e6aadb0d1c36b4bab8cf6160c88182dc973f2eac5cf4bc9815a3a125d5cbc908fa2eaaab5c6bd0d2155a6377877ca97754b4a5d5567a1764a4418755658e261c0294ac21305024a52ab1d0a50ef95586021804105c504f60ac813caabf0dd4aa950b18c7242c21e4c3c906694a9635f92a4906b15f431e81cf106945be8b790ac8b47168c16e4b93a1aa55624e8c9d1172555763719032aab70f3c0e79184aab315848f35557a17a5422950d1712541555687e93c8a103157c84052638abe498c42855538c824522aa8c6330c2e49329cad39510b9553e1a986d69e331b8c78c554da1aa4662aa5c34f10c12afe0cd8197013a0352559cabf1566158454b55498c4a0d449265547882614baaa2c5030a02129c1f75543a642065289ec6cd0c9a44f29a3c07f268d55061c0870093a30ce419e89d0aa7f1af4149553d8706518aa95c35d2a5554ee05094ee8f2f1e5c3d6550b9006201c3c191a52a1553b6869841729d954e632285c2aa6f0a147db43cd88260f32a9ac6bd27dd54ce35095318c5216aaa97c2850c6e197aa96c045008616aaa5dd4bb1cfd54ae1bf9476aa530d24a0455278d7a13faa92c55323cd4fbe32693eea45b4fe491653e182fa4f82a75c62524ae0a0410994eb10c9548e2be863b084620c2a90c39b1f0954661098281086553ce04c80b8a73b21747e594cb0932218c3f388650fa24e7496445b3853e1a5c2d954df881646fa535ca6b063d4e8624c81670a714a462f98673063116ce24b85b2a4f31c5439a5203866a0cc41528366a2d30dc44e54feb8c56114a7e0c3b5096921e6204848e9077088c1be833083830a94a55406380c61b440e0870a8b4b012c023825a8383018c0e0887906d60cfc34b86d710c6217486b85a5170e193456483830e0a20ec35e8497197d371620e883099ef190c418487980c607041b58878969311642d84ae9a612054ca8c48798d2e0cfc30b86d510ba435c2d2887915d20cfc34b86170daa217418888631076125c5bc864d0e0a1af46574ae9867e1a5c30b86d510ba0c4486b85a516f20e0c55b48798d2e0cfc30b86d510ba435c2d288630d86272c326829f13420e0c395870514761af49488497143520ee39586c3053e4a4436d8b830d5a193438245b38d721b6a2d2c33f23c9168e0db823c8973059c7fd444d842e0a1c935844b82fe5312188d0d71f9612640b3950085ef05f425c42eb80a601542e341c180c6070460a8cd509322ce434b9257147e0bdc42e8fcb0c4a1b0c256872b19f24a742be82d317aa0bac1b8831115910bae59c869724ae28fc17b872b253a1b0c312849919f215f41698bd510ba3f2c432911d0f0612b456482eb06232e1c111890302ca16cc7fd81d718f50bae3128351048e0a04109863d03aa0bac12042f787022b22178c37114c50bae1098259030e02f47f58f2285cf2d241408ae8841f2ca41408b768383018c0e086170d2e1b0c60584990da62194431911d1052083c3958c130c621adc9488afd05ce2d543268a7d0e0a1af460082eb230a0bdc174871e85d70f3c1e98bf1019e11c2173c3710f0d083e0e086fb0df20da434b86170da6219457e820f223a20ec94581cf1825083e5aa838314f9074e35485108383074c22588790602185c9c68865102220a442e88630da212b4395820f16f22f0c5958cd30c9a088c95782870c624ecc33c865b199a17240e085a50b5211342a6420f8e560c047e586170d2e1b0c24c85a3041e0bc41739291109e2e0c2f8890302ca14e2107c4991f960bfc30b86970d861b442568cf70c9a088c4818fd506224abc0b2832706ce19e43568539041e16cc2f8862b0e62537c17582e128463d7267bc4990e560c043f382ff0c2e1a5c36181d515ba2d2c5c182a5041e4ecc9488b8105d21aa431594f30b823ef22d1c4990e563f2c13f828715ba2bac59a864d0446240c1888275041e18c435b81650bfe18ac0e58ffb0b4521e612381d506e2185c9c68865223a1cac43c8b2b0f0e334a43cc371050a3ffc3958617271a219440886370cbe0b542048dc5060e0c1442e8fcb10c61f9c414911d0d2e1b0c36884ad0932546c2ba8ffd072e03ac7f4854d06ce10d415288790d5a1af439882e910762cd459284df230921e62b494630e0a181c19a81651ff6123c49691a88f0f073c41d444b8df21bec1bf838106d2299430b86970da6219488e8a5b10764a2c90143118c9a1b3448192af02ca1a0467b41d38d2e1b4425681d31656495c38f886510520da41b88ab716f2193411189030e563f549578cd3064e0d9c33c86ad0d021af431888790b6632bc634827507a6072c8c241d38d2e548434b86170da6218c3ca84990d861cac0e9834d05364a4415f81171475074e34b872b08961e1c30b86d310ba3f2c432882909321b342b484ad0622193411192af12061ab434081650a72106c2f684230c22074c31585b304ea072c2d18c7903ae2b122d1d169230a31cc1e7846e86231a5c30b86d310c61f9ca8d8865102220a436181d511e62b745c18b4b050e1c7c31886b725224ecc8b5831105ee2e042e484090b9e03ac8c2862b0d52168c2d283af0b8212dc7e0815509be)) (q (ReplayFast.packedGroup 6 0x13fc2eb895b21051dde2e485cb257633f20a8c25d0b661a4c30e877724be21748528151233e311c1da939d147d05460a882f724ba09742d9925f10ba42944c38ac919f24324357955f170d261e2d984fb24bd054612e8777130e16cc92f88651022187417b856905621a4c33c8cbf02a218cc55790c916e60dd48c78cbd0c8e4a2c59249878d6242020a8ccbf02a230d23bbc25d0d561a4c651872186e6498217bc25d0b661a9435582f704ba16cc3528777190215845c9825d06e61c823bbc61d22ea497c63d84fb90ba0c46852919e85ef329c91e8c5684bb0bdc188825d15321aac55286a50cf2580c87f431184ba2adc12e86ab154a0c4417b84fb14ca193435286792c061bf227dc5b30c3a13ec1098a5a862309743528ace8357454c905415190c61f9c43287d11042126430e86c3076a19442ca912f259212ec25b81ab0ba61744117815103761ddc28942f795a2097612e86a51a120bdc5c7898718360cfc2d991e910ba0dac52386ab19520c4466e49878d4a34243558ca90b6619fca4494ab066e33740b291e910ba3f2c7fd94d91906210620d904485ef097468286a51a1216cc30a86ab19521c2c34982470c6e0a1417b8ce9271a455443285c90b96204467f952f0902320c95d8cc7094a0754286901885ef097468282850c6e1a9468485b30c2a1aac654870b0d2621041b48a472a9e4554432886310ba21a42e485d30ba220443f38fcb0f6254bc2e58cff0ad2262c4c38353073a0c1c0cf872d0aee1f7c2858b4919ba126417b8ffa9693320c24792bb076a499c663484184ba341414282470d4a1c2c3cfc1d506e2400a12ec5b30d521a9435586930cf233cc12e93ef00c6329c6518b6b0c6e0a149f48bf907021cac9fa915489f71b0c2bd8cf710ca497a12ec5b30d521a94349867909f643fcaa0870124b61bf41b485d70c5e09746408c7b0f3e2d8a12ec25d10822e349008c1919fa08748f548418c2a1e7c5aa8b830d6e4acc2e58825107e42745a486588f3f1e7c9f48c128f3f18548c78841228a1e7a12ecd03170e305467c86c30c3a0cfc10e929d039e09748ce4cf38b661a9435586930cf21c4c67990ff24ca31ec6518d0319ca154c24c861d2785499633c84fb0b661a94349852919ce2dfc31b828522aa172c92d8ce299e71c4c66a8529199533be1f393ce8b671aa467985b306a628da2d9c5b30d561aa464e8cf30d4a19e4932956d10ca2044acb8ce10e2633bc4198617170254bc2408c7327822b0aacbc6eb00c6550456152658d5233cc3498cf506e6499467745b399e61aa43498c0f067e16cc67a86b32b2d16ce3548cf3181e1aac64e85b3146d55b667986930dad16ce19f836b2ada16cc42e8cb721ae2b0c8f295351701581e031925a8823104410385e0a223191c8885605809a012cab8560380c61c4a679c6a90d4a33ca880c63f0ac21bb2428c55f22022142b00c86510220b52affc5cb19e557f61178444abf7103c1f855f9850a21aa8a9d1532a5d57de20f9236a173189c05690b8abeb0a1c43555f38ab21ac43fe55f1884618fc91b484d85361a7c426478f8d661e3aaf7d19f2bdb0d4c97155eb8e3a1b62af4c4a902f1579e18091dcabcb0fac8fb51af83ce46baaf1c08b017d578620f8627015a110c20092c8abbf0e4c81955dd89ea11c2aedc02d005645b2aecc0b9294e08a419943fd805201ec093405987fa0162aebc0170ec605a2ac7d0c106ae06e4ac78862a4d3088c93455d5893615748cc55d3a37a4ceaae8c8110f4956f619e95bcab9f03e4a1852b3867e4acaae6c41f10614ace85d871d25664672abac5832ae92eae3468baaaadb1a5cab65519869e54627c0c33f1f011f7607087dca16b155485a401387f6004a09ac06d0269074e2c181d28b2b1a6c2ca55718d5e55c2ae5c6bd0e0144be34d912ea89b1a6ca2654938ade524a169c69905a557260a69430aa732afc078819a8be71aeca9c431f9002201c42791a50be60c7a0d8c1b103c5571e24c8497196554b6314952ca4db01fc93655c58d9a1af4348850922160574ae1d389027557061d785c9242d4c9607c9324ab7f087418c486b8c3221aaadec33b137556ee19e833f1491567e35f959eab731c4486d527d867a49f219cc33d0672276aadbc3a3078d56d633891c8ab67120432f52a7890e186432f41ff8c7e07fa8e1c555254d052e0a591c28907120c2314dc58c4637123bbc7fb0eed56c636482170c3620c2accc4871735487e90f86f4aa9b56642b0954ca55356642b092a8ab4f193cad355afa34a21dc3d387230936157c37a85ed0a7556b688b84daab5715548e455a9a70e0652ad1c4a12b4549f60b3927cab4f033c13b55a585620d7aad1c517276d56860b3947aab3f0fac2845189a31233e2acec63f1759566e21d8736ab3318fc2b086f4a9c71904a715597853e55561bc9554ab2b3a1c0bf8f84ab271afc32485c4a9c718fc5b24a79879e11c2537ca6f257629e28fdd1fb085a538c01a559184260a0c21954bb8d5252ea11fc213050608fa932c63324c9563e3ca82bcab1b185c369558b841244229cdc2a505c604049cd558987ca0eb2ac3c217263156161a385b2ab07056c09f52618c664982ac0c21d22f555fe1ae910d0c024ad20ffc41d03fd55f6320957b90a243548f055798c664782abbc0a102f129ae1a182170c36) (ReplayFast.packedGroup 6 0x1acc9ca8cca99c318941ad86d499970d4c6064cb58e3a4a22606cc0d0db1326e21195d523c611a2637d171247130fe0c38e8e981b189459c4b7f84461af435d81d7263e07f45bf90ed052d2dfe13284708b3733e43568b870c7a0dc40e78b2f1056461459c81d505023ffc7de84e709be078c7ae8ffd005e166a597c3710e4a472c59c4a2f945e305455ec6c91a0a518c63d87010e561c14031870719f218bc3268ca31a0615f45c3833f043a0db455e88651b8a14f46234abd843a33e42be86c90a7a311c3118dc50daa1e9433495be945f3414a318c7b145e2e1c3218abd02ca1c0439580630e0e33e46518d0319aa28fc21183530a72575424a86670cda32fc36b851710ca549c414955a957b089c5178b870e561c1467c860703c6073c19a8371054a2f541868fc6945f4fbc5644a1d893646624b0c49b143908f611e8cca8b471ad489f423d8b4633a459786b3047a30342d18ce906de28bc0b3926b234a21dc8a68ce492bb126492842af8b0a1afc1f586472b3e1a442e39389055d1b6e1b7855f0d62126c19e81670a7656bca7f45a3965e1b6c2f385ed083e108c2d1823d181a25844ae8ce5050e0cec10b91db0f4a435c3c188110f5a4ebc120916b0cbe0e7407181f30f431024247830723511b6e11e8c0d0db6339c55e87a10f4a476a3d0c8110f0608f4606833b042e339430d95b1275e45ac2bd81b70b921e846704abd99ca2af431b863116fe539c67146db847a3034597884510ba435c8ed44478ce2199433586730db5110622385e708812b162c285830bb9258e6728ce90c66185c11e8c0d06f21acc8a4886f0e3a28bc11e939318191e8e1bc91588dc3185c36a45b58e4621d440391a506de1e8a2d1c23d06d630322c9c37723ca073c8ea82568663081c0e242278556089c19a423d8b262af411e837d0b6a52ac152830d17960c0411183312aba0d9a11ecb2f16fe0a0461f823d0dc233a4320896306ba168a4b1cce90d661904597859319ce4524437895f8e3a2112370c23d157a16d41c0895f054a0d7419a8a2f19ce181c55e953f196a2cbc55e8ccb0702211442e8fcb2baa31bc37093c092bf2f2c1868abd07022cbc5bf82810b260c040ea8fda847b2dfc61f8b2f05022af42da8593047a0e041978fe9054a4b348c19409179508f661f8b2f050233a4320823d0b47517c5e5423d99d219043598c3f165e0a04109859302a20a9411e8ce70c4a4524430887305fe1e0c2d1423d8b6a0a94197815119d2190455e86b3187e2cbc14082130b26258c4af8ac510c221cc17f83070f06447416e927104ae06dc0e782f3047608f46718627254a1cdc8f594231ea130fe597834f145d16d666585b519d2495461f8ce7165e28bc1a7859319ca0a1c64d8fe906ba2f2c18683011fb5326e2da8ce9187e339c517859303aa1dec84f936b2a5643cc5e583011d12061c7974c3f945e16d467486d12aca1b865978625069e4e8c35e8cb50da25754637864b0dc116d63638b2f0b6a157c55e8cb5145e33dc64d8c3f294e151c31380ad083e1a8c2508a2f12be258c0b6816f22c6164c597834f206a0cac1938e8ea06b164c59786cf0d221afc6718f4116fe0df4912835d17960c341808e889e83084c1408834993718b42a18a2f165e0d3c64d86eb0b261c4495a8bcb27e2045c79e83251e8133de2da8abd0abe32d42b08c6f19ce164c2a585490852128467b8ce30c721abc9ca8a2f25d62cba2dac593217e21bc8b881650b6a14dc9588ce7083e326c2a18c3e8b270dcc674837116fe19341b48593179654ac370c7130e05164e4b18abd12be0dcc6748ccb06e22dfca9a928b04460da459782b106020c341b3929d259605b40b791630e564d8467186e119ca44f42c98ce1206a4c7c0eb9137052e43b4a37503599c632d463790a30aba0f4c81a513f8c7644fa94ec37319d20dc45bf8685255d4a2e1b88b7f06e63f546745239884648e2933c12d27e24b82932c3810e212b161be8ac4a4c31ba43518546a4ab0e0455e51dd86e24772929c0970069481e0b28423255147ae65a8ccb06ba1b3c15291eb0936157c903872310ea48f45bf9489157948f632083750de9481e2a191c9187d47ae35786b119c64f2c65a51c18cea19b4333833f2aa946760cb809d0335463eadd89eb06a630728aac15100ee010c0208075238110460df91030b8e10442e24a4b850e292a8a9c2172a0945163898528a26319d429d50d58d92560240fc61d103e497a840c55d240d3fee804858f1f5119f633e86790a3e04dc2814cf78c8e0facacf818d08f133ce7e59252972743548804b4986e642fa562d18b16fd262e1bc8b5483ff1f4420e95fd03fd261e2fa95fc8fd703cc99547d384260c3a3d1c6f30de217bc98647778c1e11ac13e4721843a33da355d21d23cd0bde1da87d30b290976362829f0f4644c20a8c15119aa0bdc12e86930e411a960e3925528f916ce2e58ac485ef05443528cda82a3054435286ab0a91054612e86a50d5619e417b8151194e340c3198777198a1ac42af91e122de21cc62688110b6633f432387eb171a0dd49458b3e8fd71a948648ace8b6716cc35293b3167d1dde2d986a502a2340c30a825d0d56329c375870b05ee1ddc3f58c4d24ba33f43578acf21922e34a9b91512abd1fae24c85b30d521aac349867d0cf20ed43f5850b276e))) (q (q (ReplayFast.packedGroup 6 0x1c6c03491af0ede1f7c3bc87fb1b8e074466a86211c3216bc2e5858d1c2230442078e131c2a15c428a9315179646fc249849700c607fc3994c118b0a161c1f8903509ba385470b856d237d209e2c1858507ee2f5c4138e1897af0fdc7e383ff173340d47084b5797322d5c6e44b9981da384a5abc0df01c634ec6908b33812a481247cc14d02311dc669d80a711f22d5c0c78d6f1c2e03e46ac8b370e861dc45998db0966f022c9b98e128ee31dc41798b371bc12d5e07b8d8501f603f46ac8d6f008201448fc4b37a8e637c441c90ef1b3a0ac411b92f29667343c4bd8de112fb0e6c6e448f99c1a1a04301870506e608b21c5c5cb05f908b6116870b12f908b659b822d16660d7460d422d87160da4116860b0d1a160c2c4832d18222bfc1b88b5717ae072447c8b9897af180c305868d0cf62eac16e8cf704e92cde1b5838b871625f62c185850bae46a24bdc5850b1207f40ef46b78d6e014c301860b06fa469c35b438b87161c2a35bc68d12f919760bf8d128b6301042c48587013a040401a4473864a0d8a1c5c97b16660d741c586030c12160c2c285d72312383c5c78cf518362d0467f82fd0c42476c35b8631050e1e946e888291022099c2d8865d1a8a0f3c22d847319052cce5ed8ce30b062ccc2c28b37045a16240e48d9717ae172c2eb8de899c72f6c6714ced83260442671c583045a16240e48d9717ae0a1c6dd8cd5045a377c6f44cd599aa536a51ec5850b1208040ef497b845a28f46ee867b045a1a344bd8bda97a71a342c185890cf64cc416e4a3da2561a3433d822d12f70b7467b9424871716142c4824703c60e2c1c38e791b5d23e618081b91b2d0e2e9b68247045a16146d388f9039e25ec51e91470716338a51ec5850b06073c676822d0c161a34199833723d636ec6be830117a60d7459b8d01147a05fc85151eb8b0a073c1408b369b4f16142c4824703c6369c1408b40a3ab37740c494290a9e354a73cccff039e2e3a116d2f523521c2c73c822d0b06161c29f8541079539e697f822d1cf24bd438691a99c7a46266ef82fca307460c20584091c4d460e9838e349b6f38ac2d78db69f8f10142058e149b8f3674a2a8db09a1f16142c493da92fb451ca5548f992fa073c47c422d8b12160c98b91831bbe371c97a8e191f8e08b4687870b25ea453c3718e02a29f0d3c58f4d0f9b8e453c3858dc6845b371ca6e8dc725ea38647e38a131b46343c8c18e030e16160c51c86150b0a28f431885790a8626ec4fb8a29045a107ca4d4fc7a5ea368c305868d0b06162433d84ad2352380c8c48fc72b7a27744f59487066546a625691a11aca12cc71a857528b146861678ecea31312b497a868d0cf650145339440a307371c388856904b5369671e8e1b0b1e36926e3d2f51c7a386c6d2858f1b8d451e0b6816f22c533a609792270a7a4f925ebccf119d22f5a89cc417227144fe0c3817f1a9544e61058ac4a1e7160c2c2820d21e544de68f8df1087637da879c4150bb943b66be839b1afd428e34a94ea851b01dc039828ca11f07c40fa8d94a08f0ebc26d50358b0a161c27b83f09b27364c2c78db0a03f14f41e34fc7937606e451c4f5d819611d27a8c33703125104a428d649d13387c708843b1a4537ae6d28deb0572359a66ac5830b0a01fc66a4ddf8b0a371c2e58cfe9b8f160c67a4d058cae375267ccc8f18b6157464c4cf78b0616249984ce983722cf2673cd211b0a038c0a695d299cb041ca224ce39bbe0e6c6e34cd580fa176a665c1512ac24ab233ec1510cfa0c52637cc6f10dd32fe30b917499471dfc3c44c7ba02a3ed41198ea8988f0d9c19747db8bf21f6a60acd2f030e359a606c281050e23b25eacef708c2422a5c3d097211e116c77e4b7f80da01c429642eb8c8a1aec1754b39884648da597c40f08dd1b861ac86e08fa718943e94ac9881e23ec27b803107d92af610991a0947f0d44312837525c6554a493c05100aa1422415c929124e00d2412d21b01811e7637187128cdf0e641c990468bdf015499c459b8c860a7c1b586b9039e168c412882b21761c943ce91e5228e44e22c9c18f26a10bf651f81a104b70bf4564425584b617bc12a43218c7a164a17ec23d147e166c60a8cd502ce0cf417e836f06421e9c8d2872310ee1b6c65f8cd502ce48e463d866f188e53e465195a3231119be92e918886430dbc18e831b0bde19d433791492a0621ba17ec59b182a0cf466a81671a0a0bf455e86bd2a1232fc3d391a509361c8c434947b188e150459742fd8b36305466a836907062e1c17e8c4706421504681432187062e1c0b38321234a21a419e8c0c85fb33540b38321234a21a43d38723043a0cf4a8395a1194619b424d8cbf0d7a0a3c09882fd039e33e492d8707165f3034681459b99aa166c1be8b2f1a0a4fbc9aa936116fe32fc7ea870718f6126c2ae83371a0646648908c0c965f166c1be8b2f16722f54375837306021c2c186903296732cbc68186b30b360df466a9477147e0cdc59c83730c4a30348ba886510ba31ec3c190a503ae43248a4827f188e17bc2194b2f8b360df451f8b2f06ba51da597c37317aa0c34180834b2aba407a2cdc59b1996340c5c3918b10e61e0c2a08c47147e546459c4a2f82ca55ea2cdcb871a0a0e043958cf90c7a073c5978807145e1af42cd8cbe999728fc5c3837b0c82) (ReplayFast.packedGroup 6 0x20c21a85411a0a20bc02693d728463572417c5830b0a01a48df91ad0fc620bc249848f0caa34342ea8cd319fa51348404d0dabfe172c34b8ccd0aba1aaa682cd5f265a3622680c1871dd133fe25688a7235933d64b9838b12d133b605885b9011a35040a78d8a99cf345c6a48d1a851701441454ce3880e123c8d5850e99ab05540a48d74982301340258db297af05540a98de697a3079487d91d2973303aca1f4b579c6a511c7124b3781fa052a555c44f25b528f6106910893930b5c999497d8b06161c20a901f297d24f62c28bd1283d2486206901f12b524069bb93fa904f051c992481f88aa156c55947918c06182423a4771828e573a25dc497097516c671e8d051c5d03460688e2908b6388a2d7c695103d0f4648083d109be13846b843d19c42139c6ba42f58b06161c04b844f24ea52da174c051020e27220e6c6e30a9504f608084d503f6020c09440d188ba118470f4011a64e02ba004c0091ab2160c2c282e91b0a521470a801108160bd2008ce13001235641748d85290a38540a78d3b020204f406885691c2e00440e68d6f00a2508c2a784ad1a42143c8dc8b36839b00246ac814f1a76385c22e86030c1211d470a81010022037c340868b0b0a161c098850307ea24847088791008e16142c487f10fee1cfc3aa914b0266079400681df017e07346d842e9827a03440048d5907a2385417494230a7a01440048d59008203fc8b18089284612b470b80d10ad2384c00885af01d6143c3f887f50e7e1da49b981a51a7605fc41342e99c2e0f4470a80d10ad235bc17480fd1c36384c20380eb0296460403181810dd653746f843d187a2034209ec009027a35621e8c5751c350b96027929e851703fc8b141bba9ee02d20d4c4cb2341053e02785b081a3385c0048d591c260a2c07581a91b0a06ec6b7814905d2053c8c0875d02fe06043fd8d211be2034470a84cb264615248d080290dc6481449d41bb8352361414580091ab2010402880ff22c606ec04a8d2102fe0b949918e1485cb384c0758155236a03420ddc0091ab203fc020805122c602241458e131c2e180c3048d3b08ea11749b989ff0e8650ec0ce87f501a238520d4c28b1c26385c0048d5900820404a428e1502aa004406887f10e7e1d540dd805119ca06a48b141bb8012356408086810d1635bc28181bb27b90a2e709856f1c2d06ee49e8aab139216c43b88d20835302249b98d3a829f03f41748132827b05240aa8d6f28763852068ce131c2e00246ac84070a260ba400880ff1add004670b80091ab2010430186090b0a161c26e82e909be35bc7088051027a0fd47ae9162801303446f0897d002200240a781871a41053e00880090ef64ffa008c0d11bc207d40f88dc919ee3672004c0d11bc2053c0048d6f01f206a408c8b57002106a60688de10b06162415883d0802301240688de1029e00e43a7914b28360bcc51e8db08013384c0688de1029e044c01c80510b5e0b943a780eb001234ec02387290ede0a2c6ce82b9048a04646c280f7002206ec4e48d21046606a46e449c98b12161c01f92528517384c0048d3b0c06182c2c1858919ee372419891031c3236c413b8657049a2722004c2e50e9e01440688de1029e160c2c480091b3a010c6728d8501f6046415881c880130b943a7828b1b92384c07585af00a203446f0814f00720ae412281191b0a00240088ce50e5200fc3b78d21046606ea145c05101a237840a78cf71b3a0ae412281191b0a03dc1458ce485cb2d5c172488383fa099487d42e58072384c2d780d11bc2053c172914a904f4b6c69042e5809636c40688de10b06209c1728d9d0572220a413c1130d1a161433d90e105c116be1fb840707f62e6470a458d84ce07522bcc08d01ca02ba1e8c2b903923672145c075031a04ea0f3c26728cd034608980390d161a342c485871a1e36c40258b5703ce37240f4814d072638341458247049a34ec02783d10af200fc0778095006a33b4068457987a2343c6d881e71b9207a4025858d007234844138ce687a3079c6e48d0f1b6200e402585af16ae07a40a68e130b1a0e4c706828b049a34ec02782470af21cb43ef874b0b12161c0c89467013a036403f807300f603bc01a84551a4203dc98a849126ba0f4470a428b9c2615e42c6872d0e860a2c1cc88271c3637c469093871a76392c6c2832517971b8c1b248278b06162411993171b39079e4138d3b2652348404585af1a1e36c45ab804b0b1a384c8d98039029a33dc0c38d9d0b72079c39687690e862756060847b034923e607d88f8904f343c6d8820925da383417c815b1add16361fb858c8b5f343c2d78d6f0eae21541748e168c43137442a458d8b0616142c645af8b5e056c6e445af81d236c40f48db1009600e42c18585029a1ca41fb8bd7245638622c6d22b283515e62c185850cae0bd62eb8e1882b7056ca0642e989ba16142c384e109ce3854afd8e1083ff012c0f68728835335644bd8db10d1a161433d82ff035233dc0e78d9d05c20ae44ea41a985d206a40f5804b0b06162417982ed1ade383494b8193031e34ec6c2933102a607fc725941d25010ba641382f31add07fe06f80e31a7634840c98267012a036c06841a985fe33dc1798d6f05ea0ba46ac8d9d057206a4346867b05c2053ca0981eb0396012c686857916ae386c41387290e5a)) (q (ReplayFast.packedGroup 6 0x1e433c897c8ff71fec5ccc8c1008201149b093ef0cf21a0c2ba84da8ff7010c5cc89850ff612844a2892b12a25754391886724be25ac466854a8ff7304403a8041008a01e426d87fb0a59338e1b2945c982319e49f788c09733230435180750082011403c95350a5a136c34193ee9463126c9bd4a2b8c2e1b624bec6830d7a14b426d496d8aea1bf24adc30111fd0ce619f833892430ed40568e809133121c80a427584ea26223efce5302fe3c2a13ac27526c2230213ac2751272244403187130fbe25143fdd53511811f7e302896b0d3615ec24b951511bd09d64c4864d06fe088c03a807300ee01e439590df04ea01cc03b82968023022c06e80112bc51816350952c8b5f014c027860f0c0a09f22c8c3a100d24e5c3e584ad265e0f52206c40d2b6d14560b682ad29551416973815128fd134636586cf06c5130626084d10d21136630f859087b70f6c83c845b20e50f6e230845d20e10b9601f85890b0e0b92030c061282d0f1e26c885480c30f1c5998b9880bf018402f880f0ba90f2e1d083d4878f03ac0748dcc81b7038c9a692cf16ad002600491a301b50bfe07d93a485eb0fec8a540db8012036c879800901b610542c18587078e113ca5f84d523761a3433d82f528222b1410382e106cd0bd606d85c905ea16bc004858301b625f4a018a2a85eb00242c1858701b610548dd897d280628c20abc1e50b0616240e291d281b7036c0f281570b0616240e282f483cf03c40f342f59a1e474a0fdc17f2301036e0ab80092306160c2c380db1c4e07ec26a941502be349c9968d8b0b32508c6ba41fb81b607ec71081570ff6002471380eb1c6a460c2c185872866358401c93490e521ce43a582f5095a0f2c21a844f1822349a17ac0db1ac250cc0ab81fb0ff6002471380eb230620bc6c582ff05ea349a17fc0db2866358471380eb03f600e471a8e2126921da4a018187034907eea01800901b6389c075815705fe460c2c185850b0e445c206895b08aa0f1c26a853d086a113ca198d61091e349c4b681870fbe226439640dba806036a09ec72923662d5a06dc1570012460c28287fb027a055417f85830b0e036c21a83cb095a13540fd83db12da12ac28a8d5d09be358a28ac7fb02aa12b417f896d09563ba40c38d2309be34a21edc0092306055c28285870b06036c21a83cb095a13540fd83db078e01fc3fd815505ea4b6c05b80890a2a00e4417872d1b0e34cc3a193788a2b05546ae8d4b1a6243a428a874287b71fec0aa89211abe00e425541fb97324b6ca0b40db8012036c004918302ae04f428283db0ff6055417f8ce719da25b4671872900d246cc3f18b5703f635746c384d514cd07ee67a84d502be07ec682932d00fe02142498657052e35f267acd5f08b2358a671c7fb02aa0bfc4b680690fc6338a676c0090b06161ca0a844f1abe357422d92db1a61339e004918302ae14143fd81550b06161c01c872900d246cc3a587e31822338c22783cb095a46b2671cd251a4651f46944c1182ae00240c380b1001a4d7408c84ad05624fe40fd43db8ff6055417f8009008a160c2c383db095a07ec1e580710106113ca0b896d0e5201a48d987e3091e387c6928b571a0a36240c380b10b72000469f84e319ca35ca5abc17f294125b601c803b006e339c68847fb9a1e30421edc15507b61fec490848f0fbe14563fa85149243387c26f8e28905f05f467f47fb8012036e06d8b99282e0254a5b43db82aa143c3f887c10ff603ac0748b991c3e37341ed88831b6d1fee28787f719c64e0c70f45058012160c2c28587222e103486e895b08aa0f1c26e84ad09aa10d4227853d2806505c0aa850f19c61fec6928d5f006e061c44c8068827b055400485830b0a161c715940b01d604f488b840d21ba256c22a83c709ba12b421a8ce2827b38ac075940b02aa460c712804d0a0a34ac01b813d095d1416712804d001238ac075940b02aa460c2c18587282a113c6b283cb007212b428241578012460c2c1858717ae33b449081571c6a38ac695940b01d650542278d6507960f1c01c84ad081a3894026850589561ca45ab874b05d24d346c74157801233b44908bd72306160c2c38505095a13540ab8de71bca346c6a9857101d6113c01c83c7081a378c02684ab0e52138c3a58d6b269a0ba46bf41578a0a25b4676892117ae460c417800909aa12b467a8e271ac2349c07582f502ae1ca4a21874b269933d600484d5095a33d42b88d511a4a113c17a92db27fa510c5cc8cff81f650c267ac00909aa12b40ab823d01d62e6429e92db1a4925b62c1858519e920be2c1858512da0e2c4bb415780121ca4034874b0ff6055c6b08d27269a0bd46c54505801233b44908bd72306160c2c383cb12b610d42278d231a4e3494026857101d608f42a085052846344401c8ee9280e20ba282cd23009a349c340868b0a0a344c2718943237d33b62c1858903ca33b40fc81f3038a365a676c1e50b0a16246f481eb03be36e2490d40301c600dc5eb9183124238d409e8cff001207ec03f8085052e35da09ec009030e05fc6b2813d1b1d2486a0180e3006e2f5c00491830b06161c68089211ac213540fd83cb12b6020c21a8e21265a4d246c5873902fe33b2490c0e3006e00242c18587047a3ba40bf818b1242343425684d5235a01346ae4d0d847a160c2c381fb0796) (q (ReplayFast.packedGroup 6 0x14940c1807300ee0a542ee801b0086259c60683670205007e17e801f0bba006c4c296012689007e0c182d50bba006c47b88ed11ca1a6431a93bf119d006616a892b0ff6010403a836903ba01cc03c82d504ba00640c180d5007e007c022872b07de0f6c21d8e4708b2390a0eec36904ba0b540c1801d003e01dc03c845d08b6094c39581dd07de3f4a03ac2490082006c4bf862304ba177401f80450682243c03a845d117a0e0474e843b20c901d600c807303060b5406a807504ba0e0445e4075807e0114772843b1c81010612485dd00e60b5400c818301aa01d402080770496094475882b906163b72128c249003625fc31185dd0d321b0c45e8315049e0944232917b10ba482a232c18300e601dc14a8dca862b006c4bf862304ba1774020803f0682243c1c088a11d36061c79f424b803625fc31185dd0d321b0c321807305aa097400c818301aa010c6cf8ec3117a482c432885d1b8a4354128890f07023eca124c07305aa097400c818301aa006c00e804300ee11f4124824b1b3e368476188c7062a3ecca308f9b052a09347d243158c32093c128886b22f620f2125c24b030601cc0208077052a0a14793424b8bba060c03980770572092c14a82851fbd092e03a80770629092630c85dd0d861a64369847d0c32190c20e807305aa097400c818301aa007403b886510ba1f64408865f0cb2172412584651a7a0f3c8bd85f304920774765424b88fa18640c1801d00ee092c126917b03b636d2302c60f08a50b5616a825d84ba262216ac18311e20b5414282fc85ab177400d818300ea01cc03b829505aa23dc4bf860506160c041b88fdb0702473c48b46058036231c16ac2fd030623c42ee934510ca204430b807700ea0c540c18073052a115400d8041007e011416a952f0812256c7f38f1f1fba39ec3898187087605342b4876c8bbb006c0c1890511c623f41b8877112b61c7c46945a7893614e2146d0c110ca1e0c8f9896a84b73fdc74282371f51006e46f860500365174021818300e601dc14a8c0d12d6040c47f401b84b61b8c00d425b84b6169c1ae890d0342221a00dc7fd24b6006c302807700f2177200dc5a71026096c1ae803f003600640228179109e4dfc1468546902b061c0be8e68851b1ff42d38183051a205412d807502a21814020803f008a01dc03c831322aa1a3c26d852d2b960da48f681831102226c44f94711141213e2d387fd22aa1a1437e48158306007403b85c583b64eea190c21d0641169e371807700ea0c540c1828d04b601e430285c50bba256c81f803f008620542d38e8d04663eba40ac041007e010c0228f1f1cf63f747cf81870b1e226a2e2c077030600740ed87fd0c0a01e432286bb0bc21712409c183043a085c46747fd84ba096c4b281a1115919b60e785a287b70f6c7768eef08b23baa12dc60512d6060c47888a50ad2096c29f893900ee060c039829111be0a0c3368541123519b601f8045124117de36385f6853b0cecac3425d8ff6462c12e860512d61fec4398783053a244446f943d11fe0d74a2e429d85fa1fec142825d0c0a25ac0c1807300ee0a5402180450c2a21cc40895371ff621bc85d829d11fe1b8ca2e425d84ba261230ec15121a1169e43f81a111b1149602180450b4d097612e87fb0c26149492f8043123623344b545258a4a0bf430b86d10dd600fc021866d090e1c247da8ea90c3a219436c823711bd187629282fd0cda121c36886eb0e12011483e80431f6a18cc30b88110cb217242c7861c8cdb149437589628c272174852918a8a4b149417e87fd0c261a4cac6461385fa18cc336861312891ff642e90a50306462c47847fb830623c23b8c69911fd196e1b98287214e467a31cc6330cb517ae319916a8963189c8bc427580921dc20dcd151233d060e13a81b90306097649c869711be495c43487b110c61e541a886250d8a01d403b83130d664f241b989112a9208bc2f588ff12b60a6c15f839d109e09fc25887fa8373237c4c287fd04ba06e40c18041008624e41a48639114a045c78c425d8af6060c13a893911fe1a6ca2e835d066e244410b895109321acc12e47fd8c0a25aa31cc9390082010c31c8f168ff700fc02180451f563a2c1198fdc8c73045c452461380820114250851709b5060e309818304ea1b1402080450a7e25444c2841f22ee188c49587fb128a128428b95a309b625d433c86930afa18e48c684ff24160da41e78865105220c4ab8821103964c7c46047fbabee1c3631982fc8cdb57dc4a846138306149629e891a88733ab4841843b213108be1529154830708bc0c182750dd608f421c891b0b16010c022807700f20bf42f08709090e149484c44398306246c13a823d0d4625442aa841f05fa18cc2439237128a12848e68815102645c485295ab0cda1ff2117c70d030609d437586c5007e010c022823d12d6246c30286a70b561c2430982fd11be18cc2438ea91f6a41f47168659087208bca4a470d808601142e4861da11a25aa0c1c2750dd6150c3868275030617242a18043119a08f44b589850d2a18741c589752576251485a89508c3b150c4c28043119a25ac495861d22ea25420c1c07700f2010c46685e104ea010401f8ead1e9e08f44b582fd0c2a18cc2a1898512a222942aa81831fa109d613a89890ff62e644be953d118125f603a8041008a) (ReplayFast.packedGroup 6 0x2852393c2170676476c3938836937f189410986c30846190c4df8831100621948cc866724ad26fe3388665278526f68b482a506d63434342837327de27aa369c9c3138a26f44df89c10da6271a686c36b054a2642682c28715ad1ade21f88728cb31adc45e443f8c3220443e8843f2b821962680c6c7090e107c32f883f22e256d41874cff87421ecc3dc935307ad33d61fd948e99e7113c99545e386a633cc42e85e299db11f485c481b99720d5461c47cd9e1a061c73745e98abe42b2220c3b510361df43e6912f088217a432b94c499cf06cc0ef4ce58ade3e52671c1b30b8d285e50b855f1441332e0788086910f18ccace4653815a186c10b841f29f2059c40188070fa21e0c8d284430866194c4434c9b80a608040434c3f82fa3d32608c56f1e95303634d90cf299506be0d781c8903f15a440f4bcf821e1a44927817896c318dc31a863116c12e6634d869f179d25d62af856113f5259e4ba818912cd28b684d909688f7121c23d8a0293e728b44f9847d13fd2d5e74a81871e712ba6342832c952b08dc535c58f1661262e7c18f950cae3e622fbc3430bed26262b7856d2129261e30085f929a5261601e803b006e39da4bfc1672af5207e40f8555152925f6a40948302f117de10b86270bed25e61a5945e92eb30fc799496f854e07124b5d557233d25a6156816d065d259e0c58e548cc31864243866092cb18cc10b828706de0cec377891f263620f47d1496386e61acc19f829f1027204c87e885d271d2576103820d05c1256e313912c92a3145c11e41c3859a070a36cc0e72981198e143828116b1178e36c86d70bc6198c85549458aaa19d437886f30e464b0a49cc38124ed24de19e91e49257065c98981948ceb155443a90be863719d418d491f842e18cc14395692989246e20f93c5241524661b6833f047116f619f9513234a01dc43486670dad111e35184da84af16f48704239888e087436186170c6e0a1436c886510ba21a488e88111062435c3d8823904ae54bca9b9513073a038422b81ed15d123761418fb68fcf1b1cae647d7817202ec01492bc847f186c11f47d58c46246a3c2c55d21550bde19f836f229221bc85d871d0dae19a485441ab88fa06aa006c2f7129e228c00689190f0a14f449b47858d2e1f5c3f38863256d00363118353006e00f4006894e85ef260c17b853f126d0bde4c188dd129e00dc01d803d1256018c17e82870c36150448c82f7259225a43ea90db0f0a247a495c2fd129e24ac2a089189257186c01b803d25920c443e6492186e6553248fc3370475246e01b803d25911f5e24c951a888b1b6489095d4847f00dc01d823e801b107c36c915f0889000e006800301c204322bcc0e503d246f42bc428b8d6a0f4c31d855d0846126c3eb84628033006414549178032339235bc0190d6d244600c91468bdf00642f7490f803247ea486c0192549241600c8ed2897f006425f473d80321cf2402c019100923fe00c916691fb00648fe43ab80320eaa47cc019232110b600c842c8947006425148f78032458a478c01921e923b600c90f8806b006401a40878032021a472c6cf02e92146320885091c73fbc7f6845b1da1237e74c82331f610dee1bd898a91b31b34ab541ab8c4606aa469c18929f921fe31b887e85eb013417a48cf8d8e2572282c1610a0923361528cca918f157464d47d38d861f4a30fc61f1f8117a62f4898690a31ac442847218d8e1c82460c6992b1d1aae34b86aa8227044c00443d582fa0f52124c47d049122f63679268903f1bac40f46e18d321b82456c6eb2c0d1dde327877685ef187c17b401b828e006a1e5c3f9079522960be88f880f310c403c4043881e010a450c0df1c95129e253958881bb0374af1489f82a249c2288c1510a210b760a882dc85c7054417142df82a20b7a44dc14d292511361a1844c910f1b24535488182a2521a43fc61b25710b4e36182d28227044c9d648598d7e4442241c6350905213e0a8939a906f186c9d746518d8e1942354c6a91cfd204e1b9946a8ffb4fdc00447998c32545a08cd3730ade547a00dc0f90231001e21d87990e7202c4003800f00351fee0a8945a85eb03ac17a47a9887609423b8c14701f2139c1ab8d4e869b0d4c1a6475f89c6042a38fcf7308b63dd2369d21123c621622eec36506ce0c9c170c15105c109160be82448b8b024406f87490e961cfc3af8767261205ac2a981a48a4b115440f8ab30aa62aea260c4e7230111960b084c10a0904f601b813c87ab037c17f434d869a0d444d343578e8a1f14060800f07a90d06200803d01d6054c3944315806e037438d430b886a0e7c1e242d5820e063c41b428d80fe01f42ef425d8d2e3252129c563155109460718b568497100420490748493107431a8462845f3cf40c38e98844b00b4018817883bb0e6caef4183831e48ba081c03b25a501e611280cd014901de3d391a50e4621a429c85e70db101d693e87a928f501ce1d394bc808b038422d80c4808713dc47d803107e100fe34b921d29b1006e01e843b080248ca00cc03f0032006c6714041abd620fa01fc22f0031007e1429014803b084c1a184330e4e479200cc01b0306007403b825d0032007c2e4803f12fe247c292896f0b9617144bc403f8032246c46f818311e2007c2e485250bba0d5c01f828304260a3201fc01f0b92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ae0da85750a9106d638384a480bb15d426581cd26de4d5c38986a31a3212b425e84c71a2a1b7c3ef942500ba05746a88d730e56367490b8ede80bb3734a12864b0d9a06540cb804f019e1be41c093630d2206d423584bf19ca3d6c7f9856f00b906d60ca804f019623dc34881b50c213c1e7088d7f1a4212ba0e6c57503993ade0c381891cf93ac60c792c4839b073425246058c0218120e6c575039939be15295d899cf25742ef41cd839a09ec73780ba839b3ac42658d151e0e191435d92410b0a07340a886cd0aea12f429687131a3214440b18eb719cd3c1e2ba936f26ae1e74263936f039a05444b78e230e253c068ce8179032d3bbe10693569d43395c7768f10902b3a8440a817f1c9d3bb60c38e72839b3ac40e64eeb8aea1c4a772c3831341263e1b38fd5131d07362ba81cc9327265423e8992839b4dbc7a481cd1a32344c6e64e599dca39640bf8f0e9dcb05f40c38e709dbb08a406a4ce78fbe339a4b7c96f05bd215e42b8e7893b70d344dc834913b5215e710824b10ae001a751cea312cd345e9e889691a2d25be4b782da9dab0c941b24e7983aa373254bc6cd021e39e4a9d48f78d1a1a2c47b42bb97f253a45da42b79ca60aec15b8f9e9513018c5084a8395062a2423e8a969cf739f41cb8e7a9da705849964e459b9639142574ec9810a3b22768cd211afe1cb213ac03d006e09d2765c4170bbe3b26040852a9d874d1c966852a9bbf0fec204900e90af452c3b5839b034a15bc42b4daf9bbe36bc7cf81f31fc93ade36f953a9d6315d47374ea3a8920e341c892429d4320547834e9d9cd6061c7844e9b867a0d4c53f4e8ba9523a5c0c38f3a9cbb06240c58e589caf05f40bf8e5c9a2b15d43ce4d11a27e34440be8d14859311941648e569be337c41cd83991e593a0e1058cca931f263c4e54e138b0e16143048e1293470e6c743498f9346579c4c74e819326121c4cd4ce788f637320fec1fd19cd39fe08783252aed0c5618a902907323f9273cc38102e539de08081789cdf150c38949f3a5ee0b6a4f6c381033511ee4f9847b090227b21f9c40f07e5395e0b092229c2f4b349a3852c9b3b385c6ce40418082197a572d49903352b8e5728ae284ef193413b4e539f423f6415c8f209c970dc47ed43ad806a128c1d64e45880a0ffc8384e1b9c3640b41c690229c870574a4c4e41abfe33f2716d13b169520be0a6882e9c53013402580471d91389620b91249c47485c20b8e0e9c4300e401e80371cad17462e8824b1c3f42241fc907a9c370e441cb904095132a0c5444e19973e1204acc4e1787260e6c8184d19a13e346270ac1e503c23482709c3f1276138467098e109bbf36bc6ef4e138292054c7ac86571ec909d613a8e809b2b03a46d04d1984f6465c296432b86561a42675c471081e383254ac0091a3236fc6e88a951b292b0e04e84748b6716cc561424b87f6092a2e8c5d10b9a33aa708c14902a63d8a242c48b090a2a2247bc11111ed11de07580490292041423b4d4f81de02546a7931c9b9301246e44dcd9b9a408c1cc8fde94970a1452541b3836600d2707c5df0bae081ca984e0d8c9611d4238842f07e1372e07581a50ed21dac39682f5049535fe0248dca8e9303a46bf426b84d6075202ecdf100ba03e43a493a50eaa03ac42a900b09ce404a6f8cf1f072e3c826c4c14d1b11379e36686f91bcb0c8c3484de1850e432a6d7c1f703de07d46f18fac84eb3a8c32b8ea08187022c01b872d01861ce414180ae800f37846d78275000e39826efcde31bbd001e13a80071ebd06be0d781c90b121a426f1c1e527a634826f0c4010812401a6efc1f103f23e9a6e6c39707363fba18ac39b072e3fd2061c3150e7e030a6e5c04d00963d5a6e4c04b008e3ada6e3c05303fa021a516c56f0ae2405a4c4c9891459344e689823c9b8b022c9b94db79bb237543484db588020eea6d9c0eb2029332e0278cca9b633e0c74287a9201136be7938f291c9e3c7c792815303f210140034da79b4e42641ff908a9b4f10241fd90909b43038c0758e829507121c2408a829b3f038c07580df1c8936767f28391200136260a981491e01361e1c1819a9b0b013c07780869aff037c0758ed49afb080c10482e09aef3c7c1c88f229ae7105c2964d71850e0a1456d4d6f8bf2533a56ac287050a2b526b5c15112ba439c2ef4d61850a2b4a6aec27f073247d26acc39b2071354e07e93f29aa31b3409f86f9271129ae1198a6a823f0534889811e9a9f4fbc06a48d1850e0a1446847bb9662172c59a43b78ab21544514400b829a4d34417874f00161eec1db4621809200e413a871b095a1d5431085269a9714b429784dd095a215496f805c9a7b103c27b815d0a5934ee26e8d3a88a717ec30484529a77116c8748747079534960c992969a47133ca1142cb82a20b2c3484d219a42348c0fb81e91f91348e6908fb903da3f92690c1eb03f207d47e14d1b835a445268bd28d006909ce350862904e6485a42bcfe3206e195c81d4787960e31143c38b5a8fbf1f7c0c588569a270bf42438481184d343605692c88d6f11f435b4ce5a5de273419d89a68fbf477c3ef49c782fe05f472f49c599ca3e5a4cfc99b0a52267a3b8c3fb08b21dc24e1c1e903ea3d5246fcb8708ba116477a425b8802001a11ac25b046a237a1cad01520720e5482d49c18aaa) (ReplayFast.packedGroup 6 0x1760038d5d003e047c003805d06ca150c2a084a484df2b0c795405da6c20e0402e89ec82f71324a77411f803e4b6c00f80d9a94e065202ed48d2641007e02e927b00ba0574003925b003e395c9b08e4301b23b24a28852b08264dfc37e87030cf24bec0c982952a3a367c2a288991dbe047c18a40d9803e14f4003801f00ba496c72b84ad26c2057409f802f03c6010c721936f0a5a0fdc209937f0e064bec0c98e171b3e38a444c8d21105e262a02ec05d01b2035a02ec05d000e496c00f8e570569036600f805d000e496c72b92091da10176003936103aa03640bd8569000e4d8492d801f1cae14f46ca899d1d923c2c0d2935703c21da402e8d5c82f7001c9b0925b003e395c252936f24124d5c0f08edf1ef640fc1798fd681b3001c92d801f1cae3ada069c3650fbd007e003925b01a6007ca46858d19d5007e00f80d301af3b24a288296803f001c92d80d301ae1484894853f0992131c00f850b02f605d406c85a906ca06dc3ef846a82f7001c069914303a903664c9828a81af3464069c01f24f609dc00f800724b605ec06990ff0d0a1a0c06b84171d964d646b5853f06ce357206bc007003e0ad2069c01f04ee05ec003925b01a63b2c14693590a7e035c8a183651ab9034e003925b07e6007c13b817b0ad236544ce88991d6e00dc0a680d91d92514406980d7005a483413790c726ae348474e40d9895a0b6c0ba914301b105ee6ca800724b6129413d936f26d212b426388991d6e0b6c90a9231013a5234325914304de4d5c690817b17ba57ea0bdc4ad08de35fc2ff921902f61744ae442db9d6e0e5215aceb7134109de003925b003e0ad420b93691d96177c2eb82010a7e12f426384c9279a17e430086fd0e0609dc3428369070a35ac4c783671e1d0ad60038eb724b633ac00f850b051505ee07b80f901f605ec7a940e581ca039c80a42359e2e1c0200fc235000e4d8400f8ec91d864d5c6ae4235800e496c9b0801f1d9207847658ec326ae3484252856928a2267444c8d951d6e00dc0a6811f1c8608d46b7948c846b0fcc55f8d7f0702372c11290c6823f3c644c595a51e2101760038899029a00dc92d811f1c863a8c1f995fb291a00c402e411f8ad23c64ad28e12803f001c15a801f0992131c49c936124b6047c20b91291c4a175c9ac82db299e08942fc85ff2bf61c0c3f081910469047e003936103aa001c00f84ad1b2a226475b85291aba4d0408f43958a520bfa15ac01f000e496c15a801f0fbe12b400393610a52075417fcd9511320bfc4c542b5882e44a49ac8d5c846b08d41ca8ae315aa0ad21b0c30d03aa357200fc00724b6007c87f948d0cf21a14341838106c2226c6b7c19119d50d8626384171c1e0d8244dc01f000e52341c0936111360ac41b2853f1c2e365444c8f111315226e00f80071e4252321b0cd6b06c1007e256800726c2496c00f82b1113614fc9b48e171b2a226475b8529023d226e6ce8007098e390c2648d6f06ca496c2eb9361070254e444d4d6fa6c2496c76a8abf0e0601fc6b7401f9b3a13240038e43098e496c9b0801f26c2496c2398abf0e0654e403f828d0bf2533c44dceb7113536760038f191e460d9244dc5d71dbe420c84c8ead1e9e226c84e49c7938e36747894f23800e4d8492d801f8a7e4da470b801e9e430e041af4f198702550478bc7030d0a4b0278ad08308763ab274bd04b08763a5a67ac45919e92b5646f8ad49e2314a49f04f0f9496215a786c18b0312397a785c14d02923c0a776c40507fe41da74ecd7f1b95394674e817f02fa3942729c2091e910ad615a8e529dd71cf41714ed193421b4e2d98ead030e3d3a00fceb70da611ec00f4eb7933a061c44c4ea39b4e3b426bbcd771c8b061c74242ab82de0aac01a4171812e0c9c0b84e1f9d52061c7a54dcb9b9612bc7228e1e9caf105c76585df040e42ba727c65720f9384e4c593e11131357e0be81891f1d15164c5854502fa357a15bc3911fcd0ad615b8f1f056a3c526cec1871ce9036e7568f4f01b63e626b9cf7b1ec2195c7bb4ae1a5de0d3c570426784ce43926aecd5d23ea0e5c7f3499d9d0a3ab432b8ea8932716cc72b8eed1e2522667958f4f0cae3d2a145c995132626644cb828b1339176e07d80db11324e920e9c36706ca074c28882a50b0a176a6afcf2b0cae3d3a6a8cd5920292b0e1cd8f3093234ff46af47279e9605f47ca45db8b6225742ed4545931605f47a542c7a4060d920edcf2b02fa3e0a0e6c4c9097a131c2298690836b0b1c9244007839a192c0ed800702c206d42a241db8996001e00385750949001e0038727039a15d438986a302ea424c9da827b26de4d5c26386e30dbe3f5444f923103b652bc2388ceb0d3a103c35d933c931b05cc47c8ac28e4f073447b8eeb000e1b8c3ef89a088d72644393898c800f001c23548579d6e393c0c58f20800f132c003405d8c9606441c08475086205e2003c1cd00ba23dc2568e43099215d426387130dc61b7c68c936f1b2a4d5c6c48857081e384c6a88191019e1cac0f093691a423a8c73c9363000d354632586cd0142390c675819b0d762a5a42bc1cd00ba390c2ba871326de4d5c6c488f71a32365437184c7095a11c40c880cf0e5607849b48d7f1a423a8c42b405d80ba073447bd3870c9611d49b28431017115162ba8527165e10a42a2405d80ba)) (q (ReplayFast.packedGroup 6 0x132c25084c9095a016c08184f902f612f40fd92db07ee23940b843f7913205344c585450dd203ec2e28e811ded07ee0bd899d0186132c44c8103095a016c6ca8eb726a2053401c8d3d13163a0407285da82f7040c69e80c30942132437195c50e11040e06184cb0a36146402d8d150206529c3104103818634543448d7281cb16a484c40c38a8e016e0728d3d2876057468a84dd00b614642c8405b9a2a0394a1d889900b6053401c815d079634f421a84dd0a5e0fdc11e84bd0ade4e1c80a909920fa422c3a481f70185016e0728d3d1a2a50ec25e843509ba016a072cd151ae6012426e80e503f6146428d84cb1132051c42a8d4b0eb61d5468a844f0e4e132c44c80390a36128428c84dd0b22151408184f5012e03a40bd86a503ee38fa0fdcd151ae60394936844f009213740a48a15113200e442a875b0eaa1c9c08180e905121a92072cd151ae6012426e899d006e07ec25684c7099622640a3885501ca1c9c3ab875b0eaa1d2c21582b10d4a07947a488de8d4b2b8c38d41fb9a2a12f44ce8d7309ba07eca4288991d6e08f4413856f056240549168d588d13146428d84cb11323adc6a5417b899220bc0bd43cb898e551a061c04d0e5201a43db87cb0d49000606180011d0a404480483cb1db1030e756909121060f2c77f40019c423bb40fb80c30002053472f8f431d6a0f2e1e5808b0e8e0302000c0570e5a000438d87430f8203041e58ef08187015c7a38ea50d123bd40a680c28d4b0e849a983d88d133d1c0c38ea48b5307dc32b908b26921ce414383931ab24cec8368183131516466d38899029a00e425e843500b6113c3938591202a16a480e901101d615bc67f94f48b2310d425e80e90b224264848856f08b21a922c8c4351b4e07dc32b908b009a16449c3811e80b7369c44c814d133a365475b805b114240542d4856f0d11016e84c90910ade016a450c1f70cae422c0268de08ba7174c1dc4103a02a407407584090e36040c0f681f91f523f147f382cd28d918862a288990c4203a46d946219ae6137442a875b0e8a0524024898b03f646044ce88a125b6361422781e50e4e1884571c105080a4262450c8a1202a3b6424093089143052414482850c4222842458ef693ff03f49ee875723660a1c99d41fb89ba262c0fd8d73029203f4099875723662b8c99d41fb9ae605240fd80fd13fe04ca6b5c1fb10aa27fe24389fe9a3303f49ee4ce988524ec2559d1c508e12a761428320937b11ec4de906c903f3d346a58f7884031a7410085d688cb1d6477f42018402461a164c2c908c914962928ab3103e2a7212dc0df0349039e073825a823303ac08c4c4382be33a2164c67f05910aae0b682aa97bb1b1ca9141fb81c607ea051c0a302f1237630d88dc92cb18644b242538ac2094a5eac34b25a910ae0a39380877f10ac1df41c3840a070a48bc04f122d129e21784a6970f18dca6649d581be275209ec0e3027926661b88f408aab26644d2855513352b8e143901495072a0c6a841718d22043c0b84ad588e2263c23a8055097d2b0e04c80b494c3066ca6b8107006928ce27c81949443077456181931a96287e1cd8f66942f1f8484b4a1582c206ea2fcd25b226617e41454a0788e213dc0ca49ffa36209424e0c6bf03a500469f1839b00223a3215bc1dd056e400a4c7c4710f2213c24bac1a10479237e6f18dae913713e40cd482f8d9e4aaa3f0c7e1105e281c2aa89fc905f154c2ad8a288fc328cc4ff856114411da673f8649070d1c9e8418e4f20111c067a18f471e9a3c0c27383ca8dd3262c9a688988d13377c3b645a9a02a116480845218a220d9225ed09726b6406a164c6890d1a0b221bdc37b097a0ddc60d44bd86f62e3a235cbe5160e561c62743f3a8a60c4a1dbc3b712ea27f42b18a14876f287c514855d140d0e56a6a83950ac2157c630439598d2158c65742dba0ae0e5c81b42b5850a0a1c56c4297852e28cc1db8a1e852f285c1db89c083bf0e441c68eda83670154a3a83e70365035e9c8865e803f121c569400781ae192c003801f02c20ad42958b2f0bfe12949f3921308260fdc2b4925b1d96514476490ff0d0219e49ec86cd290a0b6c374812927da06a414b802f1316267413a8d9503be05fc78342db81ae0ad400f81610c964f9c909854c84f750d462140d7856a035c003925b07e6007c0b082b505b64cb4a118395263a09ea1cad3612a850b6e00f8161056a14ac20984a50ad2001c92d8ecb1d920fcc4ce82751b2a52144c5817f1342496c9b081e127b235fc1898e111a42372a15ac4cb003d0a2e20b94cf0bad01768d98db0803f001c92d805d003e523493d819319d5007e003805d072a057400f813f00520a2c07982b5016d0a2e003801f00ba496c0ae813f00520a2c003801f00ba0b6c1ca93210e923ac44c5889908d64d04788446b800e01741ca801f2642496c1f9815d027e00bc0f18e29097a1d24018937108d6226225ec05d02ba001c00f82db027e00a4758925b05161512235cd21007205342948dca872b4d8493d42dba41a49ec7219572856b385c29e8ec2851b105c894428b9cae0a3405b405d803e001c92d805d270e33aa02ec01f00ba4c74003925b07e609ee08f8a9884ef09dc530828503b509de46f8726823f237c5ea8b8680bb001c9b0811f03aa017208fc163023e0c4c764853d26dd) (ReplayFast.packedGroup 6 0x9de21193c684d318cc8b74267935e273ca258a0e84c3557c5a8425f98662594590420d8c6655ea100d245097507f69c380b9013611d20fdd5dd131d0776011802102e6344443e41d3809e015423841cd91f211d20dac3812b9505ee35989208237066c192819481d345cc36b885d1f96429442d40dba3162dda02dc36f06ea2d4a000c00100b6036c074817b0a321b8c0ea8cf70d021a34419934f06be4dac17040e98c061c4c89940db8e22017204fc009075e506c7158d2b1b1e16646bc405d847a0684480405b8002016c0e985431b861b8c365851909421a8c37384c7013e03a495d84cb242e01740758e210a3612b422a81cd036a013c078826104ca332c06780cd08da20140f285d101b605cc8be80f71b1235fc8a5871b0e9e1f0438086d3023506d623884f5036907360ea800081b7264c2568edf01b63c5402e41b58c9e263c2388ad508ea0fac0fe835f06461dda0b8c3f71e6103a602d80010dc603a490781d481d3016c0e980010a86370c26586e31a26425c70f87e0813f082c14686ff0d7e16ac0da869080bb42647548f4b030e3b7a02dc00103a6146c28c805b1996080c02780f1100a0174a4285dc80bb000402d805d03aa0984163405b80b6074c3898001013e11c41f5828d01d2427484c856f12a103a6000847107d60a342d992090a95017602d871323a2000404f930300b6074c3898001013e115426e847109ee0fac146805d0a95030e1f28034813f016c000809f01862aca04fc00100b6030c02d8ed5140d016e00081cd00b6099c04f9193058d016e0e680010a921c4c02d877b01d2572c29289a11d56061c2658f4c81d30c9487891330711016e0e685490e26146402d95cb0a4a3e5c4d0817d269e3d3202dc54b039a00042a487130a36146426e805b01e6481441681d51b8e0d9c016820b241e564c0a883ef02e2047c02e405b81d244cc28d8519095a132c264817100b6149472c847b1dfa3e5c1ea8f4c839b00042a4851b0a32073402780f11996201410181dd06ca17740b6932283bb00040e6809f0b1a0b1a0e6c00103ba15242a5877b094207340a88ed5113620bc1b241cd89a20d8c2398327113607320eec549094228cc29081991466152425084c909a237941b141d3800205ee84f926d232e14ba0b8c4f902e2570a081cf4d030e3aaa074d37f098e1522072c25f04d21842061c0cf03a9017690485b324de3dec2328f988083185c02040019a2a00042d88001082e4502008c3fb078d000668a80110002017406184c9098e529c07286bf05110396000801100ba030ca5384a1082e4d3c26e84c9105e131c2568097086a4d0c0bc94ef1b6e03dc0838d5b1af638c470e80e927ba01240a484010eae1d6c3db914b077a07942c5869c818749b48bf405d8022000420b934f00ba132426380c3082e383c9ac8e250bb9030e02e84c90002131c2fc851b0942004420b934f0d7e20bc061854b0d961b9c08786912a7605e43248647013a03d4a40835f041a0e1c17f89bc8187150c1b2405d8a8e004402e88e50002105c86980810bbe1afc0b194ed269e18ac2a486e501ca49bc0508649020501762a38001082e434c04085df24b61afc0ae806d29da49b4008862b0a921b2c372810f00ba18ac8ce8179121e0ca487b9385157d017635f83250ed1004668a800100ba030c26384a10992105c008817b0a961b2c3738e0f0b561afc0fd869082f713341008a828187017426384a10992000420b934f058101762a38001082e434c04085df00ba00449a7938702c649b422885490d962b0c2db86490c8e09dc06141718a4a38ea02ec0011dde0004008817b082e4d3c16684c709ba074c8f68d891b2a38840b881dd090a22e402e41d3800200440bd8417269e0b3426384a1099213e469e83cb1c1e074a1e5c51b0942105c541918710b211c40648c9a859b131c25084c9082e0b062a189c10513175c315828a82f700040bd854683bb05c424381dc82f7105c869815d02f507760ee8a1f009236540b8848b050e0a241cd90cb1d1900460008417269e004416084c90942131c16692db0a9628cc36586e70d2207ec2d585e100fa02ea166c4c70942132420b854308a2270414542c1882e49b486985470102057422885df0a921b2c56186490c8e550a008c2c1002200047778417269e146c0ca82cd23da28820eecf611f063a140ee8f2a8583151c000841721a600440bdc163269e10d48f6817a83bb35ac80a4011800213e40ae90d307960b0420b82cd0022064c0ee4011800213e40ae90d307960b0420b82cd269e47b400842cda69e12b440a8f831d0a3cac6d085da8583133439782cd058247bc2fe92be88f715bc61f89c48857024408c43f7830e3a3217fc1dd04df391479542078ade06920fdc207036905ee26e817a80bb0694257876705120172008c287050a00420bdcd891b2a05c4910856f034a1d943b38755236609bc42a8f530db239920b8cea91eee40544ff8f948207040c5258d768207267c2aa922081cb2394a6140c3933626542408d5080b71f8440f400180b6030c26484c7099605c408184f91a7a345425e8139094212b400092db08e2039441794fa81cb22640a6898b0a8a1ba407d85c508f63bda000c4bd095a13746ca80e5031a047c00040e59b2a3adc4ce8899029a00e44c582ff0bb615bc07241718186))) (q (q (ReplayFast.packedGroup 6 0x323c58f8c31093633b212fc2fd07860bdc1f085410c66097c1bb849909790bde1e1863309ae45841b7844d05ed0f0e3198c610d620f0a277ccdd0973151425c44d78c7e135a275c63f089908061da82010c3d135e2268c8689a30d0c329447f80e614fc11e444d82ce108c2b084d087c3158c8b0887310de1e0c8b890bb0b320dbc2268b2a878725fc3198b0f0dde0dbc3be9149217a11321bbc66b195e30d42fb8b24863f11f421f4315867a0dbc94c42f790e621bc3c190bb089a2c6211ccb132a32309a110d4c9241106ce332831e80ef157c8b7407380e601dc60c41778d62157c90f407380ee0bdc11e81770dd601cc9b090c9036633140319311192e30bc03ac16700e906ce9f7867907061cac0678ceb047101ce11e817700ee01cc19e83c307ed031e74c817f1f1d01ce0bb807705ee08f429e836b0442001c063833d095a01cc06592db06ca06cc0c881930fbe135490081d51fde3fc47ad8ff31efe40146a941b39d1e259c0bf8e771f1501ce32584750fb611c4706807321ba020c042934724320c4c1bb83650629031e29e864b0e560bac35d8585067a1b3423f80cb018e4b6c0c883650fbe135c262910f21ce06cc671928483671f7c1f083e703661cf451e85312b2908866608cd70442312223fc64b08ea10c43ed872b06ca11fc0ca93d9090723dc3ef447f8d76161454b815109ae0c342988f2d2402075446943f7971a0bf454e8cfc878722b4653417780ee05da1bbce411a05010e2388043032905de6848cdb067a059c0bb4239819e41143c884710472437434184db27b2065408080a280eb0dac03a42398c9e033c82287db0c1a54ec306864f2192033c0ca93d9271601ec1b293ed0fbd05de0bb8cc480ef08f417b807704720ddc29e86eb05fa2fe4003847e86ef08e41bb838306a60bf46008be5181628ac24d885d1f9651ec0b294b286ef08e41a982fd17ca2d5496388650f06564457e423986ee432411c837726ca02f486483c307ed11feb01857687ef0d1c17e83f706d62dac10e8637050a475c8f243c38a7a0dde277834705fa28ac42e8fcb21ae0ddc2c8847e86ef543461d423989d60bf2110c1670a9105de1bc817680ef08f41e180771986305c1b583f7194a33640b3849b00ea14f462540778786306c1e1918f05ee185c03b8483196501de03b90c904424b1c42e90d72a1a3372110c221187901de03b822116f901de10e837700ee255c11c43c38bfa258c5ff837318120d4c2af83c28bfb185caf745f98d620dcc8a645e38d2e2fe22dac6b10abe126c2f1426184c2557c5a742618d6247841304239868e08741b6807719b2256411c4077868e126c0b38077063915565bc859b19a509f61e9857d0936466446385d1100602f410888290aaa09f2268c33d0b6a44c4268431ba3820dbc03b886d22420c6a18fc6710cd619cc18f853888d30d4c07443c38ffe217a17bc2f708d230641e18c7d1982196466b43c387860e0c3958cc51902260c66d80bf19f90f0e66285f907862dec5b288f5017e2e121e1c36d078517e6395836907862dec32c8b6487870cf410e8c8119b6126c0b383c288d311a460084ef85fa185c2418cae89d70d1c4a3894304722dca241d50d233649ca234c46905fa185c1a98bf1088a302a234c2fd0c2e0d1c23484451456217486b847fa3b62caa234c34718d2088624d816700ee543205fc3d30c761ad42be849b0aba108c302880310021f6441487ed08d2118c241878d09d613bc32a847f0b9e2f343908bdd0e86088405f458da0a2413c2708f6885ef0bdc2c68c05196633241a38cc30bfa435ca86458d8bf232c46358c630c7e300c1bc86b30b1a1bd22fcc5f9195a2ffc62f834701d117e630b85f917fa45d45f545f9868e17e40748cae8bf30d1c62e83790d66059c31042f785ee17e46428c1d19be19662a286048bf3463c64182fd0c2e111466e43f786d6561217bc2f718320cf463585b50db6336a17bc2f707ee185c31995ed23c245845f643f797de30241a985f885ef0dbc1a386b125360fdc633863f05ed0fde1fb914c8c43185c319914d249a21bc3348ebe8c0b15742cc45fd90ba28aa2fcc6b10c7e1e122f8c63d0b510f0e2ae8ff886370c6ca8043598c560f0a11cc36d04710b4e34c83590daa0b4c42e85f1284d177e0ea8dd310fd1776152835d291257640ea8e7c8bb757d4423915a8ba3108c89a95d48b8b02b475586e31d290f0e1e186a7295d16de438886f2542233a2d5c4290cb116a6a8c8ca32529168e41f90bb0efe113218fc6c9063d16660b389608b23126cad0458da17a54322aac1cb0b45152624d80748a8b201c8d2950c824f1454093452f90ae0e4c4b34525a1ba1812290cf3d02fa3e3a28dc6e30fbd14666f8817d05fd1436142897889a30dbc76286f2899b48f4ab19518899346944348a2a897b0dbcaa644bb8f9a05fc0be8e54891730fc7cb44858dc611ee5ab818b0312396a239cd5f09963cf2236c98b02fe2672232cae50331114e74b905887ef185c97143bd877a409c1cd8ff287cb19ec345904700110f2e00483af08a50f1e3468cf705c50ef61cc83971fc509367f98ee1049a3f321c8c66f1fee0e3480143279cf60e644d142ff85fe3dfc1cb8f7c85ff0e64a9042cd859a410c1c89024859b0e341cb902e8583040401a428da36e4c22144c50d1435) (ReplayFast.packedGroup 6 0x111449680ab162508e61c0872b04720bf412ecc610846185c3618b73197a2c941a98a2b0afa55ba11cc3810e560bf43758b610c2e0d4c0318a2b088a315c4328b6318f22c4c3c1881122d64ecc11c85c9241231ca120ccaf18d20e043958b7919a62cac336878b09f501de7219451157d00fe01f8d09003a090401f807704ba0a94a55816504c211fc63142618482007403b803f04ba0a94a55816518d6126c13b82a50899097601f807718d60984631825d1775098603b803f18d60074120823d2be21ac424d8bb118fa18ccabc957b246e059420f94ab18520a642db853d18b1090601f80770e1608f41208c851a0e2e443218cc90d8e0a145a181d50c36084c6e985d08483538c635824118c62dd46608375050a1bcc439886f102245c44359559186e14f46464241a9c62ce4120425d86960afa120c3b1162900fe03b801d047a097413082d304820a94a559489066e31945938cc302ca108c312803f191e18d4143804108fa14f461c4241854a52ac0b29489066e0904aea872310ce522419b835994564ba459e4241926224cc58b8c7f0157189424d828725d2219442e878310223f2c2d3947b0bea17b441b824122d6197c0f980ab081206745c542d38b6a11a46304261803a09741be822300ee13bc9018367069a059491293d1053209845de8c65164e108c31290c1060200fc43288c1191e1f4465c83591872456c6614261a44a0a64363849b05a6575439188670a1a1ae413042d389362ecc58b86250d720b4a286d2e915dd13be03b84690b6a2e9c944885d214a0dcc8ac8c5e84bb01dc2778cc719061574aea872310ce2d0412e8b8e89f70dc431e929489df16d423484ee84bb108c363862519c209743338803233113be5ae834116190c1e5c9923884c3219c34c92350bca19da12ecce10cca438a03bc07719b505de5bd8cdf0a1a335a03bccdd00ee05dc6348261256e09720bbcc6906a605dc437871d10e6204431f82fd044347a45958221199905de31f878e80ef0074385817700ee0c1c130c63f10ba42943c74077854a308c62e8353258e1ac442e90a52abe2d7c1be94ab294e01dc1b98e9e82ef337438584ef09f60da42a2886f0e3a09840bb8bc084c309842a2c63f22ad13ee1b9830d1df640ca277cc6717521a6427d954e899b1574363863b04f911fe6378c6b16911136a55816518c6126c63585350e4621d45a443b1869e126ca718b6523c2084c140887310de1e0c8b885330bce09040bf957a86831acc51f425d9632097492b430786a64ba45158b28860b4ba49638b06857f108c180829b169221c4437879522e214cc33382bf02fa48e2130ccb510dd08ee0318c308433018c62d42158b9224120bbc6e1178501de61180ad161d01ce995807b08c9007611e807304be0074001864b0a8207f4383936103aa192c2a0925b18261c0c1b4807717c62bec2f88b5280ef2f9457e82871791000e00e8c1b047a01cc12f801d089a01dc57b854117be02b448589090d8a11545ff834f17fa107c29f8bf302ee033c32781fd1a5a392420f834f0c6602b4313919f0cb621cc18383050fa21f9caf092c90886085410c83b10682000c38b417797fe2bdc14385df169d01de12f823d00e6113400e85410a7e05dc32781fd019e091c22a826100ee2fdc57d8c09092e02b42af85e92172391c40180e10fa20314af093de80ef150429f8177019e193c13081fd0d9618cc03b834f015a3a64755835f0abe1b9c5fa8d2f050e3a142fc8873214a0dcc3c18e9f047603940db8441085e1aa4603426197c22f8c3199237083611d20bbc1d508fe09845a98bf700b63024320817684c31ac4319807704c20a1c439901b0f06157ca8c8b5088ff07545f08af10cc6157c80d444d803a300400e8c1b00e608f412f801d0a8211fc32781fd089a302c5f18afb0abe0d3c2e2447f847a01cc00e847f0a821ac42778c0924fe1332277c6b10c66098443987830c6607543718be500ee0d3c14395191fe6157c5a840778d622be403b8af4889b302c2af849b089a17e2266c55f09de2d4c5f184cd15f513be3198261089b21bc8b891c917c909a6358855f04d10c763198176803b08f412f8073089a1c1c9b0925b0a82007418e833d186a2c9427782fc863b32ac19e8b6f153a32b200ec7070c961504381836924b64d8400e833d02ce176417e831d0f4a1e9c88e87230b221e1a00ec7070a824d8461d82fd16f22cac9b1801c89df0a1c25ec21708661df47e590d72141113625e823d00e61134277950f0a82313a277c23d00e612f429f8ca889af21bc8cf41b3883e17dc1a181b2897b08f4039825f089a115417e863312fe2c944a38943067a0dbc10b861b050e259448f85a30bd61ebc1ce865f01c607e43d0444d85fa150422644b986aa333a226cc3b19ba0dde4b28b2a84bf01cc11e825f06ee1c1c92d8c1326c2302c5f88c012baa200c414866d16a90f86439919e86ef097c1bb8bef182e2ffc31f86b10ac61bb44379171143a30221bbc25f17e2302c60d84230c6a48dc600425f80e608f412f853f06ee0bf21e1d3a92a310dde383925b26c20ddc1e184b90aaa32ba1e1c3c31942003405f8c8a87872d9c643859b19210dde383925b26c20cf45b18a9d18f1097e039823d08fe097c2a0837709de32a21bbcc6518da2c5c61581672a16164217bccf91932)) (q (ReplayFast.packedGroup 6 0x1a7c08b8200836f3cac6e18e5e834f456c67687cf0aba1e545ea8bbc833b0bdc6524177a5ca0bdcae38177033a57542ae880119da1e545ea8ba4833b206c5de417797322bbc5938b091662045c23e8200802b08f400e800d000a00540bb83950a8214fca5393f108f505de41d81d5061a0e541de4127824e15842af8c5e824f319c2b18cac824302e41fe80ba8157075484f8126802b1b8c0064005801a00740218255047a0074006804302ee0d74a4480050a7e08f400e800d02de0594359835d2912075415285412bb2213c2e082fb0156215c9ec8a671da64cb436f8dcd00da36540ce801503220ad200ac14500da020404184551b9211c400a8121200a00cc0d381bf07e217842d68d21036e09d447541b78e5a1c6c3a18779018a0744763419d82de0a9432083752abe21cc4108783223a16940ce80bd03220964108910c833b05140368081010606dc22a8471002a048480281bf0bc2348417e8275171654645988595163902ae0ce80aa85f70ef441c8484856b44349e886070c1e0484237400583aa0a941ae85412bb24df4199832f0a7e1b7c303860f04520da40e9846f0a36048409482b5000a0afe0c0818b1cd10ad617e8287050a35c415a8ad3063a2b5a090c1510102057c09082dd006a07141f391f682ef05dc12ad57f25b2095495a41778a7e05da12ac1910fb505de031835d29122b7c2a0823b163e02b41a785dc808708f4006801d008609540bb8360833b0a1414082bf165102ae055855f03390b4e5968bc7187a12e464c4255847a0074006804304a909863318b0484ab08f400e800d02ee075412a8260857f55f41408b2284c3150401f89c709fa15da01fc1fd0c8e00fa12ac325061a0ada110d2431d0d08560cb81250a35067615a8b70815735c45bb4043833a150436786c10dc6010c9c394a7017657643c8819500f619fc9c540438dc605dc1868541042a02ac11082110c0e183c02140ab83aa02aa0cec647061a05dc0ea819d0422183c37182150156010e35981d5061a557c0218873223a0dd43208475077a02f42af8abd04aa09620cec17703aa0c34323854103fa1b8c10a8221015702ac0ce855f0779088635981d52abe21bc8b8822084ab0a14591423986960d3c57540439df6010caa5834b15cd088629f926710ae146c140828502ca2c6c59494cb160908560ea830d15be018c5ed8fd90a7e453a0cecad916e2512c5a240ab95b62ddca258b468087557c43b87b106ea3bec430839d1ae22ca201fd387294e010c2bb400d803a08f401f80db07021cac0bb800d171a52343758063167e0bf467e8ca706e218c42d48214801b007401f823d01b60e04a46817727821ab439586eb00c608840ce83530c96115417e800d26c62b745b988f3145602ac43281650f060f24108826108662d6a0cec23906a60bf45158865223a20a431e8371033908e622a897306a60bf49b18b35197a25dc0558a2b04260952110cb7919a618f41a982fd165632541b884fb0b521e243928c3b0e3a2124110410d81b600fc00e830d021a14c411c836702ee48040ea8b4d06963f6211cc3810a620c34123920103aa392a086c23d01b600fc00e93c10d0a0e0462381650d5a1cac375845506a60d9c0bb832d04c24a4c086823924e621747e58b5b083e169c5b9423983aa0c3477d8b771ae23f62086c239057e31145d182fd001a247408642bf86a6188c20f92c710ca21743e888291f961f54a3d85370b4e19c424e849f0ace202c15f863d0fce087c10d8719009a012c8c242bf8b4e32f211cc3531df60afc17e823917850afe66891dd177d098667488f70a490976313857d042618f41e1424186ea554c88d91ca81b7007401f80db0e1605dc90081d52036342466d855f1989036e12e801d007e05dc12080db0b6a2dca120c6b3147e0904595425d8e1600fc00e8177171e0bf41a9835910ca20440ea8adf003a185ca9b85c90f3e3fdc192825d1315036e1b980da848316d4120425d82ca076c0bf93d92b523a1212ac8650f06112a0bbc37d019e05dc0eb424184820d04591424186a6184c51540db96ee2dbc9cc911f0d62453406d419fa78a0c120bbd09f08c90106020801d033e1c2c662830d0a6240f42af8cd7178a18cc1308176833f0104684419d850a073c12a9185017a29e2086c63106020a6c142837121d6073c2e785cd23b20bec3cd821f223a09540cf819d021908e6180828506e2073c1ce879723b1010611c83530d6609742da8041057e09045db42bfa51221748528277a33e0bf2130c37306fa40ca12ecbc306a61a6412e86b306e65544656425d85fa1ac434c835304830dccaa842398e160d4c1868bdb06ce40aa020c699177100fe00e823d007e0e04395804104724d84662920103aa090466b8c7d171215741b88ffe8483336c6408cfd167e2e3436384230c36266211cc6eb19b6331417e8c81167e018c24d855d19da329c10ac53d1899010601f823d003a0e04395823926c214547ea8903066e05940b7824104ba098463082fd197a25245928a2b0c6a0a1c4328041102211f49d9916b186a085465b425d85fa1bac6348b2b00c60a1c64a8635066e010423e853d1875090600e803f04720d9c7ea42398d8600fc11e801d07021cac1208239127208d419b816504c209745b88c5f19762c8c21186251331098617e8617001a) (q (ReplayFast.packedGroup 6 0x146c021816d02de244404e837d0322367ca52830d09ba075442b8d891c4204341a581af05560bdc0db8220813b140402a896703364f4401a83a704d60e4c42b4083802a1c2c37187110aea14fc17380030106529404e85008107005438586e30e2214fc041809d824a146c0c7896728f20dcc0314083802a1c442ba80030a021c2c29f809d27e204d4097812d042a065435f808300624c4c1f7409d861a01dc00a870b0dba1b7c37186cb0e2215d42b482e70006137428d80431c420a2c0d782fb04424d9c1558efb295e027435f85d71d1607e417e812704f61eec32b87f7091212f4489914a813b4d9c0d7850100aa137428182ff0d160eac04e919d0142367c17b80e504e20c72173c01505cd0d36200840920fd0d0622e8ef2863f46fca6f840320f50c766c48407024e46fc3f88755063a0c7c78f81eb1e350c7e42a81871cc10c760fa89c303d2215478e4309880e123c8d5812685ff4d9c47f813902f10bee1c381d512ce215c1b98ade85ef01240238eb885cf1c442a0870a859b0d3457642ab880e1004824428b82aa053479b40439cba010a112c1811e11010e0218f3483a307440c0818b1ce10746748817f1f1906de18491be835f3cdc0c38e9283570bdc17f4043830e3a42002c34b000900560218003002a1af49e0830d0c9654d436686e30dbe1b740d5953b03aa50920d5c0150006010c0d586bd026a23dc28d41ab80061b3435e80152782128402186a3055e06bca4f82ab03561b8c36f818f179e140c49e91a305163d4470141af80061af400a93c1008606dc35e8135061a192c36686e30dbe1b740e8953b0b061a2c0d741d18dc61af409a82e6836f010c35180030942005418686bd27821b3437182ab059a06aa0d7c1af1a9906ae2a180150c9607f428d404380061af400a93c106c6010c09a864b293e15347a281910905010e00180150d7a4f041b1949f008604940c7848282ef154c4df4117894256b4a934015802a01063838974802b005402086eb2c062ed200ac117061a1c1c02080032a6a1b8c2a180151cf1045e00184a10e26145ca9386bd0086049402095350a7a045c0c7872b222e136c3498baf05fa2d2c5ec81ab1745045e02080032a6a06dc1c08363061a001415d81d10a61010602086e30dbe1b74112811707021bec00186bd061a1b341a583011bba54ea08bc22500821b8c00186bd02ee04d438382fb031a0c341a583011e5a409c76d81171c36068422e8c5285f71caca9a86bd157e01fc9369544844b010437180030d7a05dc09a822485cf0c3417341778006128435e81770557049427e850282ef010437186a30006128418686bd0d9a05dc1c082ab059b2f3c9b3858303923532155c0410dc60896001830d2a6a075428c417780820c3438385430dc6344c70d404186ce0bec0bb80510082000c35e818f0e0a181c19682ab073e1cac347867f024a1c4c2b486eb09ba15d4885911709b6153421a830d0696580c166830102aa16ec81040418696000c0bb82fb031e049409c8713061a1bac2ba804100061af4395830d2a6a128427f822502f20fbc04b934712ce08841c7885685f705dc092830d036e0e041b182e786960c0415dcf8502fa3cb211aceaf02fa3b020dbc0030d7a1cac38281990c0e353c3ef83631a2a0cd4885867f0d1e445c26d937f0a9905de38980030d7a010c0bb83810df60d8c09a81b7046a025c4b686bd2bd2140a11ac6bd026a0d2c1b1830d060208820dbc1951a9e1f7a09ac12f025a4b9c09a4177800654d435e872b157e01fc2ba9544824f101c289410d9c5a0b9a055d3d126cd005600a8b9e80ef0cf45704043851e1c4a020d603057500a682e84e31ed900562b48e191741000e00180150082010c01485410479010e001804100520432020c1a1000608f4383810c802b000c00a81a1047a007400687070702450c11a853f00ee15da014c52905f9005608685690a95001619e8353172d000e00181a10081000e0d08015047a00142a0853f0086436c09381a1047a010c001853f0a82221c0db802901562edc5d385db173902ae91b95f708462e6a014c0291655000e1a581a1047a0054002853f0a82000c02181b702ee045c79e8ecf0156357217bc17f064d0b4e31685aa856b449c25842758ae2415a12ac64d0999092e2c785d483a30bf45a581d1172908061fb8c18801b08f400e800d07021c1ca4641d1868e13248f241a789be139c7b5419d8c7e1584aac872310ea45720bbd4ad18ae108c2b0910110de45c4299849b191500a60148b12824f0b4c0bb8c75176630ac58b835518b500a6af88b24800b08f4006853f0a8200140db80290846049c31f9237164a0bf42ed8c34824f06740bb95c7024e0bf40d38c4e824f108c5938b09167a575431a831f100500a600e800d000a08f400a85410a7e06dc37286e703a2320c09393f101560484097812d1d9e020c040807b028a00c401780290a2a03541e283ed22da07249dc8d9518f6015c4c285e11a42092c23691c683a3095458b41b798d206dc17e85db187506de596820103a1049e12a81b7024e31545d68c25215a4b5c40041b78c6609d40db8c211736157c08b8f4c836f0a1c13480ad174e045c0db427598a257dc60f425596222c0458582691619080631f8b2916062c8420e86b722c107465948ae716062cc458c8b2108fa) (ReplayFast.packedGroup 6 0x197208ec68b0d02140c66a8061001200f42c28587139252f41c793d707a21c6c25587551aea34646c5409d88f602162bb809d0a9e02146e18b330a7a508c129408589062f5c232838f010a006404a80190112508c25680ff02b20ef42b486810b0a162494b870b027e4fbc26e81e301a902162328483071e01842b4811d0a7a1a0412980851a9e1c2a042c4350d161a042818cd50ad2180c34686870b0a161c33d8455242652f48ff808527aa0c7a129c68b0d02140c2c2858704a5047634586810a0633541de8009007a16142c392db0fae1e440ca84ad07ea4f5c1e884ab152603446a0409d8aee1a3404e8cf70ef60d9c166848e813b0f942bb811d06c2153421a82e90ad20d94305868d066a0184a1983bd001200f434085830b0a16242eb870b07024abc0f1942d1c2a34d403487e3078600241d78991074a0eb422e809c86c315dc1b084a58d02180c76a87050e150d862478576823b15dc2b4858903860474345868105d2140c2c481c30c06160c2c285d70e161c1493783250322361c00e94e117a20d841e1411d891e343c2c185850bae474c97d8085061a0ac49c385850b06175c687806128660ef4004803d0d021a2c2c387911a6a0fbc39484ff18ee1d2cac188a501ee04746c5448f8d1a1a2c34083e50b0a161c088850305ca094e0ca879107ea0f4454f825300c5027e2c285830bae2f5c1de8009007a01844bd836123a646b404f810d1dd1122e104930a859f0b3c1b3447b879611ea242c5830b0a1212244c5830b0a370c242c5d70b620bf2241c2cf25fa310a23fcd931b7111ee1f2854c88db00246cd858f1c0511a623481f903da36a2234cde903d636e21fec0090b060ff2232c5830b120b5c0e4444d81ee04fa225c3b71c71002e259800a873337541cc8e068893112454a4233801200f46fd8d8307ce347c6cd8dbf1b5a100c119804b0af111261cc80090b06347c6cd8a6b1c05111600483af0bf61624102887a88671a341718ce487fb227444a83b511150fde1e8899687db00241d791371a3e1cdc6c143e782aa37ea089cdfb1c06044c6ab43c38e9250cc1de8009007a12ba1c7c38f211e07bc6cb43bd801210042018e26876316145068a0b10a506ee0b080f3099606ea1d6d4011ac50eae94b891117950e9e2ac855b12450476259811c874b34cc0be8d30872b36340bf8d2884a7161c2c2879107ea094c549438fa11e36ea129c0d104a6350a18fd1d306c20c7a06acd35001200f403080d509561d0c7198e2726e6350218fc06100120ebca0d803d1716389c980831e86c3012c0248d6886bf349c0c58dfa86b30d0c25e434d804601b4094434b86860d6c53f42fb8302062c73942e79afa20b2166cd7d25f60b8215fcda515810aee6b3817d030e36443bd8d2e84530d9416382a529563b72113c365058e089c114428b83f207ac0f88f9c84eb132c252426b82720012112ca4b05f906ae18681391ca105c615f8fe082730c04534413584d65652093c6b315a104860c58ea6820b14846af828a8207040c53e40c7820a031a086cd8b02fe349a081c167156d00fe47e8334802b345c0b7803480070c340014005844a0aea001c003002a00144ba803f0a7e4fc404182ff06be049c0da81030242033c0864121807e0054001800512ea14fc9f8808305fe0d7c09381b502062acc2bb410d83aa0ada041c541294d00fe00a800512ea14fc041810d138e3e2424581ab0a8200fa086c97500060054002853f05f5020e002801500061af40da81350106271a081c103035605c2082c181031639d2041c35f00ee0484290400586ce04140028003002a06d413a8125069a020c0b2818f031a15dc559810c81070d3400a8105024a0bfc0028355000609d4041848a800b000c00a8105027204941b180050a4253ec117427586ce0414092801505ce08f2082c3670006005413a834d09ba0b346c4835505fe430c07982ff0a423dbc79e8fb119e6012442a81f120b641343ad80eb020909d600a800304ea0d9c00a84fd059a0d2a086c10d06ab3e243bd8170869b0d9c1a64083827201440da85770a2e23ec0d584710a9a064c04a844f044e020a13ac27505f50d3600a8d5c8697418482f831d8ada08f2183d5751bd624f217fcf0d045d0bee9d5812e85cf0b9c0c482f785564182173cc111e990aae2b7905a8517060478942758a2e15da096cafd15ba0c8459a41218242150c097812d00f6531a138c449074908869d38220821b2f6c359810c845308a41d6426b8302062c73542258312089210cd0550ada09d210ad36305f9030e0e980c308e1078622e930883bf0c045da410d9df62f6c183810c835706ac77d41b78c5a529a0d7c4f509e106ae086856117b5049e192835e821b0c045d740d981b239340bf8f0481b3061c0be8e6681ab1fd4396850f0096011c766409d891e101c1a6402b83c60784015807d01a9020e2538034802b027409280150e161b8c1738083294e370c1868518813b0b9c04192db01b1020e17380150e221c2c29f85750dc6020c04e81250a36010c0c7818d002a1c2c28d93d102de2984001810d294a442c91281d50a5d04364b3870b090a0c34253810d08ba077a086c71106e6086204ec0150e161b8c388853f013a4fc4097909f061a06aa04ec2e7002a1c2c388853f0aea000c280805501061b7c37186cb0ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x1444092886510ba204486b814f02ae4d8c4354157aa1a2fc20a7c64b28c612fc0c984748223000c00e800d07020a94395811102ca240c19781992406515c30782268223107c088814f0aba176c592414f98c2126c1a9819e824b28ac1ad834715f9044e08982fc823b107c2d3859102ca29ec4818a632a322962089c9a10a9a2b3c55b86170aee1c2c546927310ca21743c188111f96435c0898aaf09421af4147929720ce1a9c08e8a6526aa543453e411dabf254dc54c93b70b65044e20f85910b4e29f40b2890314ca546452d408382ce020a088c353250628aa086c70b0aed035651580d52b190406b018aa480e74b6c039819881eb195c40a40e79b86271a072c00903aa088c07282c681ab0d1c2f140d1ac06329a05ac35314b902960318a12813f0024a79409d83e6092a04dc6410481020e19f831a80ef01dc67240198c6e0062040c33b123d018604d827080bb186468040598d42388a00cc36d2245002e0d08a1080130024005805500a21a04345892716fe0062005c00900da01ac010806f00e2002c29f8541069a02d41fe941103ba3444001835d12f9002e00480550d161a044938051001615d400cc3d11291002e3018009009e182402a84790d161a04493856900da008c03886fd0aee14ac991853d1a8e503c06881dd01b6223a004c00900c2002c00486810d1609d49a7840f28761422005c0090032002c040805d282233dc1e38059078e394c030400b8032160c2c4933101061a34171877b270e50640058d4d13b1002ea0c860b0d1a0ccc1048f4919ca002a041c009003202043ce8082810344e4030d403047900662c1937700ba018400c844880c34ddc02e801926ee0184346805d05be3534004893d1ba238dc7018e2b1b463594118856f031226ca030c05d26ee006402e93770012182c34682e300c20ccca0c8ee91c6e380c715856f25e22742030c097013d0176004879d0012017202ccd4d1dd2269c7018da3046e34aa00cc68d0b06162403081c88017508402c40098012160c2c2800b0aea00641e580810996029489c809d1c7902962ba8399035224ea04ece2f1a5e1ff421d811081070aec9fd40818032002c2ba8c1512010066301800b0aea182434685830b12020404184cb290a4b9c052933101e60b74ac5851d165e027400c40a58aea1212041c00b0aea020434685830b12020c99882e3060e002c04080830b061624998868d05c6394a041c081001615d41cc4081801615d404081a9037624ea040c68d0102370c2a082e706cd02062ba85890102070c49d40818aea16142c185d70b62240400483af270e1e4404080a501060ba476a819b057d02964c883ad08ba0e92040c5850b06175c00483af1b4a31c2030c44505bd01660048dfb1aae360c69c84b307a9002e005853f0ad200241d7868d0b0617ec2c2858900b215dc38386e30bae08b4052942300c24cb49f88a67010221ec16e406180c216142c185d728563ba471a8e371af2363c2709180814b16142c185d7001250440898ee91c6a38ac6b28d2b1c6e01841c684b308760b641d840859afa52e202cc5410a7e00241d7868d0bf616243eb94a7017601fc03e8ac510f6122437195d9283210cc08940198c061a0437e844a80170ef4042800b00b204340528917020203d4052891700320224092868d0b0616240738bd705ba0cc406a40e7877a029448b80e7020103d608e80e78c161a340c1832d25f10296a1184ad00320024304860b0d1a160c2c2942b0666029407a85d719ee220c8e992f91bee347c1f380e681eb50aca1184ad024a1a342c18589029e2f5c16e8bab066203d20a7c60b0d1a0ccca158d491a1e4be411940d59dd2035208ec39723a9040600483af1bee347c89b8d390ee637fa07ac4691dd2002471580e71a5503567158e370232351202cc00b0796021400483af0d021a2c2c185850b0e3354281810d02ae053c3c883f507a203544f789fb14323a2406883b3076a350469f80591a8503562c385850d161a04281810d010a002c0ab814f0f220fd41e88cd500c20ef42b4868d06be4ddc06a8cf701ea475416e897b05164fc4256811c81eb33dc346867b04124c1206ac5870b0a1a2c3408503029e1e441fa8009075e10641e88cd5284a053c07a85890b0e040401a8089077a057c533910911e212b40f280d482af33542b4860b0d1a0ccc97c83ec822309ec620410d88f6002e042800b021a508c0ac81250a7a0444a068bd28223006404a8791284a03fc340868b0b0a161c05d807f07de13fcac1410d8016153c042868b0d02140c346860b066616142c393870f2206541fa83d114aa265c5548a730696059c6c1409d9c0e06046c8400b810a182c34685830b0a16241f2809d05d25064199854d086a002c2eb933105c6210c6a689d3139a0ce4236400b85d25064a12806105d20ef40048d0f273e055c7748e351aca002c6c7409d813a1dec0429425010a0274086868d012e027c22282e2821b4bd4a12409fa5fa02d204ec0850d021a2c34685850b0e506408882e50a061e440ca83f507ed02162bb8085013a027c1d5810c823b002401e83af0956012c23f93ea821b182c00c8609014a3494163409f8aee02740428569094a0f2c2a684ad021a33dc245809e821b33541de8009059e04740868e2b1b1e566c695410d9dd204341ca90ed1aa6) (ReplayFast.packedGroup 6 0x4b6c28d41138a7e062c17e86330225067e1428d048317329458f815717f5056600280030056150429f835d2912056408e8063030239bc0ea821502e1060eaf2846e83030594a65872310ea09da0afc72310ea467a0acc005005614fc001835d291232a45b583750d66554c43987832a322c7208ec35d256a4b6408e81d514ce35720abc28706b100160158139000904ee383914282731c1c2bb412ba1264ed48b64005805600144d0812b02ea04e43718ab714fa0dbc19e816707123e2a09cc12b0a8204e45438a75156a259452b4139825605d453e811186de059c088412b934a150429f8a8f15762a9c5668a8109a2297a002c9a1005615040028a8c824b0d74a278116800b00ac2a0853f0ad22b442bb8ab70dc61b7c36e82fd289e049452d8287000a4fc43eb812f213e05c2092c41f0c6648dc1528e6f025604e4092856102760d3c05682871cfa075484f822306665034996889e827739bc5288a550a020f7ca5283eb2bca16cc707888105f6114a09cce6f14a62a7c1a780ad0bb614047498e911cc62a44af28407166e2204736412b854a4a5c44f922f0385049e4238442824b18cc093916e822f436c08b411d820a06dc17f411791024b62089cbf903662c72014c58d034e00a2088c3891f21002600481ae821f0024165410d80120b22084c0092a75040600488bc81eb002446c40e580121412050c00901410366004913c81ab0024288409980120262069c0090255034600492be817f00249c440b580124b72053c0090c2101ce0048690805704343758073005614f4544857680e701cc086802b0a7a15dc3758063192901ce08686eb005614f403980d10aed01ce08686eb005614f42b48073014e00742bb953500c602d406a885d21ae54345fc40b597ee324c2de8b6880e7002408686eb005614f4053800307020544152857700e61af4a4f803f119a23640b28337092a02d442e8fcb0a72108c0318c56816b1b5c515928680e71bac2b4800d00c6315c039885d1f96575464540a7821a1bac015853d020215da039d39905f900fe0a882a5007d01861d083d880571534086802b0222130c0308a450d7a01cc03dd3ef134101ce0af82fc80c3043401589a1148a056417e402b8a9a002408686cd0222135426184d300c2000c2bb802b0d7a549c46c80a7051e14441d1840d0df6063c39e80730132167c1b289f3017501ce004851101a500ae0048003098613542b4801d001a144415283810d7601cc03d819912060cbc25d822900564bdc06c82ed1ca101ee0018569003a0e0426a83af02ca01ec19b80b5030231240898cd6816b15a4182886510ba1f447e582fd001a055c05a8c610f32049205ac49b28f6049203dc16d0c3a227c00a80ab040a0712030c11109a6130c26a810d00c21af42bb828f014e002405a88d9021204ec03d80bf0176034a05fc32301761f7a05ac18302e9029e395949f022d018605a810d0aee044426a83af01ca01843958e9b014d0186004924702ea1b3437c86fb070a02fc2e385f304da10543a685970c22018406940bf9d360ebc053c0f5014e043c55c8acb14fe231405f410f83ba2adc432885d0fa21e0c7e581ab155a047454540f582ea034a072c17509a6130c26a8e9b01ca1cac86e8471017a0d940cf40e582ea23dc3ef836300121b3437c83850d2201e425f873d07464ec205ac111021a135426184d30aee2b3c00486cd075e043c481818b039a1cac55b80e5014e03d4288830d027202d40d481dd10ca21743e88fcb05e206ae30b8a992592575454240f58d9a1a1437b83350c02027a072ce590fbe0cdc0ee88650fa2039415281aa81cb1f7c1d78c47066a06ec300860f2526039475080f50391073600486f91bce1444186826a83170024366864b03161be46f38691289e1f7c15692db0399062e325872b0792437430793b0821f0ebc0b2810f156e062c54c855d155d062e0c58a8c8307002436686f90655043e00481650d9a192c0c182ad021e439c37c90dd2762106c307832d066e077442e8fcb156e169c55740bf95622a6c05f8ac68367059c0d9408381062ada0eed2c715190016001830d02720014a53822083932a2c52c8d0d156907161e081c4838757643ef41bb92ba42da0d4cf2f02fa3e1a0c5c41f0c4614dc40187230fa2219c964818b258d067e3ef92db046900569e8801483074ed44c6411182220bf2089c41f0d8e0074660800d070231f43958b3b19f6189c12e8255171104460888a450012043408981110a9a000c0a8818109421af4a9a88d9051e14440a78c4d19022e3460c89372ba257e20c0c569001a313464085db167d0446089854d022204340ac84a10d7a54d40afc0091146229c4e583711232279c28895e713b10566512861713ea228c4538a1b02b2279c19f938f123221744e58fcb21ae54241c195d502ca52cc50241598936185c36183810e5628ec2be863102b227649a2869910c6246c86281650532311a0acc41f054a26dc422886510ba1f9c7e5821124b2169a088c009022615342b48003022204340ab84a10d7a54d4288894f12a62de448c8c0a82af003461d8c690bb62caa088c009021a044c00186170a9a15a4088927310ba3f2c86b812509421af4288950d17c904960068c352baa309a088c009021a044c2a68003261e05442b4811109421af4a9a88d9051e)) (q (ReplayFast.packedGroup 6 0x25a400a80d101a61a0c13983be825b0064325862d0d9a10a40538541047a0504294812d15ba54d41c182d3000e2bf41b585430dc64d7c821412d8b5a091c1428371039e07540d8812d07023ef20a0c0190a8208f40a0814f8342052e00c864b0c5a10a42a0823d13ce0a1ca9f81010702286c0ea89cb144a0dc42a88ffe8283050454e90c91395050600c80dd8a8225d2068c38127a22204947401985fa034400c814110ba435c8ed80dc8283185c9c740dd936e5434595401981ba00640068a448263054439e807280573fcc2b68ff08033192c899953501a200ac3758f810e26580c00c85ad0401006600c8b852b462db200cd1e5036e1e9488e80188233085405a40d181a203762b4914481a300ac37580d117f2580c8e8800d13cd034611e80dd00561b3448a89e702f61af4147814f01a10376015800313cd00ae06e864b2a7e00aa06ec38129ae5234002871281a74374674409994d2000c4ec4079813201e205ac1d5001d02ce157918725760a9c91d40b18e26450a040c63306de02048b5405781fe015c09f40af809648a2052c2b30acd025e0b193f90a4d02560d685be801f003c9a5823c80af13e427980d28027037c146825a801f003c7b085691bb2004c80c943b2036405479580eb00720534058809503b609bc0c480b3020e025c7fb80571db20b5422e80af200613e427984f720220fec052880d0ace0adc159872d268605cc0f2867d00e502ce0c681ca812b02c40099019001e3d84a1d8f2b029a4054075901b0ad206943b2876b0f821f1c04a85170a3a13dc8088459038e0454a3e830b201102560588095132d02c60099019001e3d840ae84dd028202560099019202a003c7b0943b1e5602bc76c949103b615a4075814d034a1dac3e3901b0166025407780b108aa0edc9b093208167003c7b0801320324054a1d8f2b015e3b64a4881db0ad203ac7c180fb274a12b40a681a50ece46cc0ae8e851b621cdc20984350b420f12058d2db296e10d4a459008815f406c0078f6102ba024ca4c8f82812705340be842a8027003c7b080510a160012007d015015e406420380931db2003c2b4800500aa0d3480884ad09c6004c0a540af81263b6400794850996058480d8f8308ba1d6426e84e727ce4042049d387009e003c74280af012641aa057c04f001e03ac0a48569034a1d9c8d980af294602c4804843509aa5294808901b0aee1304a428f82815f02347c18093a90a0012007c0eb029215a46eb8dd31e5603e40498e8504de06949d287650ece1dac39f875523661d2c3db87c727ba006c24b86b90536213434f87310e6620fc3f280af1db2013c002850b096e100421d8477294602cc3b68493001e186c2e994e4815f16e406e9497011610dc21e90e3015d024e79580f901d615a46eb8dd303ae406480d80930a464f840be8765230213049d2873f09ca13a4808829b0d3e103c39887e5096e11dc0f283031fce058c6c281d081274e1c80d8f83039a13a427280f901d605242b48dd71ba63b6422e80b5034a4e9408c87650ece024c39f88090e961f7400d829b109a1a7c33b886f0e46462c2d38564816b406c0e684e72022103c26e81310ad237640c48ff703ba046c19494a708a2424c05a41dd803a05d20e6d01b01d605242b48dd910aa1d6c3ae87550f8e1d143d58765034a06247fb81cd20224e1c76c845d0fba159c1ba9003268649bc1928003003a054400441cd8ee20734a3e41d78a1615da0e8c1e11db1073676c843525b5072e94b938704dd072638f8ebc838b084c1418b8683871acc8e141b78396073c8c38cfc835f22cc35588b683570f6c75984b3021506a62e58c0e834f01448f840f589421a8c07a408192ca02020ccc70726c1062e1438b06827b0a1c581813d2be22c0209ec28716060a1c4d5828515a609fc18a8af103ae293a040c6330c360cec10b8081050e49ac41b839d0cbe07c420481530279060e01886a8830302ec523417b801a036a0accb8107162e0a08ec72b293e0fc2052c0e108b60d5a016c4711df2484a015c00705f900160158139005a2894015802d000a0bf42a08cdd18160ddc61d4005800a000c016802b0a8214fc1ae94891cde0292089cd71041d02960ea82fd1ae2215c0b88a67064e30ec0568b2a805b00ac09c802c80fb1b1c17e89f514760a1420f8619106900b603e802d005602942a082fd13ea279c4b289b6814b00b4523407d805a001401585410a7e15dc36e86df0dc6029403e80bb85fa26dca2589d880fb0a94a4489cb13ea190435986c7083e01f491b8a1b06ea557c439886f22e22844a65955902ca0ccc48682110c0e183c41890b10af628040c18a3480fb186431389b4805b00ac09c802c80c70d7449c402d805a00ac2a0853f00c615dc11d8b07069e0bf4319846a80c700b400280030056150429f856906ba39bca448c2d00c608ec0ea807d02e201fe3318d6104c101f6001948902ca01f424c8e6f00fd027e189889e80ff07546ca8b07042a0d3c0bd8ff11fde0554184407d841a55f45ac4063800a000c015835d291214fc08e402d822600140ac802b0a8214fc2bb86df0dc6018c00186cb0302062c1c3802d03320bf2016c1510fae027c05d80b90c9201fc03e92f7005a53444b741998a360744a11847d125643340b882871625044e0ac81130055062e0cb81992846) (q (ReplayFast.packedGroup 6 0x30a080c58b0e564fd207ac28716d618dc109800b0c2a15ec363841f292a4a9a06ec429020101b664a86150af62c74005841f00da0d74552948916d60dcc35990b281b3000c55140d181a20002020c0dd1832036402089e681bb1b4406e871301b1037602980d9a6c229f2069c2870169034629f92e6819708f41448a108187107c24381270cc102cea9294370155017630c84872a5e20fc8b882850c6e107c02e91c90a6e086c10f849d093e575a04fc5cb09b1021e31987a3263221cc2fa843e80ef0374508406f833e02d2005c06f001501c64d788930102278a005c00b047901be2a08c2c80d70a1c035406da8960262035c9af0006294a031c113016901561ae90db00a715d40004005850a02d2000c001000900fe000803e80a30004a5d404f8002201201ac00122c900a6000842c804f00042514025800200d2011c001010d00865169012800322a404f8029008200a4175809f009e015423888a9004600840128027000222c4415892500064d8403188e7120e2354141834306410006014800100a208f403888bf000e15da028c029000201442ab80b3000e032a028c02905d60004035805300de22d44a0936109020a44474812311ae0a0c7df4029805201dc4548001116a000c027805508e2248c4a0809f00d601bc2b4825f06ba522414a80f511c60d3c46b4029813e013c02a8471000222a4028806d1162000c03b856904be03441ae8029069e235203bc975115101c64548003013e013c02a8471000200942b4825f06ba14fc08b406d9152230c001809f009e0154238800100a201c4036856904be03441ae8029069e2382036c8c300e2260411e80c300d901c68b0886f22e201c4aea894c80e3458443987d9009e01540288563039222a4001809f08e20004035806f00da15a412f80d106ba042c2a0948909c60a54124813d00ed01b6000806d00e208f429680ca81a3027c000806d00e214fc295409f809e01542388001115201b4035806f00e2027c06880d301b622c446488cb197e22da069c00101b2034c4a440d9809e0154238892e81a7027c000800705d622a4068823d00aa008c010804f01b2232445d861707a6034c843847d115e14f41a681af02e63acc0c28f9281a7015402780d309c2048206cc8a900020344027805508e201ac037825f01b20a5409a80770aba2552068c1a11151032e02a804f00a2120406581c8818715a4027805508e200040a0894b0aae24d204fc04f00aa11c400089411252047c04f85690aae1c3c059c04f00aa11c44948051039222fc000805305d603444b88fd305f2073c773838311dd027e027805508e222a445f800100a2097c4f680da8003230c027800100a20654059834d00da01ac0378071062625f44548003009e014408d889e8003008c010804f00a200040bc819511850006000804f00a227b446140018e2201540118021004a013c04f80c3034e000408f8928813f027c454806d00d601bc038814b12fa041204fc14b029e01b4037809e829f22a402a80230042009402780030186047c458414b80aa008c02893230a0103464a080d1125105061d3823c81af18cc06b413591a2236c14088ee82631ac493140d986fe0362096cfcf05e640aa06cc5af130e0362091c8e9039e24fa090c341210903d614288e881a7015402780511ee2117475d40d187a625c2065c75f210d01de02a804f00ee4032059c517034d02ae31a95b2814f154c8cc40a38e0e496a03bced708b6404a021c1d515be003a019c301013100ae4228a44803f01d457d4019850226d2006c00d05f9005614289ca801b005432581fd003200348e887072a6a0754a4f83692a7e1af436686e30dbe1b742a38109094203d4059801f000605c428d82c5073604d2006c019001a496c383823d00320054006872b0706192c019925b0dba11d4218842f0fb61c1c1c0836905d61aec0fe8547005626dc09689e68067003439580cb0032496c383838107060bac35d8007002a192c36686e30dba08f410c807700660ea42a384c509461044775403380e604c41538cee801b0034067838304f2208c706401f8066272a006c019001a19e436e90fe801b005400c800d047a007c3078043139614a41b886e300664f041c08ae880870054006801f0a8e10c421785ff047a074c32581fd0032075400184bf0056010c03ec6e30a51010e34180030a8e183c2ff800724c21be4196804327b2048c05181968087111c0dd8e8b10ae195c021402b8006192c366829321fe04c408484c50a35007e00a800d047a192c00c80070d9a007c14990ff0dc61b7c0fe81d5042a00ac084817113ce0cec4db400d8032192c2b48707001a1c0c4e58369070200ce4f3821d00fa289200fc0190c9608f4019801f0dbe14a2019d0dd08dd007e32586cd014e08f40e98683002a07f400c81d5000e151c26d93d908ea11bc06582730bae02ac1f8803304560e04a4686e3043203444e58159069e007c09040d1850a0dc406840ab87ba262437c86e3032e02ac16040d19ffe15b47fe40158032034c87f8707047a00540d089b6802b006406990ff0e0e08f4a9e946306d2192c00a80d1029e04b630d91db03421e940e289ca81a7005400c86bb0a8208f4068c1a1147500562d6812d002a0cec1a7814a802b006419b85430c96074c4db8003067a2bf4a9f93c10702) (ReplayFast.packedGroup 6 0x35540238df926a200da023c045252e355401a8def00ca100c25980a70f6e1efc3f987530a1e4d3426e81431b0101166fa856f1bf900d601a8045252e355401bc0371b0100d602292971aaa00e401a8dbd1bea03b4032922f26a2050c6ed8df909ba15c40fa8407008e1fe43fb8775101e0bd48a580bb015e37cc0258d991c0202546d54045806a36f4022818f00d901166fe8d811bea01146fc856b080e00d46de80ed00ca01ec0c98d37012611740488d5501824f643a184dd0fea144a03dc06d1b7901160228d8100f602f2022cdf5006a36f42bf81070b26390c0c68dfd11f637b426e8d371be6093c08a8747008901ee01a8dbd01ae024403d40d781f605f401c80351b7a37d407680650b0215fc6fe856f01464e943b284ad0e2a01341f18df2817b348c6aa407b9a6e064c036c3931bd9011e0328512806b00d46fa8df90ae200ee000823c806f05f44d0403582b6376c6fa80650b0215fc0ae8413007638041058e83006a34dc07980471a3a00dc045807b1c8604fc9ec80f71aaa1f7c03684ad0a5501ee2bf84dd09ee37f46f98dc50e8e045201dc15d01d601942c0857f03f2102401d8d990406008c66580f31a6e3474023803726ea022c03d844d0e2900ee0fc803b00f6390c9ec8d811aaa02ec3a88244817716042bd82b9037902be2be857b03f2102c2ea40a78afe15ec25983ba814703ac103407b89ee37cc026806500f60ffc6e0409f81d637d203dc57f0afa137427b8df307fe0f62032c1491ada05346aa80ff02a6376c0aa8df900ca0514685857f0afa15ec9ec805711f6137425684cf1be651946f74071847a06844d0403f940a00fc02c807b148e45dc038407b9492017601289b880b32684502803f00b201744e58a450afa57e441f841d0c6a1f4c4db405d940a00fc02c8619070654d43268a1b148a18d43618a250aba09f202cc05914761aec3228293134101664f38059139601ec51d405994761aec322872b06d20a1410e86c9083a18d430c886b170e20fc3d2830f25f24a4201fc07d00b2281420e803f00ba1c1c86d853f146e284434d809f014628ea02ec07d00b2281420e8635007e08f402e8a370d4218a421f8803102e28944d08553014e48442b984951436142c35e850305b604dc1f9405d8c6a017440880ae80bb08f4401857b114e228c30c89a1017620f405e95351396289486a855300b902f650d9211144902ee31a80af92b626da03ec081148d0166502803f0dc601f45128059148e158484b40598a7e284451286e3066e107431a8619014602bc8f388030fa21f6425a861f08ce118c1d78a37017a0f3ca99805903560b5c06840af947615744d08a1b033206d44e58a9d13cd01f6371803f00fa285a04dc025135d01f603e823c810300944db40719362009451440558aa227f201fc47d1409009626b895f004a286c02a803f047a57cc439886f0f06204485d810b017601c4455808113d101c6319829d110a08f430d82870d62156406b84872be621cc3c1881110de42ec06e8481022e10a424d917110e21fb424681010812150c03890d90a0e212c29a81a3079e03f421394f102d2272c3b080af013503764ef8889010102ee01f86eb01760372085c03f047a57cc43790bb10e620443c1861b050e1ac42ac80d7090e120402a89a10216272c08d8a2713e20b4c4fe411b93ca225c0404117911a02044f0410b8dd6091c06ec71101a500fe08086330ad200fc4e581b9232a289431983750d62557c439911d157a03843c1823f10e21fb4204809b03da012c2af84af02aa0524276403f807e02ee05d89a10dd603640c040bb807e088c4d0837d0c66289c517920280ab0c443d6402b8c560372012c025020217240158a05257628ea015d19f10e6204443b87b110de1c7485d88290f06040437585ad2c0a02044f38edf0302015401540258c661b1401289cb03aa0dd41f082130c360a1c88e881104b2465422b845d1b9e438a012c9a1004a00fe319829d13cd009608085c90dd6009451d86af030228941b99207038100961be85150d7e492cac983e903b200940b7803f0175040630d8287037218e203dc6bb00f503661ae948880ef2b440018a4680db005ca17403380ee03640198003251e4b6406192648067036441d80330702290c4e5828503aa01b44dd89dd06020d24882403381b220ec94781d513960c340808015006504064eb95291369036617e835d000603641c08a4681b3036408086e325a104061ae8003030103661ae8003139600540ea830d00670dc40198fda80ef01dc00180ba80ef1bac036d2d901861c42035c06b00da01dc06180d880ef01ac080806d06ba01dca448b6906ea32540b2810b10a23222085ca0f06ba213ca448b6906ea17040ea8b1b05020d3c7dd8fe9039e064464f824d230e158462a410180da01ac65280f501b308f40d08a0e80ef01ac551406d80d60364507406b80d601b407a800b086a151a036ca11000601b455080770c521a84001806b0256240c0ea819f001e1c1c2a3406b820201ac5098003154d01ae0808267061a077c085806b022d042e84f812f02160d5208bc00f0217014c388410180da015464e40c380a64b6202ac35d00aa56e2036c06d1952030c11e870722861c1c03740f58e0e55fc1c08124818701b46548c95163a185414380f506fe002c21a810128d2)))) (q (q (ReplayFast.packedGroup 6 0x1d543a588550036137424b869f05360c0c9de902b0f2652d415e81f320c500de01c803720a500e601e803120c2416c117803500ce00a42b480131ede3cf407c814708b2139c3b881331dc61d6c96d87c7223100de0188105045e1dec01a800f03d207dc0f78fcf20c602547d84035807a00a42b480131ede00c479e81470072012401b8ee3007608bc082905b006a4184396845d0e862e2c8e380c5086a0a143f58ff6807700f4014856900263dbc0188f3d028e00e4024803b095d00de01b803ba0b600d601e80290ad2004c7b780311e7a03e40a383fb081210048299063209a0e8c01d93a5034a12b43b2875510aa137401a403b80624dc41174037807a00a42b480131ede00c479e8147007201242578031270e08ba018d061055608f401d816100263dbc8308e0b005200dc26e851702523b4c072803101ee3e3c27a93dd2302414c3ad80c70f8a4dc482d904d08b2071a01bd061007600a401b84cb007500de0b080131ede382c0948ed301ca00c407b8f8f006e414c26084e7018e4f743ad937120b61f14047904c806f103c00b95fa806b004c7b794b5220e04b2009c0130047000401e401385ee004c011815d006a4f6409f8f3d01ee00a49d24013a0c20aac023905f095a0f8c014804720be00d40ae84ad004600dc829804d20b60fec9ec8e43027e011479e8f8f006206943b6803900261d943b58435095e3b8c3e087c7218e0794248904d074210ec1eb8e990b9e361420b9062806b008c7218034808f142c01d4023a0c2416c2b780228053038c0148e98804708f426e80370ad2416c2bb80eb09ee145c829804d07f6011c79e8039029a008c5c58069086a1f2c0254023808e3cf40a6857709ee414c28e851702ba416c2b484dd03ca008c02b804f0aee4d4401a4057808e3cf40a6857709ee414c28b905b0ad21374027803505fe063c0798390809f0fec01b906101461db43b284350f82012e0e3949d209a0e7c86340478aee145c27c8e0b01c901160ae8e0b02a6053481580571e7900de01e845520c2416c2bb8459006d00f683082ab047900de5649052806b11cca1181048053037c9c38ee2804f00a47f54011804e37bc685857d008e37e42098011007225cc6aa8161099e039400bc6bf0a5500466fa80eb008e37e40138def006a35b4032857f002234746fe856f002e355407c8187274a069425687650ece1dac3e087550ede1f1c67a93dd1be6137401b4017808a005a008c0170022009c6f780ef19e500de1d19247294a115421a876d10f2019c700933f296a00f2008c0171bea00d46b68d37008a355407c8037011634740238df91bea009c6f780351ada131c22794a51be600442738dfc808b011ca428df8802f37d401a8d6d1b0203f400b8d37012200da00bcd81002e02240468d1d01de009ca5b8dee802f00d46b680fd1bea009c6f7804900ca16042bf86710e2e1c5400b87670e6a1d8c0228aab1a3901160bf82512676028c0b4873b02d500462bf857d002100de07080271bde00d46b6804900ca16042bf8717006e1d5c22a845b026637cc26e9246806f16042bf8824804f15fc2bd8027006e37e420183b9077610d425680010a8d00de01b8df4807b376c05d8d98806f15fc2bd802708020ee421d8d1d006e35546da84ad007a10d401a8d6d01f2012403285810afe4b6c69b8045016e4cac0448d810e2e05f43b3874113a9011693685751c0900de013857f0af600dc700840507720eec21a84ad1bea10ec3eb8d1c806f37d40228df30af615fc0138037077612b41dc843502c210ec68e932d1b024b6c69b8d3b296101162bd857f004e00dc1dd84ad02c2342c99b80e4804f00dc04f80271aaa00f43df80471bf200d46b6804900ca01a40228dbd03ea07a40fb81ef1bb636ac7008d9911da0b4497e4045806a35b402480650f7e00f403481e5008e37e40138d5502c21edc6fa80451a6e332c20b8e0103fe07cc6d58d9904ca1702022c0471bf2009c6aa81610f721ce43da87c1007a012c6f9804501e634743d494851b01012e2bf857d00c1009e01e87bf008e37e43db87670f6a1d543e080351ada012403285810afe15f407c87150112215426e809f00d2012c0138d371b7a022c68e80f300be376c0278df5081e37cc030c45b07ad017e01a8d6d03e207ac1778d991b56346c6f6404b806a35b442a84dd0ea601240328069004e36f40258ded03ce3604452934d0a460ac418184ad0ad2025c6ed404b81e200d46b682ef05f2376c6d5826511da170470081f31b31009e68581f503d207dc0f78ddb1b5638046cc872f035a1feca5a82570586009c03940478a16000418e8dfc808b1efc3de80351ada0124032857d0af6103c2f781e500d203840768d371b7a3a0c02f8e00806f10046fa4035808a00ec6fe815d008e52646c093d91aaa05f409f8031006e00d46f78065009637cc564840f08aa004c69b8193019e37b44b4811d06f5012e032857f0afa0fe46fa80a308b250e43b2404782ba00d46f7803d1a1615fc2be857b09ba13cc27c84f71bfa37cc02683f900c21f0c3e487c10f6e203c3b283b9077612b40258d811c0a011c2ba90d31aaa38043c0809d021e3662025c0351bde0fe42be80610f66202c01b818d031e34dc6f684610149011e21a80650b0215fc07d817d0e2e096c0d280a91a6e4b6c68e4037a52e) (ReplayFast.packedGroup 6 0xf3ca7889ac8043005400981311342279c0b28032803f004c002923e8037006c01489f4802b00c4009ca25148e001411e85511dca13740ea801505fa001c00280210479003e10b833b0d9218d42408287232a186c41f90bb0efe559c9358319298a1074210842505460a8493c8250801700b417e40098e220016002800900a626849b0805080130bf4004800500a6002c03140098a82001402982fd0012002e907800702710026005800905fa003c02981d50069003e0298499000a4d840ea800f00fe0a1403a8b548017014c002914303aa010429f800500a603d400191430449002629f806b0a7e00246168bf71636001402981b30c5e44cc93f807480130014029853f00de06645524005800a01dc02a803b000b0bf400f802f00260014028802501b226a2002c053000214fc2a0800506ba030c7378ed305fd001601b80130016014c000802f0a7e15042b486cb000a007428e8009001e0a1c57e4009879a05446e186ff087206a460986490d7e170cac983e30012098c1548f00806f004c029802f0a82062c00781d501b22f92009c01f00a600bc29f8541002600dc02b8c2d03160cf40b384eb001e01740ea93a11082309a01bc01f0002142c29f801300162594598808102ce303458e401f805e014c29f85410026002c01b8a39137627dc509869b076a12640288a43003e033c3ed92b513d6085c32887e903ae12da01bc037183600bc029853f0a8255fc1ae80c31cde0df400081d515be3b4c42b40378a82313c29f8013001600dca878b1e806f107c0ab8ca519e20ad4a7c402f80a614fc2a08013024a00bc4d0803714be2a3c0ab8acc806f305c0248be6805f268400980530a7e04940ba8541001604445268a7714f629b453882870c6609a42ed881914e617242e58a6e80470d2404c401380262ada00fc03f00ad006e04d8a0e80273374009801b00a61504abf835d018639bc1be816d000201440ea81132646215a009cb2b0a82004c17e89651875006e0018a248027002c2a0853f13ca2be45f08c95180e0d3c056824318120c44220400b805e014c01b8629256a150429f801f0016004c0248a8e8027004c005801f005e014c01b85410086313c00d85db1905002e00f800b00a600dc31492b50a82544200fc037005e002c009801f05fa008c143805321b618a495a85410a7e003c6e1909f009e039c70f8175003630ec23e8c6880470a1c02990db0c524ad42a0853f001e427c011817501ce013e09482d70305008e02985410c524ad400d8023184e134402740238bb613ac5f2401f8026002c0178053006e18a495a854103aa007c011800f00fe0a0c2688b548047007c02990db006e0754009800b005e18a495a83370a82016c007807f0502454c5aa401f80a6018a009c053003e018c01b8053003e2cb459490db0a822c0c31492b515f20cdc009801b161e11f40434013806e014c59690db0c524ad457c802f066e004c4b5401f801600bc02980370c524ad42a08499003e2bfc03a8b08803f002c24c802f00a600dc31492b50a82008c00f8b048047002c02980370c524ad40118a4d02be5564579801b000b00145aa4023805e014c86d8337004501763918875100e4694319845e801700bc02990db006e18a495a83370a7e32540058b1f1636008c57a400b80a618a429f8037256a00bc2a08c2d00162fdc06985db17d2006c538400b805e014c29f8c950a8230b40d98629006e4ad4386800b194900be02980370c524ad42a0853f005e284c61689e3135e2594507402f805e01460ea8015008100be01b89a100fa291c00d8a23033a280a00dc0530c524ad42a086a10a7e1b2c067864f208a006c238860f085e52940289217005e16fcad38001266a042405f90cc806f0bf401b807c80af27dc01289aa806f014c2a086290a7e1a84aed80b901a200dc4e3400b850e002c64a835917f5015604082fc809f2bf45f885db17c9012e01f89f48083014c007403980a61c4a016c07100a600e404c804f054a1b3c0208ad10c66012c567815113420d4c08c8ab70b6a03a45578a990002145c0fd80090a9a0324066802c809f29f40208ad10c6600e404c804b159e020c4d0404b9342150452d853f151a049455b81b314f900e6158804100722b42020c053134201045678a5b25d6217486b804b009b450c08c404b959e296c1ad8a7d0206085c40e404180a6268455b85410232296c546813b02ae010201ed2f9007901265408abb14be134455340478aae0152022c373148d00f61b280108077000c01cc2fd0132512c52d4037800604aa01aca4b001d00c65118025136100a651280310052291a018c0310a7a150c38980b1003100c62a18a450052291c4f380310a7a08f44db8625068a00d450d823d1462281201ac9a12a6a272c0bb8a04806300a44d0800d148d00ae00689a0805326dc01880291396462c439886f10221c7492f8a372412172446e82fc805300c4312853d00520dcc11e8a2513ce45d40e18695140a00ac51b40318a8629042a1805c805314f411e85430052289c4dc803106f2251443790bb254500c62a18f8080530c5c2a192f906f20a7c35988128047059c4b5401983aa003c00ac9cb002a006200dc0a100f1004e526816714ad004601180131ede00c479e80f9028e3824008803d0ad200a401a8037274a069425687650ece)) (q (ReplayFast.packedGroup 4 0x25d428e851f002e226c9c3808519ce00aa016c10d000100ae75b82fc802b0bf4011800500f900360048015001900a6010800b00120df4003401584720052006c00d002100961a88353136d008e0048006800b0014029804c800b0014010c0090231007e29e85690026006a00cc0190169001600280b08037001406d4019800a480200ac00513b5004e002854b0a9a145c000400f800a4be2006c00506cd00260028038800f00f4002c007000a25d2003c9b7001e005403589e30026284c0038a09000a08f4507889311222684006953513f200244e54015802a004c523401585fa150c4d0800d0095004e01282fc801f0014512823d05fa186c0408287148e02cc0158a0480130db40074007801200540038005047a0bf451289b70936186c14389a1001a28140558423107e45c429d81650066004a00ac005047a137414b802b008d004e1b589e680130114003ca25002a002426e801300320bf40028007003600a4065401b936e0a1c7fe801b00461b8c821401b800a08f40ea952b00e2003483486e30902410c4f0833b1359006600489f505fa001402c800d00e1002600480158026001411e855120dd004e00986b1000a08f42ac86f110de42ec00a849b0cea1fbc3919211003e008429995d50836001411e86b10ab2006400d90d923b6) (q (ReplayFast.packedGroup 2 0x64a44800a8003004400089750ad2000c36680050016007435e802c8007003400089750ad2008c001800b003600849d5932d0381000e005801f12e90006003800b12ea000400285690006006c152801f0a3a004c014801701aa13cc0cd9387010a00ac777895d0bc20b840df84a90b3a009a00bc0030052) (ReplayFast.packedGroup 0 0xa80090002003c012800d066e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32828 : (runProg 6 (evenMask 217) (s32828,get4 s32828 0) p32828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z232 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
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
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h27 h32 h46 h60 h64 h78 h86 h91 h96 h104 h109 h110 h111 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32828 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,Z7658,(R u1 Z4 1)⟩,⟨(R u68 Z1006 68),(R Z4854 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),(R (R Z5556 u60 60) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),Z6561,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z3982 u78 78),(R (R Z7816 u64 64) u111 111),(R u68 Z171 68)⟩,⟨(R u32 Z1184 32),(R Z4978 u15 15),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2038,(R (R Z5750 u60 60) u124 124),Z2038,Z2038⟩,⟨(R u121 Z2936 121),Z6821,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4303 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z5127 u86 86),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R Z2237 u111 111),Z5868,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3260 u111 111),Z7042,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u16 Z655 16),(R Z4720 u120 120),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨Z1595,(R (R Z5300 u60 60) u124 124),Z1595,Z1595⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6253,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3530,Z7334,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3780,Z7689,(R u65 Z24 65)⟩,⟨(R u53 Z1043 53),(R (R Z4876 u78 78) u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1883 53),Z5654,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2760 53),Z6634,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4034 u78 78) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1253 57),(R Z5015 u15 15),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2112 121),(R (R Z5780 u60 60) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2977 121),(R Z6857 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z469,Z4517,Z469,Z469⟩,⟨Z1473,(R (R Z5157 u86 86) u109 109),Z1473,Z1473⟩,⟨Z2279,Z5998,Z2279,Z2279⟩,⟨Z3335,Z7108,Z3335,Z3335⟩⟩,⟨⟨(R u32 (R u16 Z774 16) 32),(R (R (R (R Z4748 u15 15) u60 60) u78 78) u124 124),(R u32 (R u16 Z774 16) 32),(R u32 (R u16 Z774 16) 32)⟩,⟨(R u1 Z1663 1),(R Z5359 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2606,(R Z6379 u104 104),Z2606,Z2606⟩,⟨Z3591,Z7502,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3828,(R Z7735 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1100,(R (R Z4899 u78 78) u120 120),Z1100,Z1100⟩,⟨(R Z1946 u46 46),(R Z5694 u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2821 53),Z6722,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4110 u15 15) u60 60) u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1315,(R (R Z5043 u15 15) u120 120),Z1315,Z1315⟩,⟨Z2166,(R Z5812 u120 120),Z2166,Z2166⟩,⟨(R (R Z3050 u91 91) u124 124),Z6922,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4608 u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1507,(R (R (R Z5191 u60 60) u86 86) u124 124),Z1507,Z1507⟩,⟨(R u110 Z2388 110),Z6082,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3384,(R Z7144 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z905,(R Z4775 u78 78),Z905,Z905⟩,⟨Z1746,(R (R Z5393 u109 109) u120 120),Z1746,Z1746⟩,⟨Z2659,Z6455,Z2659,Z2659⟩,⟨Z3642,(R Z7575 u111 111),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3875,(R (R Z7767 u64 64) u111 111),(R u4 Z154 4)⟩,⟨Z1158,(R Z4926 u15 15),Z1158,Z1158⟩,⟨Z1995,(R (R Z5722 u60 60) u124 124),Z1995,Z1995⟩,⟨(R Z2885 u64 64),Z6752,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4188 u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1338,(R Z5074 u86 86),Z1338,Z1338⟩,⟨Z2196,(R (R Z5840 u60 60) u124 124),Z2196,Z2196⟩,⟨Z3199,(R Z6998 u111 111),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4663 u60 60) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5263,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2415,Z6150,Z2415,Z2415⟩,⟨Z3445,(R Z7237 u64 64),Z3445,Z3445⟩⟩,⟨⟨(R Z968 u91 91),(R Z4815 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1797,(R Z5524 u109 109),Z1797,Z1797⟩,⟨(R (R Z2718 u120 120) u124 124),Z6502,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3692,Z7638,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3750,(R Z7666 u64 64),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),(R Z4859 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),(R (R Z5562 u109 109) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2747 117),(R Z6567 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z175,(R Z4003 u78 78),(R Z7821 u104 104),Z175⟩,⟨(R u32 Z1200 32),(R Z4995 u15 15),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2046,(R Z5757 u120 120),Z2046,Z2046⟩,⟨(R u121 Z2941 121),Z6830,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4385,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1405 32),(R Z5137 u86 86),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2241 u111 111),(R (R Z5872 u60 60) u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3311 u120 120) u124 124),Z7057,(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z664 16),(R (R Z4726 u60 60) u124 124),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5308 u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6270 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3538,(R Z7352 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,Z7695,(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),(R (R Z4882 u78 78) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1900 117),Z5661,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2784 117),(R (R Z6662 u104 104) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z232,(R (R (R Z4040 u60 60) u78 78) u124 124),Z232,Z232⟩,⟨(R u121 Z1271 121),(R (R Z5021 u15 15) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),(R (R Z5787 u60 60) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2981 121),(R (R Z6873 u64 64) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4540 u120 120),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1481,(R (R (R Z5168 u86 86) u109 109) u120 120),Z1481,Z1481⟩,⟨(R Z2291 u124 124),(R Z6018 u111 111),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3351,Z7116,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4754 u78 78) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R Z5365 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,Z6406,Z2610,Z2610⟩,⟨Z3596,(R Z7511 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3832,Z7743,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1130,(R Z4903 u78 78),Z1130,Z1130⟩,⟨Z1957,(R Z5703 u120 120),Z1957,Z1957⟩,⟨(R u117 Z2845 117),(R Z6730 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z317,(R Z4116 u15 15),Z317,Z317⟩,⟨Z1320,(R (R (R (R Z5051 u15 15) u60 60) u120 120) u124 124),Z1320,Z1320⟩,⟨(R u110 Z2174 110),Z5816,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6964,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4612 u60 60) u124 124),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u32 Z1511 32),(R Z5204 u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u110 (R (R Z2397 u78 78) u109 109) 110),(R Z6100 u64 64),(R u110 (R (R Z2397 u78 78) u109 109) 110),(R u110 (R (R Z2397 u78 78) u109 109) 110)⟩,⟨Z3412,(R (R Z7160 u104 104) u111 111),Z3412,Z3412⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4780 u78 78) u120 120),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1762,(R Z5399 u120 120),Z1762,Z1762⟩,⟨Z2666,Z6462,Z2666,Z2666⟩,⟨Z3649,Z7586,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3879,(R Z7782 u104 104),(R u4 Z158 4)⟩,⟨Z1164,(R (R (R Z4949 u15 15) u60 60) u124 124),Z1164,Z1164⟩,⟨Z2003,(R (R (R Z5729 u60 60) u109 109) u124 124),Z2003,Z2003⟩,⟨(R u57 Z2918 57),Z6767,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z4220,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u27 Z1343 27),(R (R Z5084 u86 86) u120 120),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2208,(R (R Z5851 u60 60) u124 124),Z2208,Z2208⟩,⟨Z3206,(R Z7008 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4681 u60 60) u124 124),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1553,(R Z5273 u120 120),Z1553,Z1553⟩,⟨Z2454,Z6182,Z2454,Z2454⟩,⟨Z3471,Z7250,Z3471,Z3471⟩⟩,⟨⟨(R u4 Z976 4),(R Z4824 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,Z5532,Z1805,Z1805⟩,⟨(R u53 Z2725 53),Z6526,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3712,Z7643,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R Z7672 u64 64),(R u1 Z15 1)⟩,⟨Z1023,(R (R (R Z4865 u60 60) u78 78) u124 124),Z1023,Z1023⟩,⟨(R u68 Z1854 68),Z5576,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),Z6602,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4009 u78 78),(R Z7832 u64 64),(R u1 Z186 1)⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5002 u15 15),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2055,(R Z5763 u109 109),Z2055,Z2055⟩,⟨(R u121 Z2945 121),(R Z6842 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z436,(R (R Z4410 u60 60) u124 124),Z436,Z436⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5144 u86 86) u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2266 u60 60),Z5958,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),Z7066,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z745,(R (R Z4737 u15 15) u78 78),Z745,Z745⟩,⟨(R u32 (R u16 Z1612 16) 32),Z5312,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2581,(R Z6290 u64 64),Z2581,Z2581⟩,⟨Z3550,(R Z7369 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,Z7703,(R u65 Z32 65)⟩,⟨Z1087,(R Z4887 u78 78),Z1087,Z1087⟩,⟨(R u117 Z1913 117),Z5671,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2807 53),(R (R Z6672 u64 64) u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z250,(R Z4080 u15 15),Z250,Z250⟩,⟨Z1288,(R Z5027 u15 15),Z1288,Z1288⟩,⟨Z2145,(R Z5794 u109 109),Z2145,Z2145⟩,⟨(R u57 Z3011 57),(R Z6895 u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z493,Z4549,Z493,Z493⟩,⟨Z1497,(R (R (R Z5180 u60 60) u86 86) u124 124),Z1497,Z1497⟩,⟨Z2310,Z6030,Z2310,Z2310⟩,⟨Z3357,(R Z7127 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4760 u78 78) u86 86) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1717,Z5371,Z1717,Z1717⟩,⟨Z2634,Z6418,Z2634,Z2634⟩,⟨Z3619,(R Z7530 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3839,(R Z7751 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1143,(R (R Z4910 u15 15) u86 86),Z1143,Z1143⟩,⟨(R u110 Z1970 110),Z5708,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2865,Z6737,Z2865,Z2865⟩⟩,⟨⟨Z328,(R Z4124 u86 86),Z328,Z328⟩,⟨Z1328,(R (R (R Z5055 u15 15) u60 60) u124 124),Z1328,Z1328⟩,⟨Z2178,(R (R Z5828 u109 109) u120 120),Z2178,Z2178⟩,⟨Z3158,Z6972,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4638 u60 60) u109 109) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1515 32),(R Z5227 u109 109),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2402,Z6122,Z2402,Z2402⟩,⟨Z3418,Z7178,Z3418,Z3418⟩⟩,⟨⟨Z940,(R Z4792 u78 78),Z940,Z940⟩,⟨Z1770,(R (R Z5409 u60 60) u124 124),Z1770,Z1770⟩,⟨Z2678,Z6486,Z2678,Z2678⟩,⟨Z3675,(R Z7599 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3883,(R Z7797 u104 104),(R u68 Z163 68)⟩,⟨Z1173,(R Z4969 u15 15),Z1173,Z1173⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5739 u120 120),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u57 Z2926 57),(R Z6773 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4242 u60 60) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u27 Z1348 27),(R Z5103 u86 86),(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨Z2217,(R Z5859 u120 120),Z2217,Z2217⟩,⟨(R Z3234 u64 64),(R Z7015 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4696 u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 (R u27 Z1558 27) 32),(R Z5281 u120 120),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R u16 Z2472 16),Z6206,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3491,(R Z7272 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4841 u78 78) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,(R (R Z5539 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u53 Z2731 53),Z6538,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3725,Z7647,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z7681 u64 64),(R u65 Z20 65)⟩,⟨(R u53 Z1033 53),(R Z4870 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z1865 u104 104),(R (R Z5584 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2756 53),Z6622,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4023 u78 78),(R (R Z7842 u64 64) u104 104),(R u65 Z207 65)⟩,⟨Z1235,(R (R (R Z5009 u15 15) u60 60) u124 124),Z1235,Z1235⟩,⟨(R u57 Z2089 57),(R Z5767 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2953 57),(R Z6847 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z461,(R (R Z4501 u60 60) u124 124),Z461,Z461⟩,⟨Z1469,(R (R Z5149 u86 86) u109 109),Z1469,Z1469⟩,⟨Z2270,Z5982,Z2270,Z2270⟩,⟨Z3321,(R Z7094 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R (R Z4743 u15 15) u78 78) u109 109),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z5339,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2600,Z6361,Z2600,Z2600⟩,⟨Z3574,(R Z7397 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3809,(R (R Z7722 u64 64) u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1095,(R Z4893 u78 78),Z1095,Z1095⟩,⟨Z1931,Z5679,Z1931,Z1931⟩,⟨(R u53 Z2817 53),(R (R Z6706 u64 64) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4095 u15 15),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1302,(R (R Z5034 u15 15) u109 109),Z1302,Z1302⟩,⟨(R Z2159 u46 46),Z5806,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6907,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z532,(R (R Z4578 u60 60) u124 124),Z532,Z532⟩,⟨(R u32 Z1501 32),(R (R (R (R Z5187 u60 60) u86 86) u120 120) u124 124),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2320 u46 46),Z6062,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3375,(R Z7134 u111 111),Z3375,Z3375⟩⟩,⟨⟨Z882,(R (R Z4766 u78 78) u86 86),Z882,Z882⟩,⟨Z1735,(R (R Z5387 u60 60) u124 124),Z1735,Z1735⟩,⟨Z2646,Z6442,Z2646,Z2646⟩,⟨Z3635,Z7567,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3866,(R Z7757 u104 104),(R u4 Z146 4)⟩,⟨Z1153,(R (R (R Z4917 u15 15) u86 86) u120 120),Z1153,Z1153⟩,⟨Z1982,Z5715,Z1982,Z1982⟩,⟨(R Z2880 u64 64),(R Z6742 u104 104),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z333,(R Z4162 u86 86),Z333,Z333⟩,⟨Z1334,(R Z5064 u86 86),Z1334,Z1334⟩,⟨Z2182,(R (R Z5834 u109 109) u120 120),Z2182,Z2182⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6981 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4647 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1519,(R Z5254 u120 120),Z1519,Z1519⟩,⟨Z2407,Z6138,Z2407,Z2407⟩,⟨Z3425,Z7227,Z3425,Z3425⟩⟩,⟨⟨Z956,(R (R (R Z4796 u60 60) u78 78) u124 124),Z956,Z956⟩,⟨Z1789,(R (R Z5415 u60 60) u124 124),Z1789,Z1789⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z6492 u64 64),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3684,Z7633,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z3963 u60 60) u124 124),(R (R Z7805 u104 104) u111 111),(R u68 Z167 68)⟩,⟨Z1179,(R Z4974 u15 15),Z1179,Z1179⟩,⟨(R Z2029 u111 111),(R (R Z5744 u60 60) u124 124),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2930 121),(R Z6805 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4252,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1358 27),(R (R Z5107 u86 86) u109 109),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2225,(R (R (R Z5863 u60 60) u120 120) u124 124),Z2225,Z2225⟩,⟨Z3244,(R Z7028 u111 111),Z3244,Z3244⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4702,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u27 Z1566 27),(R (R (R Z5289 u60 60) u109 109) u124 124),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2507,Z6226,Z2507,Z2507⟩,⟨Z3498,(R (R Z7291 u64 64) u111 111),Z3498,Z3498⟩⟩,⟨⟨(R u4 Z990 4),(R Z4849 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),(R (R Z5548 u60 60) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z6549,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3730,Z7653,Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R Z7659 u64 64),(R u1 Z5 1)⟩,⟨(R u68 Z1008 68),(R (R Z4855 u78 78) u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),Z5557,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),Z6562,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z3987 u78 78),(R Z7817 u64 64),(R u68 Z172 68)⟩,⟨Z1186,(R Z4991 u15 15),Z1186,Z1186⟩,⟨Z2040,(R (R Z5751 u60 60) u124 124),Z2040,Z2040⟩,⟨(R u121 Z2937 121),(R Z6823 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4304 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u27 Z1396 27),(R (R Z5130 u86 86) u109 109),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2238 u111 111),(R (R (R Z5869 u60 60) u120 120) u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3261 u111 111),(R Z7052 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z657,(R (R Z4721 u60 60) u124 124),Z657,Z657⟩,⟨Z1599,(R (R Z5304 u60 60) u124 124),Z1599,Z1599⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6254,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3531,(R Z7342 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3782,(R Z7691 u104 104),(R u65 Z25 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1885 53),(R Z5655 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2761 53),(R Z6642 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4037 u60 60) u78 78) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1254 57),(R (R Z5017 u15 15) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2117 121),(R (R (R Z5783 u60 60) u120 120) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2978 121),Z6861,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z476,Z4520,Z476,Z476⟩,⟨Z1474,(R (R Z5161 u86 86) u120 120),Z1474,Z1474⟩,⟨Z2281,Z6002,Z2281,Z2281⟩,⟨Z3337,Z7109,Z3337,Z3337⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R (R Z4749 u15 15) u78 78),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨(R u65 Z1689 65),(R (R Z5360 u60 60) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2607,Z6394,Z2607,Z2607⟩,⟨Z3593,Z7503,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3829,Z7736,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1101,(R (R Z4900 u78 78) u120 120),Z1101,Z1101⟩,⟨(R Z1948 u46 46),(R (R Z5695 u60 60) u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2822 53),Z6724,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z304,(R (R (R Z4112 u15 15) u60 60) u124 124),Z304,Z304⟩,⟨Z1316,(R (R (R Z5044 u15 15) u60 60) u124 124),Z1316,Z1316⟩,⟨(R u110 Z2167 110),(R Z5813 u120 120),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6953 u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4609 u60 60) u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1508,(R Z5192 u86 86),Z1508,Z1508⟩,⟨(R u110 Z2391 110),(R Z6090 u111 111),(R u110 Z2391 110),(R u110 Z2391 110)⟩,⟨Z3385,(R Z7151 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z4776 u78 78) u109 109),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1755,(R (R (R Z5394 u60 60) u109 109) u124 124),Z1755,Z1755⟩,⟨Z2660,Z6456,Z2660,Z2660⟩,⟨Z3644,Z7576,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3876,(R Z7768 u64 64),(R u4 Z155 4)⟩,⟨Z1160,(R (R Z4933 u15 15) u120 120),Z1160,Z1160⟩,⟨Z1998,Z5723,Z1998,Z1998⟩,⟨(R u57 Z2914 57),Z6754,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z4190,(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1339,(R Z5076 u86 86),Z1339,Z1339⟩,⟨Z2198,(R (R Z5844 u60 60) u124 124),Z2198,Z2198⟩,⟨(R u110 Z3200 110),(R Z7000 u64 64),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4664 u60 60) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5265 u60 60) u124 124),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2418,(R Z6158 u111 111),Z2418,Z2418⟩,⟨Z3446,(R Z7242 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R Z969 u91 91),(R Z4816 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1799,(R Z5528 u120 120),Z1799,Z1799⟩,⟨(R u53 Z2721 53),Z6506,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3696,(R Z7640 u111 111),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3753,(R Z7667 u104 104),(R u1 Z11 1)⟩,⟨(R u68 Z1015 68),(R Z4862 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),(R (R (R Z5563 u60 60) u109 109) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),(R Z6568 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4004 u78 78),(R (R Z7822 u64 64) u104 104),(R u1 Z176 1)⟩,⟨Z1205,(R (R Z4998 u15 15) u120 120),Z1205,Z1205⟩,⟨Z2047,(R (R Z5758 u60 60) u124 124),Z2047,Z2047⟩,⟨(R u121 Z2942 121),Z6831,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4387,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5138 u86 86),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2242,Z5914,Z2242,Z2242⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7058,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z666 16),(R (R Z4727 u60 60) u124 124),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5309 u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2560,Z6274,Z2560,Z2560⟩,⟨Z3539,Z7353,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3792,(R Z7696 u64 64),(R u65 Z29 65)⟩,⟨(R Z1070 u86 86),(R Z4883 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1903 117),Z5662,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),(R Z6666 u104 104),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z242,(R Z4043 u78 78),Z242,Z242⟩,⟨(R u121 Z1279 121),(R Z5022 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u109 109),(R Z5791 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2982 121),(R (R Z6882 u64 64) u111 111),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z490,(R (R Z4542 u60 60) u124 124),Z490,Z490⟩,⟨Z1485,(R (R (R (R Z5169 u60 60) u86 86) u109 109) u124 124),Z1485,Z1485⟩,⟨(R Z2292 u124 124),Z6022,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3352,(R Z7117 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4756 u78 78) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),Z5366,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z6409,Z2611,Z2611⟩,⟨Z3613,Z7514,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3833,Z7746,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1132,(R (R Z4904 u15 15) u86 86),Z1132,Z1132⟩,⟨(R u110 Z1959 110),(R Z5704 u120 120),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u117 Z2846 117),Z6732,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z322,(R Z4118 u15 15),Z322,Z322⟩,⟨Z1322,(R (R Z5052 u15 15) u120 120),Z1322,Z1322⟩,⟨(R u110 Z2175 110),(R (R (R Z5820 u60 60) u109 109) u124 124),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6965 u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4620,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1512 32),(R (R Z5205 u60 60) u124 124),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u110 (R (R Z2398 u78 78) u109 109) 110),Z6106,(R u110 (R (R Z2398 u78 78) u109 109) 110),(R u110 (R (R Z2398 u78 78) u109 109) 110)⟩,⟨Z3413,(R (R Z7162 u64 64) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z917,(R (R (R Z4781 u60 60) u78 78) u124 124),Z917,Z917⟩,⟨Z1763,(R (R Z5400 u60 60) u124 124),Z1763,Z1763⟩,⟨Z2667,(R Z6469 u104 104),Z2667,Z2667⟩,⟨Z3651,Z7588,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3880,(R (R Z7784 u104 104) u111 111),(R u68 Z160 68)⟩,⟨Z1165,(R Z4950 u15 15),Z1165,Z1165⟩,⟨Z2016,(R Z5730 u109 109),Z2016,Z2016⟩,⟨(R u57 Z2920 57),Z6768,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4237 u120 120),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u27 Z1344 27),(R (R (R Z5085 u60 60) u86 86) u124 124),(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨Z2210,(R (R Z5854 u60 60) u124 124),Z2210,Z2210⟩,⟨Z3211,Z7009,Z3211,Z3211⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4682 u60 60) u124 124),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R (R Z5274 u60 60) u124 124),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2459,Z6190,Z2459,Z2459⟩,⟨Z3472,Z7252,Z3472,Z3472⟩⟩,⟨⟨(R u4 Z978 4),(R Z4825 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1808,Z5533,Z1808,Z1808⟩,⟨(R u53 Z2726 53),(R Z6530 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3713,Z7644,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R (R Z7675 u104 104) u111 111),(R u1 Z16 1)⟩,⟨(R u53 Z1027 53),(R Z4867 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),(R (R Z5578 u60 60) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R Z6606 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z188 1),(R Z4011 u78 78),(R (R Z7834 u104 104) u111 111),(R u1 Z188 1)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5003 u15 15),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2056,(R (R Z5764 u109 109) u120 120),Z2056,Z2056⟩,⟨Z2946,Z6843,Z2946,Z2946⟩⟩,⟨⟨Z440,(R (R Z4411 u60 60) u124 124),Z440,Z440⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z5145 u60 60) u86 86) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2267 u60 60),Z5962,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7067 u64 64),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z748,(R (R Z4739 u15 15) u78 78),Z748,Z748⟩,⟨(R u32 (R u16 Z1614 16) 32),Z5333,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2582,Z6350,Z2582,Z2582⟩,⟨Z3563,(R Z7380 u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3801,(R Z7704 u64 64),(R u65 Z33 65)⟩,⟨Z1088,(R Z4888 u78 78),Z1088,Z1088⟩,⟨(R Z1919 u109 109),(R Z5672 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2808 53),(R Z6678 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z254,(R Z4084 u15 15),Z254,Z254⟩,⟨Z1296,(R (R Z5029 u15 15) u109 109),Z1296,Z1296⟩,⟨Z2151,(R Z5795 u109 109),Z2151,Z2151⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6898 u111 111),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4551,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1498,(R Z5182 u86 86),Z1498,Z1498⟩,⟨(R Z2316 u46 46),Z6038,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3359,Z7128,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4761 u78 78) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1718,Z5372,Z1718,Z1718⟩,⟨Z2635,Z6422,Z2635,Z2635⟩,⟨Z3620,(R Z7533 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3840,(R Z7753 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1146,(R (R Z4911 u15 15) u86 86),Z1146,Z1146⟩,⟨(R Z1973 u104 104),Z5710,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2869,Z6738,Z2869,Z2869⟩⟩,⟨⟨Z329,(R Z4126 u86 86),Z329,Z329⟩,⟨Z1329,(R Z5061 u86 86),Z1329,Z1329⟩,⟨(R u110 Z2179 110),(R (R (R Z5829 u60 60) u109 109) u124 124),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6973,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R (R Z4639 u60 60) u109 109) u124 124),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u32 Z1516 32),(R Z5231 u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2403,Z6126,Z2403,Z2403⟩,⟨Z3420,(R Z7187 u64 64),Z3420,Z3420⟩⟩,⟨⟨Z944,(R Z4793 u78 78),Z944,Z944⟩,⟨Z1782,Z5411,Z1782,Z1782⟩,⟨Z2679,(R Z6489 u64 64),Z2679,Z2679⟩,⟨Z3677,(R Z7615 u111 111),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3884,(R Z7800 u111 111),(R u68 Z164 68)⟩,⟨Z1176,(R Z4970 u15 15),Z1176,Z1176⟩,⟨(R Z2026 u104 104),(R (R Z5740 u60 60) u124 124),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2927 57),Z6777,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4243 u60 60) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u27 Z1349 27),(R Z5104 u86 86),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2219,(R (R Z5860 u60 60) u124 124),Z2219,Z2219⟩,⟨(R Z3235 u64 64),Z7017,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4697 u60 60) u124 124),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R (R Z5282 u60 60) u124 124),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6210 u104 104),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3493,(R Z7275 u111 111),Z3493,Z3493⟩⟩,⟨⟨(R u4 Z986 4),(R Z4842 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,Z5542,Z1816,Z1816⟩,⟨(R u53 Z2732 53),Z6541,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3726,(R Z7649 u111 111),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R (R Z7686 u64 64) u111 111),(R u65 Z21 65)⟩,⟨(R u53 Z1036 53),(R (R (R Z4873 u60 60) u78 78) u124 124),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1871,(R (R Z5585 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u53 Z2757 53),(R Z6626 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4026 u78 78),(R (R Z7847 u64 64) u111 111),(R u65 Z208 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5010 u15 15),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u57 Z2095 57),(R (R Z5771 u60 60) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2954 57),(R Z6850 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z462,(R (R Z4502 u60 60) u124 124),Z462,Z462⟩,⟨Z1470,(R (R Z5153 u86 86) u120 120),Z1470,Z1470⟩,⟨Z2272,Z5986,Z2272,Z2272⟩,⟨Z3323,Z7095,Z3323,Z3323⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R Z4744 u15 15) u78 78),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z5352,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2601,Z6362,Z2601,Z2601⟩,⟨Z3577,(R Z7495 u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3823,(R Z7730 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1097,(R (R (R Z4895 u60 60) u78 78) u124 124),Z1097,Z1097⟩,⟨Z1937,(R (R (R Z5684 u60 60) u109 109) u124 124),Z1937,Z1937⟩,⟨(R u53 Z2818 53),(R (R Z6708 u64 64) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4104 u15 15),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1305,(R (R Z5035 u15 15) u109 109),Z1305,Z1305⟩,⟨(R Z2161 u46 46),(R Z5807 u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3036 121),Z6910,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4579 u60 60) u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1502 32),(R (R Z5188 u86 86) u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2321,Z6070,Z2321,Z2321⟩,⟨Z3376,Z7135,Z3376,Z3376⟩⟩,⟨⟨Z885,(R (R Z4767 u78 78) u86 86),Z885,Z885⟩,⟨Z1736,Z5388,Z1736,Z1736⟩,⟨Z2647,Z6450,Z2647,Z2647⟩,⟨Z3637,Z7568,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3868,(R (R Z7758 u64 64) u104 104),(R u4 Z147 4)⟩,⟨Z1154,(R (R (R (R Z4918 u15 15) u60 60) u86 86) u124 124),Z1154,Z1154⟩,⟨Z1984,Z5716,Z1984,Z1984⟩,⟨(R Z2881 u64 64),(R Z6745 u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z334,(R (R Z4176 u86 86) u120 120),Z334,Z334⟩,⟨Z1335,(R (R Z5065 u86 86) u109 109),Z1335,Z1335⟩,⟨Z2186,(R (R (R Z5835 u60 60) u109 109) u124 124),Z2186,Z2186⟩,⟨(R Z3183 u46 46),Z6982,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z580 68),Z4651,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1520,(R (R Z5255 u60 60) u124 124),Z1520,Z1520⟩,⟨Z2409,Z6140,Z2409,Z2409⟩,⟨Z3427,Z7228,Z3427,Z3427⟩⟩,⟨⟨(R Z964 u91 91),(R Z4797 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1790,(R (R Z5416 u60 60) u124 124),Z1790,Z1790⟩,⟨(R Z2715 u120 120),Z6493,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3689,Z7634,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z3975 u15 15) u78 78),(R Z7806 u104 104),(R u68 Z168 68)⟩,⟨Z1180,(R (R Z4975 u15 15) u120 120),Z1180,Z1180⟩,⟨Z2032,(R (R (R Z5747 u60 60) u120 120) u124 124),Z2032,Z2032⟩,⟨(R u121 Z2932 121),Z6818,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4275,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u27 Z1363 27),(R (R Z5111 u86 86) u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2230,(R Z5864 u120 120),Z2230,Z2230⟩,⟨Z3246,(R Z7030 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z651 u109 109),Z4706,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u27 Z1571 27),(R Z5290 u109 109),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6232 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3506,(R Z7292 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u68 Z999 68),(R Z4850 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z5550,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),Z6550,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3732,(R Z7654 u104 104),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,Z7662,(R u1 Z7 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z4856 u60 60) u78 78) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),Z5558,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),(R Z6565 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3993 u78 78),(R Z7818 u104 104),(R u68 Z173 68)⟩,⟨(R u32 Z1191 32),(R Z4993 u15 15),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2042,Z5752,Z2042,Z2042⟩,⟨(R u121 Z2938 121),(R Z6828 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4306,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u27 Z1399 27) 32),(R (R Z5134 u86 86) u120 120),(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨Z2239,(R (R (R Z5870 u60 60) u120 120) u124 124),Z2239,Z2239⟩,⟨(R Z3263 u111 111),Z7055,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z658,(R (R Z4722 u60 60) u124 124),Z658,Z658⟩,⟨(R (R Z1600 u91 91) u96 96),Z5305,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6262,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3534,Z7343,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3786,Z7692,(R u65 Z26 65)⟩,⟨(R u117 Z1065 117),(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1887 53),(R Z5659 u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2762 53),Z6646,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z225,(R (R (R Z4038 u60 60) u78 78) u124 124),Z225,Z225⟩,⟨(R u121 Z1268 121),(R (R (R Z5018 u15 15) u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),(R Z5785 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2979 121),(R Z6868 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z482,Z4536,Z482,Z482⟩,⟨Z1476,(R (R (R Z5162 u60 60) u86 86) u124 124),Z1476,Z1476⟩,⟨(R Z2289 u124 124),(R Z6006 u104 104),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3339,Z7110,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R Z780 u15 15) 16),(R (R Z4750 u15 15) u78 78),(R u16 (R Z780 u15 15) 16),(R u16 (R Z780 u15 15) 16)⟩,⟨(R u65 Z1692 65),Z5362,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2608,(R Z6398 u64 64),Z2608,Z2608⟩,⟨Z3594,(R Z7506 u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3830,(R Z7738 u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1102,(R (R (R Z4901 u60 60) u78 78) u124 124),Z1102,Z1102⟩,⟨(R Z1949 u46 46),(R (R Z5699 u60 60) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2843 117),(R Z6725 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4113 u15 15),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1317,(R (R (R Z5048 u15 15) u60 60) u124 124),Z1317,Z1317⟩,⟨(R u110 Z2169 110),(R (R Z5814 u60 60) u124 124),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6958 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z546,(R (R Z4610 u60 60) u124 124),Z546,Z546⟩,⟨Z1509,Z5199,Z1509,Z1509⟩,⟨(R u110 (R Z2395 u109 109) 110),Z6094,(R u110 (R Z2395 u109 109) 110),(R u110 (R Z2395 u109 109) 110)⟩,⟨Z3386,(R Z7155 u111 111),Z3386,Z3386⟩⟩,⟨⟨(R Z913 u86 86),(R Z4777 u78 78),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1760,(R Z5395 u109 109),Z1760,Z1760⟩,⟨Z2661,Z6457,Z2661,Z2661⟩,⟨Z3645,(R Z7577 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3877,(R Z7773 u111 111),(R u4 Z156 4)⟩,⟨Z1161,(R (R (R Z4934 u15 15) u60 60) u124 124),Z1161,Z1161⟩,⟨Z2000,Z5724,Z2000,Z2000⟩,⟨(R u57 Z2916 57),(R Z6763 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4210,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1340,(R Z5077 u86 86),Z1340,Z1340⟩,⟨Z2202,(R (R (R Z5847 u60 60) u120 120) u124 124),Z2202,Z2202⟩,⟨(R u110 Z3203 110),Z7001,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z599,Z4670,Z599,Z599⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z5266,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R Z2425 u15 15),Z6162,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3469,Z7246,Z3469,Z3469⟩⟩,⟨⟨Z970,(R (R Z4818 u78 78) u109 109),Z970,Z970⟩,⟨Z1802,(R (R Z5529 u60 60) u124 124),Z1802,Z1802⟩,⟨(R u53 Z2722 53),(R Z6510 u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3707,Z7641,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R Z7670 u111 111),(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),(R Z4863 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),(R (R Z5569 u60 60) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),Z6570,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4007 u78 78),(R Z7824 u111 111),(R u1 Z180 1)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R (R Z4999 u15 15) u60 60) u124 124),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2050,Z5759,Z2050,Z2050⟩,⟨(R u121 Z2943 121),(R Z6838 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4394,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5139 u86 86),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2243,Z5923,Z2243,Z2243⟩,⟨(R (R Z3313 u96 96) u124 124),Z7059,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z742,(R (R (R Z4733 u15 15) u78 78) u86 86),Z742,Z742⟩,⟨(R u32 (R u16 Z1609 16) 32),(R (R Z5310 u60 60) u124 124),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2575,(R Z6282 u111 111),Z2575,Z2575⟩,⟨Z3540,(R Z7356 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3797,(R Z7699 u104 104),(R u65 Z30 65)⟩,⟨Z1081,(R (R Z4885 u78 78) u120 120),Z1081,Z1081⟩,⟨(R u117 Z1907 117),(R (R Z5669 u60 60) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),(R (R Z6669 u64 64) u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z248,(R Z4046 u78 78),Z248,Z248⟩,⟨(R u121 Z1280 121),(R (R Z5025 u15 15) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,(R (R Z5792 u109 109) u120 120),Z2136,Z2136⟩,⟨Z2999,(R Z6883 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4543 u60 60) u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1495,(R (R Z5171 u86 86) u109 109),Z1495,Z1495⟩,⟨(R Z2293 u124 124),(R Z6025 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3353,Z7118,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4757 u78 78) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,(R Z5369 u120 120),Z1706,Z1706⟩,⟨Z2613,Z6410,Z2613,Z2613⟩,⟨Z3614,Z7520,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3835,(R Z7747 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1135,(R (R Z4907 u15 15) u86 86),Z1135,Z1135⟩,⟨(R u110 Z1967 110),(R (R Z5705 u60 60) u124 124),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u117 Z2847 117),Z6735,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z323,(R Z4120 u15 15),Z323,Z323⟩,⟨Z1325,(R (R Z5053 u15 15) u120 120),Z1325,Z1325⟩,⟨Z2176,(R (R (R Z5825 u60 60) u109 109) u124 124),Z2176,Z2176⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6966,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R (R Z4636 u109 109) u120 120),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u32 Z1513 32),Z5206,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u110 (R (R Z2399 u78 78) u109 109) 110),Z6114,(R u110 (R (R Z2399 u78 78) u109 109) 110),(R u110 (R (R Z2399 u78 78) u109 109) 110)⟩,⟨Z3415,(R (R Z7171 u64 64) u111 111),Z3415,Z3415⟩⟩,⟨⟨(R u27 Z922 27),(R Z4785 u78 78),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1764,(R (R Z5405 u60 60) u124 124),Z1764,Z1764⟩,⟨Z2672,(R Z6470 u104 104),Z2672,Z2672⟩,⟨Z3671,(R Z7594 u111 111),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3881,(R (R Z7786 u64 64) u104 104),(R u68 Z161 68)⟩,⟨Z1166,(R Z4967 u15 15),Z1166,Z1166⟩,⟨Z2022,(R Z5731 u109 109),Z2022,Z2022⟩,⟨(R u57 Z2921 57),Z6769,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4238 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u27 Z1346 27),(R Z5086 u86 86),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2212,Z5856,Z2212,Z2212⟩,⟨(R Z3232 u64 64),(R Z7010 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z637,(R (R Z4683 u60 60) u124 124),Z637,Z637⟩,⟨(R u32 Z1555 32),Z5275,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u16 Z2461 16),Z6193,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3475,(R Z7254 u111 111),Z3475,Z3475⟩⟩,⟨⟨(R u4 Z980 4),(R Z4838 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,(R Z5534 u109 109),Z1813,Z1813⟩,⟨(R u53 Z2728 53),Z6533,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3719,Z7645,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R (R Z7677 u64 64) u104 104),(R u1 Z17 1)⟩,⟨(R u53 Z1030 53),(R (R Z4868 u78 78) u109 109),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1860 68),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),Z6610,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4012 u78 78),(R (R Z7836 u64 64) u104 104),(R u65 Z202 65)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5004 u15 15) u109 109),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2083,(R (R (R Z5765 u60 60) u109 109) u124 124),Z2083,Z2083⟩,⟨(R u57 Z2951 57),(R Z6845 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z453,(R (R Z4412 u60 60) u124 124),Z453,Z453⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5146 u86 86),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2268 u60 60),Z5966,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3317,Z7083,Z3317,Z3317⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R Z4740 u15 15) u78 78),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u32 Z1617 32),(R (R Z5337 u60 60) u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2585,Z6354,Z2585,Z2585⟩,⟨Z3566,(R (R Z7387 u64 64) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3803,(R Z7715 u111 111),(R u65 Z34 65)⟩,⟨Z1090,(R Z4889 u78 78),Z1090,Z1090⟩,⟨Z1924,(R (R Z5677 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u53 Z2809 53),Z6682,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4088 u15 15),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1299,(R (R (R Z5032 u15 15) u109 109) u120 120),Z1299,Z1299⟩,⟨Z2152,(R (R Z5799 u60 60) u124 124),Z2152,Z2152⟩,⟨(R u57 Z3013 57),(R Z6900 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z523,Z4552,Z523,Z523⟩,⟨Z1499,(R (R (R Z5184 u60 60) u86 86) u124 124),Z1499,Z1499⟩,⟨(R Z2318 u46 46),Z6050,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3372,(R Z7131 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4764 u78 78) u86 86) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,(R (R Z5379 u60 60) u124 124),Z1729,Z1729⟩,⟨Z2639,(R Z6425 u104 104),Z2639,Z2639⟩,⟨Z3632,(R (R Z7556 u64 64) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,(R Z7754 u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1150,(R (R Z4912 u15 15) u86 86),Z1150,Z1150⟩,⟨Z1977,(R Z5713 u120 120),Z1977,Z1977⟩,⟨Z2871,Z6739,Z2871,Z2871⟩⟩,⟨⟨Z330,(R Z4148 u86 86),Z330,Z330⟩,⟨Z1330,(R Z5062 u86 86),Z1330,Z1330⟩,⟨(R u110 Z2180 110),(R (R (R (R Z5832 u60 60) u109 109) u120 120) u124 124),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R Z3180 u64 64),(R Z6976 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R (R Z4640 u60 60) u109 109) u124 124),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1517,(R (R Z5232 u60 60) u124 124),Z1517,Z1517⟩,⟨Z2404,Z6129,Z2404,Z2404⟩,⟨Z3422,Z7216,Z3422,Z3422⟩⟩,⟨⟨Z947,(R Z4794 u78 78),Z947,Z947⟩,⟨Z1787,(R (R (R Z5412 u60 60) u120 120) u124 124),Z1787,Z1787⟩,⟨(R Z2690 u60 60),(R Z6490 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3679,(R (R Z7631 u64 64) u111 111),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3885,Z7801,(R u68 Z165 68)⟩,⟨Z1177,(R (R Z4971 u15 15) u109 109),Z1177,Z1177⟩,⟨(R (R Z2027 u104 104) u111 111),Z5742,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u57 Z2928 57),(R Z6778 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z384 u80 80) u104 104),Z4245,(R (R Z384 u80 80) u104 104),(R (R Z384 u80 80) u104 104)⟩,⟨(R u27 Z1350 27),(R Z5105 u86 86),(R u27 Z1350 27),(R u27 Z1350 27)⟩,⟨Z2223,(R (R Z5861 u60 60) u124 124),Z2223,Z2223⟩,⟨Z3237,(R Z7021 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4698 u60 60) u124 124),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1562 32),Z5283,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u110 Z2492 110),Z6214,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨Z3495,(R (R Z7280 u104 104) u111 111),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4846 u60 60) u78 78) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,(R Z5543 u109 109),Z1817,Z1817⟩,⟨(R u53 Z2735 53),(R Z6545 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3727,Z7650,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R Z7687 u64 64),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R Z4874 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1874 53),Z5586,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2758 53),(R Z6628 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4028 u78 78),(R (R Z7852 u64 64) u111 111),(R u65 Z212 65)⟩,⟨(R u57 Z1242 57),(R Z5011 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),(R (R Z5776 u60 60) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2955 57),(R Z6853 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z464,(R (R Z4503 u60 60) u124 124),Z464,Z464⟩,⟨Z1471,(R (R (R Z5154 u60 60) u86 86) u124 124),Z1471,Z1471⟩,⟨Z2273,Z5989,Z2273,Z2273⟩,⟨Z3331,Z7096,Z3331,Z3331⟩⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R (R Z4746 u15 15) u78 78),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5354,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2602,Z6370,Z2602,Z2602⟩,⟨Z3579,Z7499,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3826,(R (R Z7731 u64 64) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1098,(R Z4897 u78 78),Z1098,Z1098⟩,⟨Z1940,(R Z5686 u109 109),Z1940,Z1940⟩,⟨(R u53 Z2819 53),(R Z6710 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z281,(R (R Z4106 u15 15) u120 120),Z281,Z281⟩,⟨Z1310,(R (R (R Z5039 u15 15) u60 60) u124 124),Z1310,Z1310⟩,⟨(R u110 Z2163 110),(R (R Z5808 u60 60) u124 124),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u121 Z3037 121),(R Z6914 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z541,Z4596,Z541,Z541⟩,⟨(R u32 Z1503 32),(R (R Z5189 u86 86) u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u110 Z2385 110),(R Z6077 u104 104),(R u110 Z2385 110),(R u110 Z2385 110)⟩,⟨Z3380,(R Z7136 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z888,(R Z4772 u78 78),Z888,Z888⟩,⟨Z1738,Z5389,Z1738,Z1738⟩,⟨Z2648,Z6453,Z2648,Z2648⟩,⟨Z3639,Z7569,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3873,(R Z7760 u111 111),(R u4 Z152 4)⟩,⟨Z1155,(R (R Z4919 u15 15) u86 86),Z1155,Z1155⟩,⟨Z1986,(R Z5717 u109 109),Z1986,Z1986⟩,⟨Z2882,Z6746,Z2882,Z2882⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4177 u60 60) u86 86) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1336,(R (R (R Z5070 u60 60) u86 86) u124 124),Z1336,Z1336⟩,⟨Z2189,(R (R (R Z5836 u60 60) u109 109) u124 124),Z2189,Z2189⟩,⟨(R u110 Z3196 110),(R Z6986 u104 104),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4661 u60 60) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1533,Z5259,Z1533,Z1533⟩,⟨Z2412,Z6142,Z2412,Z2412⟩,⟨Z3430,Z7229,Z3430,Z3430⟩⟩,⟨⟨Z966,(R Z4798 u78 78),Z966,Z966⟩,⟨Z1792,Z5417,Z1792,Z1792⟩,⟨(R Z2716 u124 124),Z6494,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3690,Z7635,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z3976 u15 15) u78 78),(R (R Z7807 u64 64) u104 104),(R u68 Z169 68)⟩,⟨Z1181,(R (R (R Z4976 u15 15) u60 60) u124 124),Z1181,Z1181⟩,⟨Z2033,(R Z5748 u120 120),Z2033,Z2033⟩,⟨(R u121 Z2933 121),Z6819,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4298 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1367 27),(R (R (R Z5112 u60 60) u86 86) u124 124),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2235,(R (R Z5866 u60 60) u124 124),Z2235,Z2235⟩,⟨(R Z3258 u111 111),(R (R Z7035 u64 64) u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u16 Z653 16),Z4708,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1593,(R Z5291 u109 109),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6246,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3527,Z7332,Z3527,Z3527⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4851 u78 78) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),(R Z5551 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),(R Z6557 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3733,Z7655,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3741,Z7665,(R u1 Z8 1)⟩,⟨(R u68 Z1012 68),(R Z4858 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),(R Z5560 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),(R Z6566 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3994 u78 78),(R (R Z7820 u104 104) u111 111),(R u68 Z174 68)⟩,⟨(R u32 Z1197 32),(R (R Z4994 u15 15) u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2044,(R Z5753 u109 109),Z2044,Z2044⟩,⟨(R u121 Z2939 121),Z6829,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4380,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R (R (R Z5135 u60 60) u86 86) u124 124),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R Z2240 u111 111),(R Z5871 u120 120),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3293,Z7056,Z3293,Z3293⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4725 u60 60) u124 124),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R (R Z5307 u60 60) u120 120) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6266,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3536,Z7344,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3787,(R Z7694 u111 111),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),(R (R Z4881 u78 78) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1891 53),(R (R Z5660 u60 60) u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2763 53),(R Z6654 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z228,(R (R (R Z4039 u60 60) u78 78) u124 124),Z228,Z228⟩,⟨(R u121 Z1270 121),(R Z5020 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),(R (R Z5786 u60 60) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2980 121),(R Z6872 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4538 u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1479,(R Z5164 u86 86),Z1479,Z1479⟩,⟨Z2290,Z6010,Z2290,Z2290⟩,⟨Z3341,(R Z7112 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z811,(R (R Z4752 u78 78) u86 86),Z811,Z811⟩,⟨(R u65 Z1698 65),Z5364,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2609,Z6402,Z2609,Z2609⟩,⟨Z3595,Z7510,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3831,(R Z7740 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,(R (R (R Z4902 u60 60) u78 78) u124 124),Z1129,Z1129⟩,⟨(R Z1950 u46 46),(R (R (R Z5702 u60 60) u120 120) u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2844 117),(R Z6728 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z316,(R Z4114 u15 15),Z316,Z316⟩,⟨Z1319,(R Z5049 u15 15),Z1319,Z1319⟩,⟨(R u110 Z2173 110),(R (R Z5815 u60 60) u124 124),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6959,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4611 u60 60) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1510,(R Z5200 u109 109),Z1510,Z1510⟩,⟨(R u110 (R (R Z2396 u78 78) u109 109) 110),(R Z6098 u64 64),(R u110 (R (R Z2396 u78 78) u109 109) 110),(R u110 (R (R Z2396 u78 78) u109 109) 110)⟩,⟨Z3390,(R Z7157 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z914,(R Z4779 u78 78),Z914,Z914⟩,⟨Z1761,(R Z5396 u109 109),Z1761,Z1761⟩,⟨Z2665,Z6458,Z2665,Z2665⟩,⟨Z3647,Z7579,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3878,(R Z7779 u111 111),(R u4 Z157 4)⟩,⟨Z1163,(R Z4935 u15 15),Z1163,Z1163⟩,⟨Z2001,(R (R Z5728 u109 109) u120 120),Z2001,Z2001⟩,⟨(R u57 Z2917 57),Z6766,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4212,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u27 Z1342 27),(R (R Z5080 u86 86) u109 109),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2207,(R (R Z5850 u60 60) u124 124),Z2207,Z2207⟩,⟨(R u110 Z3204 110),(R Z7006 u111 111),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z609,(R Z4678 u120 120),Z609,Z609⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5269 u109 109),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R Z2426 u15 15),(R Z6166 u64 64),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3470,(R Z7247 u64 64),Z3470,Z3470⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4823 u60 60) u78 78) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1803,Z5531,Z1803,Z1803⟩,⟨(R u53 Z2724 53),Z6514,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3710,(R Z7642 u64 64),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,Z7671,(R u1 Z14 1)⟩,⟨Z1018,(R (R Z4864 u78 78) u120 120),Z1018,Z1018⟩,⟨(R u68 Z1853 68),(R (R Z5574 u60 60) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),Z6594,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4008 u78 78),(R (R Z7831 u64 64) u111 111),(R u1 Z182 1)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z5001 u15 15),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2052,Z5760,Z2052,Z2052⟩,⟨(R u121 Z2944 121),Z6839,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4406 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5140 u86 86) u109 109),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2264,Z5947,Z2264,Z2264⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7062 u104 104),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z743,(R (R Z4735 u15 15) u78 78),Z743,Z743⟩,⟨(R u32 Z1611 32),(R (R Z5311 u60 60) u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2576,Z6286,Z2576,Z2576⟩,⟨Z3543,(R Z7361 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,Z7700,(R u65 Z31 65)⟩,⟨Z1082,(R (R (R Z4886 u60 60) u78 78) u124 124),Z1082,Z1082⟩,⟨(R u117 Z1909 117),Z5670,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2806,(R (R Z6670 u64 64) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z249,(R Z4076 u15 15),Z249,Z249⟩,⟨(R Z1282 u91 91),(R (R (R Z5026 u15 15) u60 60) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2140,(R (R (R Z5793 u60 60) u109 109) u124 124),Z2140,Z2140⟩,⟨(R u57 Z3010 57),Z6891,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4544 u60 60) u124 124),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1496,(R (R (R Z5175 u60 60) u86 86) u124 124),Z1496,Z1496⟩,⟨(R Z2294 u124 124),(R Z6026 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3355,Z7119,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4758 u78 78) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R (R Z5370 u60 60) u124 124),Z1712,Z1712⟩,⟨Z2623,Z6414,Z2623,Z2623⟩,⟨Z3615,(R Z7521 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3837,Z7749,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1137,(R (R Z4909 u15 15) u86 86),Z1137,Z1137⟩,⟨(R u110 Z1968 110),(R (R Z5706 u60 60) u124 124),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u117 Z2848 117),Z6736,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z327,(R Z4122 u86 86),Z327,Z327⟩,⟨Z1326,(R (R (R Z5054 u15 15) u60 60) u124 124),Z1326,Z1326⟩,⟨Z2177,(R Z5827 u109 109),Z2177,Z2177⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6970 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4637 u60 60) u109 109) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1514 32),Z5226,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u110 (R Z2400 u78 78) 110),Z6118,(R u110 (R Z2400 u78 78) 110),(R u110 (R Z2400 u78 78) 110)⟩,⟨Z3417,(R Z7172 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u27 Z935 27),(R Z4789 u78 78),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1765,Z5407,Z1765,Z1765⟩,⟨Z2673,(R Z6481 u111 111),Z2673,Z2673⟩,⟨Z3674,(R Z7596 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3882,(R (R Z7795 u64 64) u111 111),(R u68 Z162 68)⟩,⟨Z1172,(R Z4968 u15 15),Z1172,Z1172⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5735 u60 60) u124 124),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 Z2922 57),Z6770,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4240 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u27 Z1347 27),(R Z5087 u86 86),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2215,(R (R (R Z5857 u60 60) u120 120) u124 124),Z2215,Z2215⟩,⟨(R Z3233 u64 64),(R Z7013 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z639,Z4686,Z639,Z639⟩,⟨(R u32 Z1557 32),(R Z5277 u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u16 Z2463 16),Z6202,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3489,(R Z7256 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z982 4),(R Z4840 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1814,(R Z5538 u120 120),Z1814,Z1814⟩,⟨(R u53 Z2729 53),Z6537,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3722,(R Z7646 u104 104),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R Z7679 u111 111),(R u1 Z18 1)⟩,⟨(R u53 Z1032 53),(R Z4869 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1864 68),(R Z5583 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),(R Z6618 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4019 u78 78) u109 109),(R (R (R Z7841 u64 64) u104 104) u111 111),(R u65 Z206 65)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5005 u15 15),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u57 Z2086 57),(R Z5766 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2952 57),Z6846,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z459,Z4414,Z459,Z459⟩,⟨Z1447,(R Z5147 u86 86),Z1447,Z1447⟩,⟨Z2269,Z5974,Z2269,Z2269⟩,⟨Z3319,Z7085,Z3319,Z3319⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z4742 u15 15) u78 78),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u32 (R u16 Z1618 16) 32),Z5338,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2598,Z6358,Z2598,Z2598⟩,⟨Z3572,(R (R Z7396 u64 64) u111 111),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3806,(R (R Z7720 u104 104) u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,(R (R (R Z4891 u60 60) u78 78) u124 124),Z1093,Z1093⟩,⟨Z1928,Z5678,Z1928,Z1928⟩,⟨(R u53 Z2810 53),(R Z6702 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4092 u15 15) u109 109),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1300,(R (R (R (R Z5033 u15 15) u60 60) u109 109) u124 124),Z1300,Z1300⟩,⟨(R Z2157 u46 46),(R (R Z5804 u60 60) u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6904,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z526,(R (R Z4577 u60 60) u124 124),Z526,Z526⟩,⟨Z1500,(R Z5186 u86 86),Z1500,Z1500⟩,⟨(R Z2319 u46 46),Z6061,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3373,Z7132,Z3373,Z3373⟩⟩,⟨⟨Z864,(R (R (R (R Z4765 u60 60) u78 78) u86 86) u124 124),Z864,Z864⟩,⟨Z1734,(R Z5386 u120 120),Z1734,Z1734⟩,⟨Z2645,(R Z6426 u104 104),Z2645,Z2645⟩,⟨Z3633,(R (R Z7565 u64 64) u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3861,(R (R Z7756 u104 104) u111 111),(R u4 Z145 4)⟩,⟨Z1151,(R (R (R Z4913 u15 15) u86 86) u109 109),Z1151,Z1151⟩,⟨Z1981,(R (R Z5714 u60 60) u124 124),Z1981,Z1981⟩,⟨Z2878,Z6740,Z2878,Z2878⟩⟩,⟨⟨Z332,(R Z4156 u86 86),Z332,Z332⟩,⟨Z1331,(R Z5063 u86 86),Z1331,Z1331⟩,⟨(R u110 Z2181 110),(R (R Z5833 u109 109) u120 120),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6979 u111 111),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4645 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1518,Z5234,Z1518,Z1518⟩,⟨Z2406,Z6130,Z2406,Z2406⟩,⟨Z3424,Z7220,Z3424,Z3424⟩⟩,⟨⟨Z950,(R (R Z4795 u78 78) u120 120),Z950,Z950⟩,⟨Z1788,(R Z5414 u120 120),Z1788,Z1788⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6491 u64 64),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3683,(R Z7632 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3886,(R Z7802 u64 64),(R u68 Z166 68)⟩,⟨Z1178,(R Z4973 u15 15),Z1178,Z1178⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5743 u120 120),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 Z2929 57),Z6798,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z387,Z4246,Z387,Z387⟩,⟨(R u27 Z1352 27),(R Z5106 u86 86),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2224,Z5862,Z2224,Z2224⟩,⟨Z3242,(R (R Z7026 u64 64) u104 104),Z3242,Z3242⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4699 u60 60) u124 124),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u27 Z1564 27),(R (R Z5288 u109 109) u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u111 111),(R Z6222 u111 111),(R (R (R Z2505 u80 80) u104 104) u111 111),(R (R (R Z2505 u80 80) u104 104) u111 111)⟩,⟨Z3496,(R (R Z7282 u64 64) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u4 Z989 4),(R Z4848 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,(R Z5547 u120 120),Z1818,Z1818⟩,⟨(R u53 Z2736 53),(R Z6546 u104 104),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3729,(R Z7651 u64 64),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,Z7688,(R u65 Z23 65)⟩,⟨(R u53 Z1039 53),(R Z4875 u78 78),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1879 53),Z5653,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),(R Z6630 u104 104),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4030 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5012 u15 15),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u57 Z2102 57),(R Z5779 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2956 57),(R Z6855 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z466,Z4506,Z466,Z466⟩,⟨Z1472,(R Z5156 u86 86),Z1472,Z1472⟩,⟨Z2275,Z5990,Z2275,Z2275⟩,⟨Z3333,Z7107,Z3333,Z3333⟩⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R (R (R Z4747 u15 15) u78 78) u120 120),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨Z1659,Z5356,Z1659,Z1659⟩,⟨Z2605,(R Z6377 u104 104),Z2605,Z2605⟩,⟨Z3589,Z7501,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3827,(R Z7732 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1099,(R (R (R (R Z4898 u60 60) u78 78) u120 120) u124 124),Z1099,Z1099⟩,⟨(R Z1945 u46 46),(R (R Z5690 u60 60) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2820 53),(R Z6712 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4108 u15 15) u120 120),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1311,(R Z5041 u15 15),Z1311,Z1311⟩,⟨Z2164,(R (R (R Z5811 u60 60) u120 120) u124 124),Z2164,Z2164⟩,⟨(R u121 Z3039 121),(R Z6916 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4604,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1504 32),(R (R (R Z5190 u60 60) u86 86) u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u110 Z2386 110),(R Z6078 u104 104),(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨Z3382,(R Z7139 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z899,(R Z4773 u78 78),Z899,Z899⟩,⟨Z1744,(R Z5392 u109 109),Z1744,Z1744⟩,⟨Z2649,Z6454,Z2649,Z2649⟩,⟨Z3641,(R Z7572 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3874,(R Z7762 u64 64),(R u4 Z153 4)⟩,⟨Z1157,(R (R Z4920 u15 15) u86 86),Z1157,Z1157⟩,⟨Z1990,(R Z5721 u120 120),Z1990,Z1990⟩,⟨(R Z2883 u64 64),(R Z6747 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R (R Z4178 u60 60) u86 86) u124 124),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1337,(R Z5072 u86 86),Z1337,Z1337⟩,⟨Z2194,(R Z5837 u109 109),Z2194,Z2194⟩,⟨(R u110 Z3198 110),(R Z6991 u64 64),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4662 u60 60) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5260 u109 109),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2413,(R Z6146 u104 104),Z2413,Z2413⟩,⟨Z3441,Z7230,Z3441,Z3441⟩⟩,⟨⟨(R Z967 u91 91),(R Z4814 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1796,Z5523,Z1796,Z1796⟩,⟨(R (R Z2717 u120 120) u124 124),Z6498,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3691,(R Z7637 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z3978 u78 78) u86 86),Z7810,(R u68 Z170 68)⟩,⟨Z1182,(R Z4977 u15 15),Z1182,Z1182⟩,⟨Z2036,(R Z5749 u120 120),Z2036,Z2036⟩,⟨(R u121 Z2934 121),Z6820,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4302 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1394,(R Z5114 u86 86),Z1394,Z1394⟩,⟨(R Z2236 u111 111),(R (R Z5867 u60 60) u124 124),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3259,(R Z7036 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u16 Z654 16),(R Z4714 u120 120),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1594,(R (R Z5295 u60 60) u124 124),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6250,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3528,Z7333,Z3528,Z3528⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4852 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),(R Z5555 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),(R Z6558 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3735,(R Z7657 u111 111),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32828 ok32828)
