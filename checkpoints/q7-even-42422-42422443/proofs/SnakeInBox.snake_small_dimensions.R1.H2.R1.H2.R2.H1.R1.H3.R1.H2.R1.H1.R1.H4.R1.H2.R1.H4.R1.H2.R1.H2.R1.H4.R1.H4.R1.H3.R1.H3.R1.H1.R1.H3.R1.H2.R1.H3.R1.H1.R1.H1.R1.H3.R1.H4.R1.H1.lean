import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s30287 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 3825541159) (lf 9298086849239174463532) (lf 3825541159) (lf 3825541159)) (node (lf 44535388921925) (lf 140754333909014) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 7674701308757696561188) (lf 811091) (lf 811091))) (node (node (lf 11476787339) (lf 918836587625283642) (lf 11476787339) (lf 11476787339)) (node (lf 11142328842870677880846) (lf 9371927873127721943092) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 14430134419) (lf 6493893502061884063756) (lf 14430134419) (lf 14430134419)) (node (lf 1711436586065756268) (lf 140750240579646) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7748434236364146507923) (lf 1144034160575987719) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986675349635222) (lf 1035940071327039564) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564335777) (lf 104463134605326) (lf 14564335777) (lf 14564335777)) (lf 3391773)) (node (node (lf 18143888236565) (lf 113255335444508) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681079912863791333380) (lf 125351842578516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909355) (lf 1153022669743390742) (lf 909355) (lf 909355)) (lf 3260753))) (node (node (node (lf 1335443) (lf 94566925828124) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 981879284283686956) (lf 15637815465) (lf 15637815465)) (node (lf 1062963875027697804) (lf 140754334023716) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1728691) (lf 8560118009296671146032) (lf 1728691) (lf 1728691))) (node (node (lf 112711552835723) (lf 1026932874152804428) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318323159184) (lf 9371864826031473524794) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232775720983) (lf 87970325725196) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902398014) (lf 17181425726) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1237015) (lf 139646433361925) (lf 1237015) (lf 1237015)) (node (lf 94905178124557991190806554) (lf 9298185946023162839116) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 59930430971941) (lf 1153003977911222292) (lf 59930430971941) (lf 59930430971941)) (lf 3375405)) (node (node (lf 12819030159) (lf 1026938369496236060) (lf 12819030159) (lf 12819030159)) (node (lf 127007486189767) (lf 9371972927815693402198) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224444023323630321834) (lf 140750106083354) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3440987))) (node (node (node (lf 1171591) (lf 126450682527749) (lf 1171591) (lf 1171591)) (node (lf 11068262641749675245580) (lf 8043618184630142189620) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 131405666967695) (lf 140754334187576) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023543) (lf 891809489551409200) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 113258758275150) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 8043744288718243676218) (lf 1482805) (lf 1482805)) (node (lf 1108004270019068054) (lf 107761535320076) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3416479) (lf 1153035867104346182) (lf 3416479) (lf 3416479))) (node (node (lf 3825410071) (lf 1035922479140667420) (lf 3825410071) (lf 3825410071)) (node (lf 138551150198964) (lf 8412679181188222074958) (lf 138551150198964) (lf 138551150198964)) (node (lf 108203214782563297027211302) (lf 1153018271562596372) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424565)) (node (node (lf 12013838499) (lf 138546787516444) (lf 12013838499) (lf 12013838499)) (node (lf 7047028805) (lf 9372081016405773746266) (lf 7047028805) (lf 7047028805)) (node (lf 16980484269) (lf 8560081971703559094304) (lf 16980484269) (lf 16980484269)) (lf 3359079))) (node (node (node (lf 1646737) (lf 94566926385196) (lf 1646737) (lf 1646737)) (node (lf 130304812884133) (lf 9298086853637220974644) (lf 130304812884133) (lf 130304812884133)) (node (lf 12396716465226540220432) (lf 1022435876628267088) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7047159865) (lf 104465953177656) (lf 7047159865) (lf 7047159865))) (node (node (lf 1204243) (lf 138547525812308) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 9298194943326812946490) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765696389844702937114) (lf 7010483402019495477262) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162383) (lf 15570108510) (lf 3162383) (lf 3162383))) (node (node (lf 14563942553) (lf 927843783054671900) (lf 14563942553) (lf 14563942553)) (node (lf 175926021652528) (lf 9371981930616901648462) (lf 175926021652528) (lf 175926021652528)) (node (lf 7047258185) (lf 114359142055956) (lf 7047258185) (lf 7047258185)) (lf 3490115)) (node (node (lf 125906229469349) (lf 8486340038001930223660) (lf 125906229469349) (lf 125906229469349)) (node (lf 5167996995) (lf 15234875406) (lf 5167996995) (lf 5167996995)) (node (lf 139654017630414) (lf 7674728328156437577760) (lf 139654017630414) (lf 139654017630414)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1035922479140995116) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386380) (lf 124807187529760) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023669) (lf 96768163708966) (lf 2023669) (lf 2023669))) (node (node (lf 7453250302387237781643) (lf 1026922978548154426) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 9371981916323250487348) (lf 1450033) (lf 1450033)) (node (lf 48933972369477) (lf 78074720927756) (lf 48933972369477) (lf 48933972369477)) (node (lf 208915598835820) (lf 14497054808) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 29139004497941) (lf 1135032459349426276) (lf 29139004497941) (lf 29139004497941)) (node (lf 466997) (lf 8043744298613848326220) (lf 466997) (lf 466997)) (node (lf 14497218720) (lf 882783598598979598) (lf 14497218720) (lf 14497218720)) (lf 3178785)) (node (node (lf 1279039888305635348) (lf 1035941170838618140) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 918844288368394372) (lf 1135033558256894036) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 109412288176133264657432618) (lf 103364160110614) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424597))) (node (node (node (lf 106501) (lf 112159112134684) (lf 106501) (lf 106501)) (node (lf 3020251171) (lf 1026915280557473836) (lf 3020251171) (lf 3020251171)) (node (lf 44535523139655) (lf 124807187660848) (lf 44535523139655) (lf 44535523139655)) (node (lf 958565) (lf 936852088397889584) (lf 958565) (lf 958565))) (node (node (lf 918828891447050372) (lf 1035940073541779532) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959840803) (lf 8412643141396086767674) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151174) (lf 96766418878476) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304358887615) (lf 7969930296323065118788) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1252047976952643590) (lf 1144052852273938437) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 103916399583387) (lf 9371981929517390020684) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076771388835266596) (lf 7969714097152671875092) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506477)) (node (node (lf 104464343318670) (lf 1144031961552699420) (lf 104464343318670) (lf 104464343318670)) (node (lf 127008023044291) (lf 1135024762163953750) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194637) (lf 118757591285786) (lf 7584194637) (lf 7584194637)) (lf 3162463))) (node (node (node (lf 598033) (lf 138547391594524) (lf 598033) (lf 598033)) (node (lf 11068532857727317475340) (lf 9297996781644673400884) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 936862535504150670) (lf 15235268670) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523800679) (lf 118759067680816) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436219409) (lf 1135020364855738446) (lf 5436219409) (lf 5436219409)) (node (lf 11363716797751741530148) (lf 9298122885732774887482) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1777753) (lf 1153040261258608652) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 118761215164496) (lf 3547567) (lf 3547567))) (node (node (lf 5972893717) (lf 837768490630152220) (lf 5972893717) (lf 5972893717)) (node (lf 516155) (lf 9371909873022863589454) (lf 516155) (lf 516155)) (node (lf 131407143297191) (lf 101165002326036) (lf 131407143297191) (lf 131407143297191)) (lf 3391803)) (node (node (lf 55528894308389) (lf 810742496564248620) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 1144039658134306916) (lf 13490512069) (lf 13490512069)) (node (lf 8523751535) (lf 101165807632416) (lf 8523751535) (lf 8523751535)) (lf 3506535))) (node (node (node (lf 7379454317793767374980) (lf 927840488210939956) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 1026919677798547508) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858316945) (lf 15235481688) (lf 114912858316945) (lf 114912858316945)) (node (lf 1693418338057388088) (lf 107764488110136) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1812127763) (lf 117655261069319) (lf 1812127763) (lf 1812127763)) (node (lf 12819308723) (lf 9372080998813587701818) (lf 12819308723) (lf 12819308723)) (node (lf 137453652033690) (lf 7674584203072756809742) (lf 137453652033690) (lf 137453652033690)) (lf 3424531)) (node (node (lf 32437539397651) (lf 1026922976333217820) (lf 32437539397651) (lf 32437539397651)) (node (lf 4765294659) (lf 981902372551442516) (lf 4765294659) (lf 4765294659)) (node (lf 128108608659625) (lf 9932881940) (lf 128108608659625) (lf 128108608659625)) (lf 3260741)) (node (node (lf 8412526037914533249156) (lf 7600977387255553949740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107521035) (lf 1022424877485293588) (lf 6107521035) (lf 6107521035)) (node (lf 13577312605488510992432) (lf 114359947362336) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3424627)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 8043744281021662281772) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 124805307940896) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 104464745218086) (lf 2056439) (lf 2056439))) (node (node (lf 24740957921293) (lf 102263507779642) (lf 24740957921293) (lf 24740957921293)) (node (lf 925745) (lf 7600977394952135344186) (lf 925745) (lf 925745)) (node (lf 12544308436063486623812) (lf 7231790286609372577804) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1153060609606975724) (lf 2097340) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 83418980732527781374738436) (lf 1144039658738401380) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416622745) (lf 9298122895628379537484) (lf 12416622745) (lf 12416622745)) (node (lf 827491) (lf 1153035863346249742) (lf 827491) (lf 827491)) (lf 3326241)) (node (node (lf 10805797007) (lf 117653516222492) (lf 10805797007) (lf 10805797007)) (node (lf 1026932878649892996) (lf 1144052852273938516) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941707) (lf 17181098006) (lf 1941707) (lf 1941707)) (lf 3359063))) (node (node (node (lf 1155205) (lf 117656670355484) (lf 1155205) (lf 1155205)) (node (lf 352267) (lf 9371981911925203976236) (lf 352267) (lf 352267)) (node (lf 44535523106831) (lf 15235153968) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389566549) (lf 140750106263600) (lf 8389566549) (lf 8389566549))) (node (node (lf 13892722831) (lf 1144026464464650316) (lf 13892722831) (lf 13892722831)) (node (lf 12550840499) (lf 9371873833230728282170) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038389123694614) (lf 1153022669072302092) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1148555360443678910) (lf 1153035866970128452) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14429659287) (lf 810742494416699420) (lf 14429659287) (lf 14429659287)) (node (lf 9224218816401005428890) (lf 963883575726997582) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041039229092) (lf 7010510426915794632724) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440943)) (node (node (lf 2214830105) (lf 1144034160575987740) (lf 2214830105) (lf 2214830105)) (node (lf 8486466154191170060422) (lf 1026940569324912730) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693613) (lf 6494001599448057430048) (lf 7315693613) (lf 7315693613)) (lf 3342687))) (node (node (node (lf 1384583) (lf 139647037456412) (lf 1384583) (lf 1384583)) (node (lf 103915460059301) (lf 8043699249423435006004) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 15235317828) (lf 1712209) (lf 1712209)) (node (lf 17114783959) (lf 1044931877553291312) (lf 17114783959) (lf 17114783959))) (node (node (lf 14026940559) (lf 119852807913479) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447589) (lf 981886980865081402) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691760790363645214744) (lf 1153049057351761932) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3227913) (lf 127557308317776) (lf 3227913) (lf 3227913))) (node (node (lf 10268893333) (lf 963869282075574300) (lf 10268893333) (lf 10268893333)) (node (lf 1564859) (lf 9298140911126400680014) (lf 1564859) (lf 1564859)) (node (lf 9076870067985174806694) (lf 855787293226024980) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522875)) (node (node (lf 88255274414894044227608580) (lf 810742498443296812) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14027399365) (lf 9372081023002843512934) (lf 14027399365) (lf 14027399365)) (node (lf 7449927759) (lf 936852087324147744) (lf 7449927759) (lf 7449927759)) (lf 3457387))) (node (node (node (lf 2885787659) (lf 98964972896308) (lf 2885787659) (lf 2885787659)) (node (lf 4228259883) (lf 1144013269855010868) (lf 4228259883) (lf 4228259883)) (node (lf 14027432081) (lf 15571116136) (lf 14027432081) (lf 14027432081)) (node (lf 1007707) (lf 118759604551736) (lf 1007707) (lf 1007707))) (node (node (lf 10134659219) (lf 1144031962022789206) (lf 10134659219) (lf 10134659219)) (node (lf 16577454265) (lf 8412643151291691417676) (lf 16577454265) (lf 16577454265)) (node (lf 52232909938767) (lf 7674638246268285353998) (lf 52232909938767) (lf 52232909938767)) (lf 3211543)) (node (node (lf 10404224881745549475850) (lf 1144016568389681180) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 14161584323) (lf 1135024762163740756) (lf 14161584323) (lf 14161584323)) (node (lf 128108541313192) (lf 84672461881366) (lf 128108541313192) (lf 128108541313192)) (lf 3391821)) (node (node (lf 10847144904496058220550) (lf 8412634126500250615852) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980235) (lf 15234924564) (lf 13758980235) (lf 13758980235)) (node (lf 13577312604388730732592) (lf 17181179936) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (node (lf 11879653541) (lf 9298122878036193493036) (lf 11879653541) (lf 11879653541)) (node (lf 130305886822541) (lf 936838890701586468) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 7010591507102250238000) (lf 2056403) (lf 2056403))) (node (node (lf 81000833945388945089052676) (lf 1144016568860000314) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879678120) (lf 8412634134196832010298) (lf 11879678120) (lf 11879678120)) (node (lf 12544308436063486509076) (lf 84671790792716) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1139548161054703804) (lf 891817186132803646) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 83572884127876) (lf 1135033558256893959) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957909034) (lf 9298140910026889052236) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892579) (lf 5903633724897170210836) (lf 1892579) (lf 1892579)) (lf 3309861)) (node (node (lf 12819112079) (lf 7516880924) (lf 12819112079) (lf 12819112079)) (node (lf 56630687948871) (lf 9371927891819419615318) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958059) (lf 1153018271965249562) (lf 1958059) (lf 1958059)) (lf 3227993))) (node (node (node (lf 122887) (lf 119852807454727) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 7527109350565335220276) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644899552838074382) (lf 124807187726392) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852433461) (lf 8560145030894435418160) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214731791) (lf 113255335444487) (lf 2214731791) (lf 2214731791)) (node (lf 1466531) (lf 1035930175722389562) (lf 1466531) (lf 1466531)) (node (lf 118211661586583) (lf 104463000387596) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 127556503011396) (lf 3187075) (lf 3187075))) (node (node (lf 1761431) (lf 94563637493788) (lf 1761431) (lf 1761431)) (node (lf 139100906021037) (lf 113257214541902) (lf 139100906021037) (lf 139100906021037)) (node (lf 65428391796839) (lf 7231916391796985692180) (lf 65428391796839) (lf 65428391796839)) (lf 3277107)) (node (node (lf 1319057) (lf 1144039658134208540) (lf 1319057) (lf 1319057)) (node (lf 5436416071) (lf 9298194960918998990938) (lf 5436416071) (lf 5436416071)) (node (lf 16980484325) (lf 7010555469509138186272) (lf 16980484325) (lf 16980484325)) (lf 3424613))) (node (node (node (lf 1384581) (lf 1026915281966759980) (lf 1384581) (lf 1384581)) (node (lf 103915728511117) (lf 7896134304032744914996) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843418129) (lf 1022435875957178438) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023639) (lf 936852088934760504) (lf 2023639) (lf 2023639))) (node (node (lf 11879587985) (lf 126450682986503) (lf 11879587985) (lf 11879587985)) (node (lf 103915996881045) (lf 1026922977138868282) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 6124994650483552600078) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 127557845188696) (lf 3178765) (lf 3178765))) (node (node (lf 10805780629) (lf 98963563118620) (lf 10805780629) (lf 10805780629)) (node (lf 4228325425) (lf 9298185947122674466894) (lf 4228325425) (lf 4228325425)) (node (lf 7584161895) (lf 7674701299961603538964) (lf 7584161895) (lf 7584161895)) (lf 3440961)) (node (node (lf 99517413499043) (lf 837764094328520748) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638077641) (lf 792710508485935116) (lf 15638077641) (lf 15638077641)) (node (lf 909391) (lf 7305766425083811184672) (lf 909391) (lf 909391)) (lf 3375473))) (node (node (node (lf 10403029131) (lf 1144013269854748679) (lf 10403029131) (lf 10403029131)) (node (lf 4228210703) (lf 9371909858729212428340) (lf 4228210703) (lf 4228210703)) (node (lf 6107603027) (lf 17181728862) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 140749837156408) (lf 2056411) (lf 2056411))) (node (node (lf 10403111059) (lf 1035947767908483079) (lf 10403111059) (lf 10403111059)) (node (lf 12819161239) (lf 9371873843126332932172) (lf 12819161239) (lf 12819161239)) (node (lf 1576329145188302934) (lf 1153018271159943182) (lf 1576329145188302934) (lf 1576329145188302934)) (lf 3326231)) (node (node (lf 12550627467) (lf 1026932871938015260) (lf 12550627467) (lf 12550627467)) (node (lf 8338874188302428700867) (lf 119854284357716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893003) (lf 7010555464011580047382) (lf 893003) (lf 893003)) (lf 3490127)) (node (node (lf 1035920284480454790) (lf 7896134299634698403884) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504387) (lf 1022425977131155478) (lf 14698504387) (lf 14698504387)) (node (lf 958515) (lf 96768029491236) (lf 958515) (lf 958515)) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 7046766631) (lf 9371873825534146887724) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921869) (lf 15234973722) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 1153025969217847332) (lf 811059) (lf 811059))) (node (node (lf 13624270987) (lf 927843786880041018) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567661961230) (lf 1026919678603984948) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 14698569923) (lf 7010402336126691033100) (lf 14698569923) (lf 14698569923)) (node (lf 208915598884980) (lf 13154877508) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1220629) (lf 1035953265466703877) (lf 1220629) (lf 1220629)) (node (lf 1107989974287171734) (lf 112157702914124) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 17248755873) (lf 1153025967741452302) (lf 17248755873) (lf 17248755873)) (lf 3440925)) (node (node (lf 18143888236557) (lf 963883575726948380) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571876035) (lf 1135032458745249876) (lf 125907571876035) (lf 125907571876035)) (node (lf 811083) (lf 891816090379272214) (lf 811083) (lf 811083)) (lf 3342673))) (node (node (node (lf 1597587) (lf 94560953008135) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 9298140892434703007788) (lf 15637881001) (lf 15637881001)) (node (lf 1062962225558880396) (lf 1022413883576811558) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224480056518695862450) (lf 1153022671488221232) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552868493) (lf 1026932871938015239) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 927843783457488954) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 91268860657676) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544365527102) (lf 140750239809598) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1252013892092182534) (lf 139646903238768) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 105016045559979) (lf 9371972922318135263308) (lf 105016045559979) (lf 105016045559979)) (node (lf 57731139018789) (lf 84672327663636) (lf 57731139018789) (lf 57731139018789)) (lf 3391789)) (node (node (lf 855771900466610318) (lf 1035945568885194780) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 127008023060679) (lf 1035945569556414550) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 1153025968546758682) (lf 1941613) (lf 1941613)) (lf 3473755))) (node (node (node (lf 1237127) (lf 126452897726492) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292772) (lf 8412553066105004310580) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 113813078204559) (lf 1859772) (lf 113813078204559) (lf 113813078204559)) (node (lf 1040503) (lf 1153030368069730352) (lf 1040503) (lf 1040503))) (node (node (lf 5435957261) (lf 1135020364117164037) (lf 5435957261) (lf 5435957261)) (node (lf 31339638579237) (lf 8412679170193105797178) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076770979996205891734) (lf 114358605185036) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3449251) (lf 13288325190) (lf 3449251) (lf 3449251))) (node (node (lf 5972893719) (lf 94565516541980) (lf 5972893719) (lf 5972893719)) (node (lf 138551150198956) (lf 8486466157483194499150) (lf 138551150198956) (lf 138551150198956)) (node (lf 131407277777095) (lf 846777894947979284) (lf 131407277777095) (lf 131407277777095)) (lf 3473717)) (node (node (lf 11476983971) (lf 139646433361948) (lf 11476983971) (lf 11476983971)) (node (lf 5973352521) (lf 9298194966416557129828) (lf 5973352521) (lf 5973352521)) (node (lf 15906480301) (lf 1153018272367902752) (lf 15906480301) (lf 15906480301)) (lf 3408231))) (node (node (node (lf 1384601) (lf 1135001673023848492) (lf 1384601) (lf 1384601)) (node (lf 130304812884109) (lf 9371873829932193398836) (lf 130304812884109) (lf 130304812884109)) (node (lf 12396716465226540187664) (lf 15235416144) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1693418338862825560) (lf 855785090578890808) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1543675923) (lf 139646903238740) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 9371981919621785370682) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696388194831515674) (lf 7674566188674247294990) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244303) (lf 2097246) (lf 3244303) (lf 3244303))) (node (node (lf 14564139161) (lf 102260219002908) (lf 14564139161) (lf 14564139161)) (node (lf 175926021652512) (lf 1135020364117442638) (lf 175926021652512) (lf 175926021652512)) (node (lf 7047258153) (lf 1153035863748902932) (lf 7047258153) (lf 7047258153)) (lf 3178821)) (node (node (lf 125906229502117) (lf 837764096207568940) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107537483) (lf 124804099981326) (lf 6107537483) (lf 6107537483)) (node (lf 62129856913489) (lf 107762877497376) (lf 62129856913489) (lf 62129856913489)) (lf 3539313)))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 94565516869676) (lf 3825606697) (lf 3825606697)) (node (lf 12249124496039062568972) (lf 1022425977802244128) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007267) (lf 8560081975002093977638) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 1026922978682372154) (lf 1155085) (lf 1155085)) (node (lf 401453) (lf 1135006070466281524) (lf 401453) (lf 401453)) (node (lf 48933972369429) (lf 639588119208902668) (lf 48933972369429) (lf 48933972369429)) (node (lf 141304224719037) (lf 118759873036376) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 46731190542357) (lf 1144039658134208517) (lf 46731190542357) (lf 46731190542357)) (node (lf 466985) (lf 8412679180088710447180) (lf 466985) (lf 466985)) (node (lf 17181638816) (lf 108861181181966) (lf 17181638816) (lf 17181638816)) (lf 3211553)) (node (node (lf 1279039888305635340) (lf 113257214492700) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8412634141899923931268) (lf 1144040757645852756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958125) (lf 107762206408726) (lf 1958125) (lf 1958125)) (lf 3473749))) (node (node (node (lf 172037) (lf 113258623778844) (lf 172037) (lf 172037)) (node (lf 3959791659) (lf 9298185928430976794668) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784587) (lf 936845486160740400) (lf 52232238784587) (lf 52232238784587)) (node (lf 958549) (lf 12617908272) (lf 958549) (lf 958549))) (node (node (lf 918828891648401540) (lf 112159112429644) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3959840787) (lf 8486430117691059191866) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151126) (lf 8560081960708442816524) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153061709118619886) (lf 114362363281476) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 118207768879251) (lf 1144052852743716988) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911211163) (lf 1135019264605814860) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108474179749) (lf 87970862596116) (lf 128108474179749) (lf 128108474179749)) (lf 3522861)) (node (node (lf 104464343285902) (lf 1026940568519524380) (lf 104464343285902) (lf 104464343285902)) (node (lf 127008023109831) (lf 1144031961552912470) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194605) (lf 10335535130) (lf 7584194605) (lf 7584194605)) (lf 3244383))) (node (node (node (lf 79791760605869320014184452) (lf 138547525812252) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11068532859376786243596) (lf 9371783757939645825076) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1071971074416656526) (lf 124807321206846) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523800663) (lf 11811930160) (lf 8523800663) (lf 8523800663))) (node (node (lf 9731956877) (lf 1144027563506122757) (lf 9731956877) (lf 9731956877)) (node (lf 11363716797751741530132) (lf 9371909862027747311674) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 5973401685) (lf 9396011020) (lf 5973401685) (lf 5973401685)) (node (lf 3383707) (lf 8560262142076933308496) (lf 3383707) (lf 3383707))) (node (node (lf 3825475609) (lf 918833285130780700) (lf 3825475609) (lf 3825475609)) (node (lf 8523341883) (lf 8412697195586731589710) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394310) (lf 828743701605318676) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440955)) (node (node (lf 55528894341157) (lf 7896017206044386557996) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399367) (lf 9372081021903331885156) (lf 14027399367) (lf 14027399367)) (node (lf 7584211023) (lf 8560118000500578123808) (lf 7584211023) (lf 7584211023)) (lf 3539303))) (node (node (node (lf 1138699) (lf 98964972666932) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 1035926877187506228) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448521) (lf 124809066037336) (lf 14027448521) (lf 14027448521)) (node (lf 1693417238545760312) (lf 1153029269094957112) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 5570224147) (lf 117656804786262) (lf 5570224147) (lf 5570224147)) (node (lf 12416606359) (lf 927853679062138956) (lf 12416606359) (lf 12416606359)) (node (lf 137453651968154) (lf 91268994875406) (lf 137453651968154) (lf 137453651968154)) (lf 3195157)) (node (node (lf 50029725442067) (lf 1035930175722176540) (lf 50029725442067) (lf 50029725442067)) (node (lf 97322144410151951708749891) (lf 1026938369496236116) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108541542600) (lf 127553281785876) (lf 128108541542600) (lf 128108541542600)) (lf 3227975)) (node (node (lf 8412526040113556504708) (lf 918828887621337132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893214411) (lf 1022425976996937748) (lf 13893214411) (lf 13893214411)) (node (lf 111225344864161882050265136) (lf 8560226086891635212320) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3506547)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 8412679162496524402732) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 1044959918857977888) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023651) (lf 1153025969352065062) (lf 2023651) (lf 2023651))) (node (node (lf 42334217707533) (lf 102263641997370) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703085) (lf 918836584202731578) (lf 7583703085) (lf 7583703085)) (node (lf 12544308436063486623764) (lf 81373255860236) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9445872513900345131196) (lf 17181409374) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 83418980840614172431630340) (lf 126451354222597) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716906541208) (lf 9371909871923351961676) (lf 101716906541208) (lf 101716906541208)) (node (lf 843875) (lf 9530228750) (lf 843875) (lf 843875)) (lf 3178789)) (node (node (lf 12819112091) (lf 119852807913500) (lf 12819112091) (lf 12819112091)) (node (lf 1630279) (lf 8486484176279750525014) (lf 1630279) (lf 1630279)) (node (lf 1941675) (lf 1153049058022850582) (lf 1941675) (lf 1941675)) (lf 3424599))) (node (node (node (lf 1220741) (lf 117656804573212) (lf 1220741) (lf 1220741)) (node (lf 11611234467) (lf 1135001672419770412) (lf 11611234467) (lf 11611234467)) (node (lf 61029271347279) (lf 1044959919931719728) (lf 61029271347279) (lf 61029271347279)) (node (lf 8389566517) (lf 7305766433879904206896) (lf 8389566517) (lf 8389566517))) (node (node (lf 13892706443) (lf 1144026463994478599) (lf 13892706443) (lf 13892706443)) (node (lf 12148170915) (lf 963872580610719802) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 855787292689154060) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249067261) (lf 8560262135479863541828) (lf 17249067261) (lf 17249067261))) (node (node (lf 1237139) (lf 837764092583575580) (lf 1237139) (lf 1237139)) (node (lf 9224227823600260169882) (lf 981897974504915022) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8707908163813707907236) (lf 91269397528596) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3457327)) (node (node (lf 2214830097) (lf 1035953265466703900) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489772093574) (lf 9298185953719744233562) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389501005) (lf 91270202834976) (lf 8389501005) (lf 8389501005)) (lf 3514795))) (node (node (node (lf 1646727) (lf 837764097616855084) (lf 1646727) (lf 1646727)) (node (lf 103915460059277) (lf 918833287546896436) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843434573) (lf 124807723860036) (lf 62127843434573) (lf 62127843434573)) (node (lf 2089207) (lf 140749300285488) (lf 2089207) (lf 2089207))) (node (node (lf 10805715085) (lf 125353251864660) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447573) (lf 9298140900131284402234) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564384969) (lf 6493920524759159963662) (lf 14564384969) (lf 14564384969)) (node (lf 3260681) (lf 17181573200) (lf 3260681) (lf 3260681))) (node (node (lf 10805780631) (lf 981883680853491740) (lf 10805780631) (lf 10805780631)) (node (lf 17114325179) (lf 9371927887421373104206) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 12617678868) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 95119098552483) (lf 9371756731943835041836) (lf 95119098552483) (lf 95119098552483)) (node (lf 14564270277) (lf 1144052852273938544) (lf 14564270277) (lf 14564270277)) (node (lf 909415) (lf 12617777184) (lf 909415) (lf 909415)) (lf 3506539))) (node (node (node (lf 1812062219) (lf 1135006071070359604) (lf 1812062219) (lf 1812062219)) (node (lf 4228259879) (lf 8043744285419708792884) (lf 4228259879) (lf 4228259879)) (node (lf 941365585509941392) (lf 2097379) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007675) (lf 1153040264211398712) (lf 1007675) (lf 1007675))) (node (node (lf 10403094675) (lf 1144031961552699399) (lf 10403094675) (lf 10403094675)) (node (lf 12416508055) (lf 8486430127586663841868) (lf 12416508055) (lf 12416508055)) (node (lf 69825364451415) (lf 96766553096206) (lf 69825364451415) (lf 69825364451415)) (lf 3227927)) (node (node (lf 10404368996933625331722) (lf 112155823800348) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 13624729795) (lf 1144031961552699476) (lf 13624729795) (lf 13624729795)) (node (lf 128108407095464) (lf 6789122477532624715798) (lf 128108407095464) (lf 128108407095464)) (lf 3457357)) (node (node (lf 11342766243) (lf 918828889500385324) (lf 11342766243) (lf 11342766243)) (node (lf 13893198019) (lf 124804502634516) (lf 13893198019) (lf 13893198019)) (node (lf 974965) (lf 140748226543648) (lf 974965) (lf 974965)) (lf 3408249)))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 9371909854331165917228) (lf 12416524453) (lf 12416524453)) (node (lf 1062963875027697860) (lf 15235055652) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056371) (lf 7674674293757002055728) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 1144016568994218042) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318323159184) (lf 8486421110491804434490) (lf 97318323159184) (lf 97318323159184)) (node (lf 1761367) (lf 6125039685380314759180) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 114361960628286) (lf 2089087) (lf 2089087))) (node (node (lf 810731505810817156) (lf 1135033558995271782) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751532957909018) (lf 9371927886321861476428) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1859779) (lf 6789077440436839301140) (lf 1859779) (lf 1859779)) (lf 3162407)) (node (node (lf 10403111055) (lf 138546787287068) (lf 10403111055) (lf 10403111055)) (node (lf 98530627489893313900199942) (lf 8486529212276024311894) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859787) (lf 101165404979226) (lf 1859787) (lf 1859787)) (lf 3277145))) (node (node (node (lf 188423) (lf 119855827861532) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 7600896326860307644468) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300559) (lf 15235219512) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980549861) (lf 1153025970023153712) (lf 16980549861) (lf 16980549861))) (node (node (lf 3288473615) (lf 963883579015348302) (lf 3288473615) (lf 3288473615)) (node (lf 1466515) (lf 102262098264122) (lf 1466515) (lf 1466515)) (node (lf 135804116066455) (lf 855760901323079692) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195139) (lf 17181474884) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 963864884028997660) (lf 1253401) (lf 1253401)) (node (lf 139100905971885) (lf 1135020364117213262) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731273252903) (lf 7674638249566820237332) (lf 57731273252903) (lf 57731273252903)) (lf 3309875)) (node (node (lf 2617548835) (lf 126451354222620) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 9371981937213971415130) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 7674638256163890004000) (lf 15906676941) (lf 15906676941)) (lf 3457381))) (node (node (node (lf 1646725) (lf 1026915282100977708) (lf 1646725) (lf 1646725)) (node (lf 130304812916909) (lf 8043708256622689763380) (lf 130304812916909) (lf 130304812916909)) (node (lf 12396716465226540220488) (lf 15235334214) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7986815065) (lf 12617973816) (lf 7986815065) (lf 7986815065))) (node (node (lf 14027071633) (lf 8926396500) (lf 14027071633) (lf 14027071633)) (node (lf 134702859460773) (lf 9298185936127558189114) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232909840411) (lf 1153003977508569102) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 17181638744) (lf 3195149) (lf 3195149))) (node (node (lf 12416393365) (lf 1135006070465789980) (lf 12416393365) (lf 12416393365)) (node (lf 4228325409) (lf 9371972923417646891086) (lf 4228325409) (lf 4228325409)) (node (lf 62129454243913) (lf 104463537258516) (lf 62129454243913) (lf 62129454243913)) (lf 3473729)) (node (node (lf 125905692565667) (lf 7896044227642150830124) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638143177) (lf 15234859020) (lf 15638143177) (lf 15638143177)) (node (lf 17114718439) (lf 7674701306558673305632) (lf 17114718439) (lf 17114718439)) (lf 3408241))) (node (node (node (lf 11476770955) (lf 1144013270459334708) (lf 11476770955) (lf 11476770955)) (node (lf 4228177935) (lf 8486484157588052852788) (lf 4228177935) (lf 4228177935)) (node (lf 6107619411) (lf 140753059471464) (lf 6107619411) (lf 6107619411)) (node (lf 2056379) (lf 1153049060304551992) (lf 2056379) (lf 2056379))) (node (node (lf 14161207443) (lf 119854284357639) (lf 14161207443) (lf 14161207443)) (node (lf 855785096216887446) (lf 963882476215369804) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1576329145188302926) (lf 1153022669206519822) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3162395)) (node (node (lf 14698111115) (lf 112157702848540) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 1135026961187029076) (lf 1613893) (lf 1613893)) (node (lf 892971) (lf 96767089967126) (lf 892971) (lf 892971)) (lf 3178833)) (node (node (lf 1384489) (lf 8043708252224643252268) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 1022435872735952918) (lf 14698504331) (lf 14698504331)) (node (lf 974947) (lf 8560081973902582349860) (lf 974947) (lf 974947)) (lf 3506553))))) (node (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 981879282807242796) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 140752723329050) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 1153049058962374692) (lf 679987) (lf 679987))) (node (node (lf 11476885643) (lf 102263641767994) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567661928462) (lf 9371972909123995729972) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 14698569875) (lf 7305550241306580729868) (lf 14698569875) (lf 14698569875)) (node (lf 208915598884972) (lf 972886383780364358) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 46731190509587) (lf 1035953267547095140) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989973884518550) (lf 1135019264605585484) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 17248690337) (lf 7305793436785970806798) (lf 17248690337) (lf 17248690337)) (lf 3490077)) (node (node (lf 15944730714125) (lf 981897974504865820) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 1144039658134208596) (lf 125907840311491) (lf 125907840311491)) (node (lf 811051) (lf 972880883672088598) (lf 811051) (lf 811051)) (lf 3375445))) (node (node (node (lf 1597603) (lf 98965106622492) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 9371927868729675431980) (lf 1400875) (lf 1400875)) (node (lf 1062963875027648652) (lf 1022435873809694758) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007157) (lf 855787295105073200) (lf 2007157) (lf 2007157))) (node (node (lf 774698310208405636) (lf 1035940071326973957) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959857203) (lf 7896134307331279798330) (lf 3959857203) (lf 3959857203)) (node (lf 65426915254295) (lf 846773496364531724) (lf 65426915254295) (lf 65426915254295)) (node (lf 115457101795695841518534718) (lf 7674737355146901635140) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10256777027746147745798) (lf 139646433361927) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105016045559963) (lf 1035940071998275660) (lf 105016045559963) (lf 105016045559963)) (node (lf 107598678076773038304280644) (lf 6051252713483388846100) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440941)) (node (node (lf 87971266216078) (lf 117655261069340) (lf 87971266216078) (lf 87971266216078)) (node (lf 118211393151171) (lf 9298194958719975735382) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584194661) (lf 114359544709146) (lf 7584194661) (lf 7584194661)) (lf 3490139))) (node (node (node (lf 1368199) (lf 8926396444) (lf 1368199) (lf 1368199)) (node (lf 90673421184014633310388236) (lf 8486340042399976734772) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 131405532684431) (lf 17181409379) (lf 131405532684431) (lf 131405532684431)) (node (lf 974951) (lf 114361021104176) (lf 974951) (lf 974951))) (node (node (lf 3288604689) (lf 1135020364721520718) (lf 3288604689) (lf 3288604689)) (node (lf 31339638579221) (lf 8486466146488078221370) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108004270018969750) (lf 1153035863212032012) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3482023) (lf 17181491270) (lf 3482023) (lf 3482023))) (node (node (lf 2214797333) (lf 1135001672419213340) (lf 2214797333) (lf 2214797333)) (node (lf 138551150149804) (lf 963883577471844430) (lf 138551150149804) (lf 138551150149804)) (node (lf 131407277777063) (lf 7010591491709087449108) (lf 131407277777063) (lf 131407277777063)) (lf 3522869)) (node (node (lf 8338730055520019054755) (lf 1144052852273938460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047094345) (lf 9371981942711529554020) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 7674674284960909033504) (lf 1957999) (lf 1957999)) (lf 3424615))) (node (node (node (lf 1646745) (lf 1144008872278605868) (lf 1646745) (lf 1646745)) (node (lf 6936768500368374268044) (lf 963869282075836468) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396716465226405969936) (lf 124808529166416) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1693418338862825528) (lf 8560145035292481929272) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1812111379) (lf 1035945568885194757) (lf 1812111379) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 1135009369001164858) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 104576584825607806998102042) (lf 87970459942926) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260687) (lf 17181769832) (lf 3260687) (lf 3260687))) (node (node (lf 7969822190145161576596) (lf 963872580610506780) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 175926021586976) (lf 1144027563506401358) (lf 175926021586976) (lf 175926021586976)) (node (lf 7584161865) (lf 118757188632596) (lf 7584161865) (lf 7584161865)) (lf 3195205)) (node (node (lf 6641602578041397330052) (lf 9297996777246626889772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6107553867) (lf 1022408384810631188) (lf 6107553867) (lf 6107553867)) (node (lf 62129454063665) (lf 8560172043696106668064) (lf 62129454063665) (lf 62129454063665)) (lf 3359091)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 1135001672419541036) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082885) (lf 1022431475360464928) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 1153018272770555942) (lf 2007251) (lf 2007251))) (node (node (lf 24740957888523) (lf 1035930177802911802) (lf 24740957888523) (lf 24740957888523)) (node (lf 7583703085) (lf 1144013269855240244) (lf 7583703085) (lf 7583703085)) (node (lf 46734814781461) (lf 6051198665889813790732) (lf 46734814781461) (lf 46734814781461)) (node (lf 141304224653501) (lf 1540190) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 46732801187861) (lf 1144039658604183652) (lf 46732801187861) (lf 46732801187861)) (node (lf 466969) (lf 8486466156383682871372) (lf 466969) (lf 466969)) (node (lf 17181573280) (lf 1153030365788028942) (lf 17181573280) (lf 17181573280)) (lf 3244321)) (node (node (lf 1279038238836817932) (lf 1135020364117164060) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026930679425286276) (lf 138546787516500) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941731) (lf 1153035863883120662) (lf 1941731) (lf 1941731)) (lf 3490133))) (node (node (node (lf 303109) (lf 113258757996572) (lf 303109) (lf 303109)) (node (lf 352291) (lf 9371972904725949218860) (lf 352291) (lf 352291)) (node (lf 44535523139599) (lf 1022435874480783408) (lf 44535523139599) (lf 44535523139599)) (node (lf 958517) (lf 103365904941104) (lf 958517) (lf 958517))) (node (node (lf 1171471) (lf 1135019265209892940) (lf 1171471) (lf 1171471)) (node (lf 11289668610479358230546) (lf 927843785336537146) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 103367511405016791359471638) (lf 1153018271025725452) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9445881521099734106302) (lf 936856480941473860) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1253527) (lf 1144052852273938439) (lf 1253527) (lf 1253527)) (node (lf 9224227824150620029098) (lf 1144026463994773580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134705543946405) (lf 7231862348601457147924) (lf 134705543946405) (lf 134705543946405)) (lf 3359023)) (node (node (lf 104463940632718) (lf 119854284357660) (lf 104463940632718) (lf 104463940632718)) (node (lf 7896134315035445444742) (lf 9372081014206750490710) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501029) (lf 17181130778) (lf 8389501029) (lf 8389501029)) (lf 3277151))) (node (node (node (lf 1187975) (lf 139646903238684) (lf 1187975) (lf 1187975)) (node (lf 103915728511147) (lf 918833285667848244) (lf 103915728511147) (lf 103915728511147)) (node (lf 1071971074416623758) (lf 140752723623998) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7986798679) (lf 127555160834096) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715087) (lf 1144027563506122759) (lf 10805715087) (lf 10805715087)) (node (lf 11363716796102272647188) (lf 8412697184591615311930) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5973401673) (lf 127552744914956) (lf 5973401673) (lf 5973401673)) (node (lf 3178761) (lf 1153040265822011472) (lf 3178761) (lf 3178761))) (node (node (lf 5972959257) (lf 927840484519739420) (lf 5972959257) (lf 5972959257)) (node (lf 1040447) (lf 8486484171881704013902) (lf 1040447) (lf 1040447)) (node (lf 9076870068535266394278) (lf 8560117993903508357140) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473723)) (node (node (lf 88253503491431971867082756) (lf 8043591158634331406380) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270279) (lf 1135033558256975974) (lf 14564270279) (lf 14564270279)) (node (lf 925807) (lf 1153022670414479392) (lf 925807) (lf 925807)) (lf 3359083))) (node (node (node (lf 1006739467) (lf 1026919680013271092) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 98963563380788) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448465) (lf 1044959922616074328) (lf 14027448465) (lf 14027448465)) (node (lf 1024123) (lf 114361557975096) (lf 1024123) (lf 1024123))) (node (node (lf 3422773267) (lf 1135024762902249558) (lf 3422773267) (lf 3422773267)) (node (lf 12819308711) (lf 7896134317226884448332) (lf 12819308711) (lf 12819308711)) (node (lf 1126020317460381850) (lf 1153012773601722382) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3277077)) (node (node (lf 32437539397643) (lf 102262098051100) (lf 32437539397643) (lf 32437539397643)) (node (lf 13356277955) (lf 1035945568885194836) (lf 13356277955) (lf 13356277955)) (node (lf 128108541542568) (lf 17181081620) (lf 128108541542568) (lf 128108541542568)) (lf 3342663)) (node (node (lf 1368103) (lf 7896125292435443646508) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 1022431474555158548) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510795824) (lf 10738188320) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3539315)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 8486466138791496826924) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 140752723378208) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023635) (lf 891803991993270310) (lf 2023635) (lf 2023635))) (node (node (lf 42334217805837) (lf 1135009369605242938) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703057) (lf 7896125300132025040954) (lf 7583703057) (lf 7583703057)) (node (lf 102762974708232082422267924) (lf 8559955859918876213260) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1153060609606975676) (lf 107764890763326) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 83418980840616371656237060) (lf 126452763590758) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1531963) (lf 8486484170782192386124) (lf 1531963) (lf 1531963)) (node (lf 811075) (lf 17181032462) (lf 811075) (lf 811075)) (lf 3195173)) (node (node (lf 10805764239) (lf 125351037141020) (lf 10805764239) (lf 10805764239)) (node (lf 56630687899719) (lf 981902374027870294) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958115) (lf 87971265249306) (lf 1958115) (lf 1958115)) (lf 3490135))) (node (node (node (lf 1351813) (lf 119852807454725) (lf 1351813) (lf 1351813)) (node (lf 12550774955) (lf 1144008871808729132) (lf 12550774955) (lf 12550774955)) (node (lf 52232238784527) (lf 140749300326448) (lf 52232238784527) (lf 52232238784527)) (node (lf 7852564565) (lf 104465416306736) (lf 7852564565) (lf 7852564565))) (node (node (lf 927820697673220230) (lf 113255335444485) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12148170899) (lf 981886979388637242) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 12617613324) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249059068) (lf 1153040265016705092) (lf 17249059068) (lf 17249059068))) (node (node (lf 14429642899) (lf 918828887084204060) (lf 14429642899) (lf 14429642899)) (node (lf 103916399665325) (lf 1026933971449708622) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003056068993060733092) (lf 846773496901402644) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522863)) (node (node (lf 1297054836503805968) (lf 125351842578460) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8486466157489704943750) (lf 9371972930014716657754) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389500973) (lf 6789194540624220913696) (lf 8389500973) (lf 8389500973)) (lf 3375461))) (node (node (node (lf 1187973) (lf 94566926155820) (lf 1187973) (lf 1187973)) (node (lf 103915728511141) (lf 9371864822732938641460) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523155985) (lf 140754334285892) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577781975) (lf 1153049059767681072) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879456909) (lf 125353386082388) (lf 11879456909) (lf 11879456909)) (node (lf 134702859493557) (lf 9371927876426256826426) (lf 134702859493557) (lf 134702859493557)) (node (lf 14564384921) (lf 7010429358823966933006) (lf 14564384921) (lf 14564384921)) (node (lf 3293449) (lf 140751447769168) (lf 3293449) (lf 3293449))) (node (node (lf 12416393367) (lf 1026919677798285340) (lf 12416393367) (lf 12416393367)) (node (lf 17114325179) (lf 8486529207877977800782) (lf 17114325179) (lf 17114325179)) (node (lf 62129454243941) (lf 140750106034196) (lf 62129454243941) (lf 62129454243941)) (lf 3375425)) (node (node (lf 99517145063587) (lf 7527109346167288709164) (lf 99517145063587) (lf 99517145063587)) (node (lf 15638012101) (lf 792710506875322380) (lf 15638012101) (lf 15638012101)) (node (lf 8523735119) (lf 1044938478381236256) (lf 8523735119) (lf 8523735119)) (lf 3539307))) (node (node (node (lf 2885902347) (lf 1144013269854748677) (lf 2885902347) (lf 2885902347)) (node (lf 3288653839) (lf 963869283820683316) (lf 3288653839) (lf 3288653839)) (node (lf 1728595) (lf 2097403) (lf 1728595) (lf 1728595)) (node (lf 2072827) (lf 12348801080) (lf 2072827) (lf 2072827))) (node (node (lf 12013707411) (lf 1026940570734198874) (lf 12013707411) (lf 12013707411)) (node (lf 16577405079) (lf 927853680941187148) (lf 16577405079) (lf 16577405079)) (node (lf 69825364451407) (lf 792711606051405838) (lf 69825364451407) (lf 69825364451407)) (lf 3277079)) (node (node (lf 12550627475) (lf 963882476215304220) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 1026940568519524436) (lf 14161600707) (lf 14161600707)) (node (lf 909421) (lf 7969714098252183502870) (lf 909421) (lf 909421)) (lf 3490125)) (node (node (lf 15503532199) (lf 9371864818334892130348) (lf 15503532199) (lf 15503532199)) (node (lf 14698537163) (lf 1044959918052671508) (lf 14698537163) (lf 14698537163)) (node (lf 958563) (lf 6789194542823244169252) (lf 958563) (lf 958563)) (lf 3424633)))) (node (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 8412697176895033917484) (lf 15637749925) (lf 15637749925)) (node (lf 936861435992506508) (lf 124805576376356) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859795) (lf 7969822198936891752496) (lf 1859795) (lf 1859795))) (node (node (lf 95117487743115) (lf 112159112200268) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879678096) (lf 918836586081779770) (lf 11879678096) (lf 11879678096)) (node (lf 52232775721031) (lf 6493974566855176880140) (lf 52232775721031) (lf 52232775721031)) (node (lf 14093884496544902529118) (lf 118760007204926) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 98966046916740) (lf 1144040757645852677) (lf 98966046916740) (lf 98966046916740)) (node (lf 11585104751532957843482) (lf 8486529206778466173004) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1859747) (lf 7969669061156398088212) (lf 1859747) (lf 1859747)) (lf 3227943)) (node (node (lf 12819062935) (lf 139646433132572) (lf 12819062935) (lf 12819062935)) (node (lf 98531217785703672605851654) (lf 1026938370301657174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859755) (lf 1153022670011826202) (lf 1859755) (lf 1859755)) (lf 3359067))) (node (node (node (lf 319495) (lf 125353251864604) (lf 319495) (lf 319495)) (node (lf 837764100167843978) (lf 837768492375031860) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 131405666967751) (lf 1044959920468590648) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980549813) (lf 107763951239216) (lf 16980549813) (lf 16980549813))) (node (node (lf 5435957263) (lf 1035941170838618117) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 1135009369000935482) (lf 12550824099) (lf 12550824099)) (node (lf 1108004270019068102) (lf 8560145011103226118156) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3227907) (lf 1153049061109858372) (lf 3227907) (lf 3227907))) (node (node (lf 1677910037) (lf 981879282806915100) (lf 1677910037) (lf 1677910037)) (node (lf 103916332548268) (lf 1144027563506171982) (lf 103916332548268) (lf 103916332548268)) (node (lf 108203214782563847118798918) (lf 96766955749396) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375413)) (node (node (lf 3422871587) (lf 1135033558256893980) (lf 3422871587) (lf 3422871587)) (node (lf 5436416069) (lf 1135026961187209306) (lf 5436416069) (lf 5436416069)) (node (lf 15906676909) (lf 7969786161343779700768) (lf 15906676909) (lf 15906676909)) (lf 3506533))) (node (node (node (lf 1253521) (lf 1035922479140667397) (lf 1253521) (lf 1253521)) (node (lf 130304007577741) (lf 8412643138097551884340) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396576851988690042896) (lf 124807858077766) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986815033) (lf 1044938479991849016) (lf 7986815033) (lf 7986815033))) (node (node (lf 14027202705) (lf 9060614228) (lf 14027202705) (lf 14027202705)) (node (lf 6936804533563976614036) (lf 9371972912422530613306) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696389844703002698) (lf 84671925010446) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260685) (lf 140751984640088) (lf 3260685) (lf 3260685))) (node (node (lf 14563877013) (lf 1144013269854748700) (lf 14563877013) (lf 14563877013)) (node (lf 4228259873) (lf 1035941171509903438) (lf 4228259873) (lf 4228259873)) (node (lf 7584161893) (lf 1153025968144105492) (lf 7584161893) (lf 7584161893)) (lf 3522881)) (node (node (lf 125906229436579) (lf 8043618180232095678508) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 140752723214348) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 104464342564896) (lf 16040911055) (lf 16040911055)) (lf 3441009))) (node (node (node (lf 13624254603) (lf 918836583665713157) (lf 13624254603) (lf 13624254603)) (node (lf 11142112670088564097038) (lf 981883682330198068) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 14698602707) (lf 140754334580840) (lf 14698602707) (lf 14698602707)) (node (lf 2072701) (lf 891817192441036862) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 1144034160575987717) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974287270054) (lf 981896874993287244) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1576329145188270158) (lf 7231979438893234110478) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3277083)) (node (node (lf 14698373275) (lf 1135019264605519900) (lf 14698373275) (lf 14698373275)) (node (lf 55531042021443) (lf 1144034160575987796) (lf 55531042021443) (lf 55531042021443)) (node (lf 909411) (lf 1153018271696814102) (lf 909411) (lf 909411)) (lf 3211601)) (node (node (lf 2751782949) (lf 8412643133699505373228) (lf 2751782949) (lf 2751782949)) (node (lf 8043708269824413548682) (lf 15234940950) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 1153018272636338212) (lf 974931) (lf 974931)) (lf 3539321))))) (node (node (node (node (node (lf 548899) (lf 3416479) (lf 548899) (lf 548899)) (node (lf 3825541157) (lf 1026915279752036396) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386436) (lf 1022408385615937568) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 111830139851395718072385586) (lf 6789194543922755797030) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13624369291) (lf 963872583899070522) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567259275278) (lf 9298194940028278063156) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 981902380672499858) (lf 7674485122781442850828) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1711436586065756268) (lf 108864268386374) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 46732801122323) (lf 125353251962980) (lf 46732801122323) (lf 46732801122323)) (node (lf 1515577) (lf 1144026463994544204) (lf 1515577) (lf 1515577)) (node (lf 17181638864) (lf 7674728318260832927758) (lf 17181638864) (lf 17181638864)) (lf 3522845)) (node (node (lf 18143888187405) (lf 1026933971449659420) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840344261) (lf 126451354222676) (lf 125907840344261) (lf 125907840344261)) (node (lf 614443) (lf 12617695254) (lf 614443) (lf 614443)) (lf 3391829))) (node (node (node (lf 7158066364012550996100) (lf 102263641554972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 368683) (lf 8486529189186280128556) (lf 368683) (lf 368683)) (node (lf 1695823) (lf 15235072038) (lf 1695823) (lf 1695823)) (node (lf 1024117) (lf 891816092124102704) (lf 1024117) (lf 1024117))) (node (node (lf 918813498284261508) (lf 1035940073407561804) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187619) (lf 8043708259921224646714) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 7674638245168773726220) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304358953151) (lf 891820484667686980) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1252047977019793414) (lf 139647037456496) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 103916399648923) (lf 9298194953222417596492) (lf 103916399648923) (lf 103916399648923)) (node (lf 107598678076773038304280612) (lf 6789122476433113088020) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457325)) (node (node (lf 104464343318678) (lf 1135024762163740700) (lf 104464343318678) (lf 104464343318678)) (node (lf 127007486173379) (lf 9371981935014948159574) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389533805) (lf 1153035864151556122) (lf 8389533805) (lf 8389533805)) (lf 3539291))) (node (node (node (lf 1630343) (lf 9060614172) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292748) (lf 837768494254080052) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1071971074416656582) (lf 17181728956) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 974935) (lf 1153035865627951152) (lf 974935) (lf 974935))) (node (node (lf 5436088337) (lf 1135020364117164039) (lf 5436088337) (lf 5436088337)) (node (lf 31339638464533) (lf 963872582355566650) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108003719927611542) (lf 118756651761676) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3514795) (lf 140750776680518) (lf 3514795) (lf 3514795))) (node (node (lf 3825410069) (lf 1144008871808172060) (lf 3825410069) (lf 3825410069)) (node (lf 1564735) (lf 9298122896727891165262) (lf 1564735) (lf 1564735)) (node (lf 128108608413863) (lf 7969822183543728963604) (lf 128108608413863) (lf 128108608413863)) (lf 3359035)) (node (node (lf 1351717) (lf 6862999537914772619308) (lf 1351717) (lf 1351717)) (node (lf 7047159881) (lf 1135032458745348196) (lf 7047159881) (lf 7047159881)) (node (lf 7584211047) (lf 7969822190140798730272) (lf 7584211047) (lf 7584211047)) (lf 3457383))) (node (node (node (lf 1646761) (lf 1144008872412823596) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486564) (lf 981883680853753908) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448525) (lf 1044959922079203408) (lf 14027448525) (lf 14027448525)) (node (lf 1693418338862694456) (lf 1153025970560024632) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 3422724115) (lf 117655261069317) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424645268) (lf 1144016568390123578) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 137453652033738) (lf 1153009475066789902) (lf 137453652033738) (lf 137453652033738)) (node (lf 3326223) (lf 140753058463838) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 981886979388424220) (lf 1269787) (lf 1269787)) (node (lf 175925618933792) (lf 9372081009808703979598) (lf 175925618933792) (lf 175925618933792)) (node (lf 7584161833) (lf 972858889681436692) (lf 7584161833) (lf 7584161833)) (lf 3227973)) (node (node (lf 8412490009117514285188) (lf 9371783753541599313964) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107521091) (lf 1022413882368851988) (lf 6107521091) (lf 6107521091)) (node (lf 13577312605488510992464) (lf 108862389141536) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 1144008871808499756) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082829) (lf 15235022880) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 8560118003799113007142) (lf 2007219) (lf 2007219))) (node (node (lf 42334217674763) (lf 1035930177937129530) (lf 42334217674763) (lf 42334217674763)) (node (lf 401425) (lf 9372080995515052818484) (lf 401425) (lf 401425)) (node (lf 48933972254741) (lf 846758103201513484) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664527037) (lf 15570796648) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 83417800140907063963435012) (lf 1144039658134208519) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416622761) (lf 963882477960216652) (lf 12416622761) (lf 12416622761)) (node (lf 140751985574048) (lf 114358739402766) (lf 140751985574048) (lf 140751985574048)) (lf 3277089)) (node (node (lf 10805797015) (lf 1144027563506122780) (lf 10805797015) (lf 10805797015)) (node (lf 1026932878448541828) (lf 139646433362004) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056429) (lf 127553416003606) (lf 2056429) (lf 2056429)) (lf 3539285))) (node (node (node (lf 565253) (lf 9060384796) (lf 565253) (lf 565253)) (node (lf 483371) (lf 1035922479812231212) (lf 483371) (lf 483371)) (node (lf 52232238784583) (lf 11811971120) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389566565) (lf 1044938479454978096) (lf 8389566565) (lf 8389566565))) (node (node (lf 9961593089371192508422) (lf 1144026463994478597) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482931) (lf 9298086856935755857978) (lf 1482931) (lf 1482931)) (node (lf 103367511432038939215052822) (lf 101164465455116) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153061709118619838) (lf 8560226106682844512324) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14429659287) (lf 1144052852877934716) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150620029082) (lf 9372081008709192351820) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074085041039229124) (lf 6494001592850987663380) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408175)) (node (node (lf 1318945) (lf 1135026961187029020) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 8486529214475047567450) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693645) (lf 1153049058291286042) (lf 7315693645) (lf 7315693645)) (lf 3318163))) (node (node (node (lf 1253511) (lf 139646432673799) (lf 1253511) (lf 1253511)) (node (lf 97318390292621) (lf 7896125296833490157620) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071970524325265550) (lf 1022425980218163268) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114783975) (lf 17181311024) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456911) (lf 119852807913477) (lf 11879456911) (lf 11879456911)) (node (lf 11363716797751741415444) (lf 8486484160886587736122) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 5973385289) (lf 17181016076) (lf 5973385289) (lf 5973385289)) (node (lf 3211529) (lf 13959413840) (lf 3211529) (lf 3211529))) (node (node (lf 5973155865) (lf 98961684070428) (lf 5973155865) (lf 5973155865)) (node (lf 8523341883) (lf 981897975981359182) (lf 8523341883) (lf 8523341883)) (node (lf 9076843046387410583718) (lf 1153022669609173012) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506491)) (node (node (lf 88255274414891845003001860) (lf 8412526040109193527340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012103) (lf 1144040757645934694) (lf 15638012103) (lf 15638012103)) (node (lf 8523735143) (lf 855787294031331360) (lf 8523735143) (lf 8523735143)) (lf 3391851))) (node (node (node (lf 1812045835) (lf 1035926877187244037) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 1135006070466052148) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027432137) (lf 1859678) (lf 14027432137) (lf 14027432137)) (node (lf 1040507) (lf 1153035866164822072) (lf 1040507) (lf 1040507))) (node (node (lf 82814444134824463330082835) (lf 1144031961552699397) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819308695) (lf 8043708269816829296716) (lf 12819308695) (lf 12819308695)) (node (lf 1126020317460381850) (lf 846773496498749454) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162391)) (node (node (lf 50031738724379) (lf 1135009369000722460) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 117655261069396) (lf 13624713411) (lf 13624713411)) (node (lf 1049465172316979368) (lf 1153049057888632852) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375437)) (node (node (lf 6912548903) (lf 8043699245025388494892) (lf 6912548903) (lf 6912548903)) (node (lf 14698520779) (lf 1022435872601735188) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488242360368) (lf 127554087092256) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 963864885774172204) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 936838889090973732) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 846777896827027504) (lf 2023603) (lf 2023603))) (node (node (lf 80999653353768227677749252) (lf 1135009369739460666) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318323159184) (lf 8043699252721969889338) (lf 97318323159184) (lf 97318323159184)) (node (lf 12544308434414017740820) (lf 82472767504396) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153060609606910140) (lf 882809986878046270) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 810731505810817156) (lf 1135033558256893957) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638576115755) (lf 981896876469731404) (lf 34638576115755) (lf 34638576115755)) (node (lf 1876195) (lf 140747018584078) (lf 1876195) (lf 1876195)) (lf 3227941)) (node (node (lf 12819112087) (lf 126450682986524) (lf 12819112087) (lf 12819112087)) (node (lf 47834057990211) (lf 9298140915524447191126) (lf 47834057990211) (lf 47834057990211)) (node (lf 1958091) (lf 96767358402586) (lf 1958091) (lf 1958091)) (lf 3178841))) (node (node (node (lf 1613957) (lf 119855693643804) (lf 1613957) (lf 1613957)) (node (lf 11611234443) (lf 9372080991117006307372) (lf 11611234443) (lf 11611234443)) (node (lf 52232104501263) (lf 140752723509296) (lf 52232104501263) (lf 52232104501263)) (node (lf 7852564533) (lf 855780692532379696) (lf 7852564533) (lf 7852564533))) (node (node (lf 1140973581) (lf 113258623828046) (lf 1140973581) (lf 1140973581)) (node (lf 1532083) (lf 1026922976333430842) (lf 1532083) (lf 1532083)) (node (lf 119311441649815) (lf 140750105968652) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 13154107460) (lf 3162371) (lf 3162371))) (node (node (lf 14429642899) (lf 927836086473162780) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021045) (lf 1035941170838667342) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074083391570215076) (lf 7010555462912068419604) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227955)) (node (node (lf 1319065) (lf 1135032458745249820) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 1035947768579670106) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 846773497706709024) (lf 7315497005) (lf 7315497005)) (lf 3391845))) (node (node (node (lf 1253509) (lf 981879285692973100) (lf 1253509) (lf 1253509)) (node (lf 97318390243469) (lf 927840484922605620) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418185) (lf 1022431477910601798) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023655) (lf 855787295641944120) (lf 2023655) (lf 2023655))) (node (node (lf 14026940557) (lf 126450682986501) (lf 14026940557) (lf 14026940557)) (node (lf 134702591025301) (lf 8486529196882861523002) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311374549144) (lf 81373390077966) (lf 119311374549144) (lf 119311374549144)) (node (lf 3326217) (lf 14496284760) (lf 3326217) (lf 3326217))) (node (node (lf 14563877015) (lf 1035926877187244060) (lf 14563877015) (lf 14563877015)) (node (lf 2089151) (lf 1026933972255146062) (lf 2089151) (lf 2089151)) (node (lf 7047274597) (lf 7305766418486741418004) (lf 7047274597) (lf 7047274597)) (lf 3408193)) (node (node (lf 125905424130211) (lf 7600896322462261133356) (lf 125905424130211) (lf 125905424130211)) (node (lf 14564335817) (lf 1022413881831981068) (lf 14564335817) (lf 14564335817)) (node (lf 1040495) (lf 140750106132512) (lf 1040495) (lf 1040495)) (lf 3285391))) (node (node (node (lf 9597722763) (lf 1144013270325116980) (lf 9597722763) (lf 9597722763)) (node (lf 4228259855) (lf 9298122882434240004148) (lf 4228259855) (lf 4228259855)) (node (lf 5839167571) (lf 127558583386206) (lf 5839167571) (lf 5839167571)) (node (lf 2089211) (lf 17181376568) (lf 2089211) (lf 2089211))) (node (node (lf 14161191059) (lf 1035947767908483077) (lf 14161191059) (lf 14161191059)) (node (lf 12819259559) (lf 9298086866831360507980) (lf 12819259559) (lf 12819259559)) (node (lf 69825364418639) (lf 8560081961807954444302) (lf 69825364418639) (lf 69825364418639)) (lf 3293463)) (node (node (lf 14698111123) (lf 981896874993221660) (lf 14698111123) (lf 14698111123)) (node (lf 14161633475) (lf 1035947767908483156) (lf 14161633475) (lf 14161633475)) (node (lf 893027) (lf 90170020102166) (lf 893027) (lf 893027)) (lf 3457359)) (node (node (lf 15503515811) (lf 927836086876094508) (lf 15503515811) (lf 15503515811)) (node (lf 13893197963) (lf 140752723279892) (lf 13893197963) (lf 13893197963)) (node (lf 958547) (lf 846773497975144484) (lf 958547) (lf 958547)) (lf 3449251)))) (node (node (node (node (lf 1597579) (lf 126452897726469) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 8486484153190006341676) (lf 12416589993) (lf 12416589993)) (node (lf 8707800064226900869260) (lf 140752723410980) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859763) (lf 101166881374256) (lf 1859763) (lf 1859763))) (node (node (lf 112709673787531) (lf 112155823800327) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879645328) (lf 9298077849736501100602) (lf 11879645328) (lf 11879645328)) (node (lf 65427317923927) (lf 7674566187574735667212) (lf 65427317923927) (lf 65427317923927)) (node (lf 14093884496544902529086) (lf 12751454270) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 98966248267908) (lf 138547391594608) (lf 98966248267908) (lf 98966248267908)) (node (lf 11585104749883086422042) (lf 1026932872743518284) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1876069) (lf 82473304375316) (lf 1876069) (lf 1876069)) (lf 3260711)) (node (node (lf 12819062927) (lf 981902372551442460) (lf 12819062927) (lf 12819062927)) (node (lf 118211393167559) (lf 9298185951520720978006) (lf 118211393167559) (lf 118211393167559)) (node (lf 1663147) (lf 12617728026) (lf 1663147) (lf 1663147)) (lf 3391835))) (node (node (node (lf 581639) (lf 125353386082332) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 7896044232040197341236) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 140752723574840) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443547829) (lf 1153029268558086192) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214731789) (lf 113258624057422) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 1144016568389894202) (lf 12550824083) (lf 12550824083)) (node (lf 972895731106496662) (lf 1153025967607234572) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3260675) (lf 114362497499206) (lf 3260675) (lf 3260675))) (node (node (lf 2214797335) (lf 1026915279751708700) (lf 2214797335) (lf 2214797335)) (node (lf 1135011022429913260) (lf 8043744299713359953998) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108203214782563847118798886) (lf 8560081965106489327636) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391797)) (node (node (lf 11208532131) (lf 1144040757645852700) (lf 11208532131) (lf 11208532131)) (node (lf 5973286981) (lf 1144034160576168026) (lf 5973286981) (lf 5973286981)) (node (lf 16980484301) (lf 96767761055776) (lf 16980484301) (lf 16980484301)) (lf 3539301))) (node (node (node (lf 1384593) (lf 1035922481221517356) (lf 1384593) (lf 1384593)) (node (lf 103915460010125) (lf 927840486801653812) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553901283135817486237712) (lf 1044959921408114758) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986683961) (lf 140750106329144) (lf 7986683961) (lf 7986683961))) (node (node (lf 7674638256168252850316) (lf 138547391594580) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857885867424759972) (lf 1035930176393625658) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696389844703002650) (lf 6493974567954688507918) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293453) (lf 1153049062452035672) (lf 3293453) (lf 3293453))) (node (node (lf 12416458905) (lf 918836583665713180) (lf 12416458905) (lf 12416458905)) (node (lf 3825606689) (lf 9298194954321929224270) (lf 3825606689) (lf 3825606689)) (node (lf 62129454227529) (lf 107762072190996) (lf 62129454227529) (lf 62129454227529)) (lf 3547567)) (node (node (lf 125905692598437) (lf 8412553061706957799468) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302231115) (lf 936826794463068174) (lf 5302231115) (lf 5302231115)) (node (lf 17114718415) (lf 1153025968949411872) (lf 17114718415) (lf 17114718415)) (lf 3457393))) (node (node (node (lf 10403045515) (lf 918836583665713159) (lf 10403045515) (lf 10403045515)) (node (lf 11142328850567661961254) (lf 9298140896832749518900) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 14430134467) (lf 5903597691702104670220) (lf 14430134467) (lf 14430134467)) (node (lf 1711436586065756268) (lf 936853188714823742) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14161240211) (lf 1144034161046044762) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974287270038) (lf 1026932871938080844) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 17248755921) (lf 7674701296663068655630) (lf 17248755921) (lf 17248755921)) (lf 3375389)) (node (node (lf 981886983751221386) (lf 1144026463994478620) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55531042086981) (lf 1035953265466703956) (lf 55531042086981) (lf 55531042086981)) (node (lf 909387) (lf 101165136543766) (lf 909387) (lf 909387)) (lf 3244369)) (node (node (lf 3288670247) (lf 927836088755142700) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 124804636852246) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 8560118002699601379364) (lf 974899) (lf 974899)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p30287 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c32817d045205e2e5a822c4f309ee2d42821c77d2083200436d503f82720c0281ec0d900d140ee0218045060140e63c284928f371c5436746d380961b4c3cd50378da21fbc3bf47178fde1c5a81ac90d122201a2819ceef06c140c60b180688f4b192c279847b09be1e943d9874f10360c742c086a4a05f13d45a3502d84560c72815c141029e12aa79ccef30c623ce2814c31d204a13921bac47d06ea0eb280ec67909d613a42cb901ca04f16d434250258ea21d7c3d350238cee193c2ed86ac8f271fdc3c947798f661de279bc67302de3cda810c75f0ea11f1e3f087c69f0316247c0874c902320443a3869f8cde1a7c2ff8318a03f3cb4401501d8c2a1ac22c7c58f0b160d5c774501b80ce0a8280cc67b0d26183c1964f998b563e62362c5130d89405e32485cf0d3940562cd861d09d9404e1cc853ca02315542f4500f8ada403610f8312a01702541bf840aa013204c3aa500785160d92802c3eb0835400e1ea80688df71ffc37d50018da6012a7ffc21d0ae13ff623d84aa9ff7151c2b746cb8d961c823cfc79f0d393fe60c182469fef172434e47d18fa216227fac6950c1a139a7e2c6510d5513be33d8621057a0afc7e284ee9fe7120c01348058cf613a431083328d831b044024ff188a617b27bec2b71f1d1e7e3388811102a1b2c36088030f3e3df42bc86849fdf059c7f44faf846a3eba7eccfd90f251e76409879c8d4719bc3514fed900a201c3ab4f3b8cda204440a86cb0d82200c3cf8f3a9fd708ec0bc8fb186a23ec27d7c67b06aa3eba7f4c67b056e0d441974fe78b323f9214ec139034d0a6614e805f05313f9633d83531dd13f8e33d83530d613f8633d817d1df53f7e32c813906093f763ec85ec9fb7196418244c5827212fe2628615097d3f663fb881687e70fdc1f980269faf19bc32485cf0d3d150628985409fab14642ee83ab0caa15427e9c3eb1e9d3f462d986898c621a227e7c217042214c27e6c5190a3a07e23e6c6cb0f9a1622343c6871f97162440188130f991b1e36387a48cff13d43378fc90cfe200c365879d10223c6a7e4c4f507ca175433785f30bee1a7479584dc9f8f201c3cf4fc587f2009a7e1c2351eff19ec15b8f7e9f830fc41f680269f7f1a74795cf2b0f3d3ef6043837701fe009a7ddc3390b82099a7dcc08b04d13ede14985e89f6b1f1440b4fb38a3614740134fb18cf63ebe15b83329f5b192c27b869c8ee71f843b94fab8b7e1a5a7d4c5ab08a60f7c04a84089f4f11442254fa58bd23e8e40288070fb51ae635c86e1015d3e8677687d89f3f16ac3e785e90e5a204c3ec4f4f8b863d3a7cec5c91f3719bc34f4f99852617b27cbc5bb0b413e5628b863b0b7214c27c9cddf1aba061c65f4f918a2e16f47a74f8f8cb204e417f4f8d9eda204239ac621098d1b2636487349f0b19bc7c247318e621f163fb87c49f1708bc13f47cf844e0a3413f47338f9e1622362c3990a811b0e28985c50b2e1a7c408881710321b2c36186c50fb21f14399854104fe0a141c9857b015a11247c4c4510bd93e1e06a829e9f0b089c1a6828b0d4a3d9c13f4f838b121e8c7c0c7e10fa13dfe1a8832c9e4b3c943524f7d8ce213742fb86829ef316542c58f789ef711f432c8139098d1a76337869c9ef318ec2984f7789ba10247bac79d10261dba7b9c16306253dc6117829104fd3dbe3ce8f6d9026200a7b5c7e10e653da6337822f069e0a1c3528f678e661f8440c46d38fae1b4a07dc2bb0c4603ec17f4f6586da0eba7b1c0450a8a07e2173c035042206fc0f442dd85ba183c17340a5806209640524f618dd63d7e400870a9ebb11f427440f581ee03d43114f5b85620cb27acc2af05fd3d5e28c85490b413d560df81e69ea7011c1b983eb075937ae022823303f1379628b851b07153786109821104cd0cae6f08de5077a37aa11ec32b038608f26f0c3c5078237827a8c3c90796106a7a7c67b046a16827a6c5dd1e970fac2d04f49808a0854034411781e6045a7a3c0f302b6045a7a2c25905413d0e01880a48e2b200438a4f4188de01a279fc6cb1e7b200c3434f3b89be13842fb8f398af21a1a79bc31f0c0a138a79ac6750b7218ec34945778aee1a1c40186cb0e8e1f9418c85850c0d15de2bb857b0c0e0c64799c7e90fee1d2a798c0f102393c4633c8f109e5f05dc0bd80269dfb11f433c8efd09de0fe41d74f2d90261d1a795c6c110293bae77584ee9e530e940134f278cde0d3c2eb822f0d463c96787831c9e0f144431b85b11e0d3c8e09c84c09e4306bc05681a89e3f0ac4172452f8a2e14ba78ec6590c453c6e33785d507ca1a742fe84dc9e3320741b2875d8d921d7278bc2b70c453c561c280269e2719e423e8f1187ea139a785c6330b6a1a02782c67b056e0cb23a4c66f1e161b2c4018f050e921b0440a86a10d4617cc2ba86809e0b0c6c2fc8f049e1f2054786c8070e913c2e337874710220c6c2ff86a09e130a9418c4f07839614a2782c31d0af61a02781c3d50ae13c06337879d0f3e1b2c3608803102a19fc2ba869c9dff1b843ff877a9dfb0fd477dc47d09dd3be633785d7044e1a7c2c488150f9f201c3e74ef78c4e16cc3404ef58c5a0c243334ef38ce211e426e4ef18516175c1a683610d3e3bbe3aa8eed90262042775c483090a009a774c6530d6115b602e8063054115ae2b580670ad9) (ReplayFast.packedGroup 6 0x3aea775cfc70d823baa84ec1250dde1afa84dc63b0a5d42662df8690a12f1644348509588ce0fac22350938a4a4246248908f8f1a1ef2846c5b30d01422e7b78682a0fb08bc83e503d8b6640f4843cf6f0d0141f63409069a03e0c72828c5df1f8940f623d902d87c61372814c3930a791a1e336822f0d0d409e1f284dca02712447fac7890f413e7e23e84e69f0b0dfc2924f77844215c27b4c5df0d553d7e11387b08893165c2244e799cf2198476e4f4586da0ec279cc6b70d7d3cde26586629e470f8c77946c38cde1b0a78dc03f210d3c2633990289dfb19c47bb45778cda15da778c3e31e6d1e9633987a49dd719b479c4813851a3e7a403c6791dd520063378ef08fff193480947f78cf23fd23fac5d71f091fbe2eb8f688fdb011c77e47eb89ea3c6a3f2c51320f91f8632c8f228fbf19cc78447d780763d7a3eac51320a11f4e10f903c8fa319bc83447cf8ce640b23e0c66d204d1ee62e687ce8f6f03547a2431d8ce60c72292c5110a49043e015810e8a7b144c29e41cf805a073a0e6c02d03990e060178380813700a404d40978052025a04cc0290131049601d8124825300ec09441278076049a091c03b0245044e0158112815f00e405741f1807a07c208ac02b0229074601681d0822300ac088439d807e0e721cdc03f07351a8633786a08a7f144c29f4723900e1c8a380c8070e011dc640387708f0f201c3c347b3900e1eda39bc8130e6d1e4640987c08f03204c3c840098fae00223b4c7d70ed11c7e3eb871e8dbb1f5c36e46e58fae1b923b5c7d70f011b563f786d48d7b1fbc35e47678fde1d9a38ec7ef0e391bce3f786f28ebf1fbc3b547458ebe1d12395c75f0e551c1e3af870686d71ecc1b547958f661e523c6c7b30f191dd63d987748e0b1ecc38247b18fc21f423d7c7e10fbd03be3fb80ee8f531fdc3fa47418fee1d023c4c7f70f111e0e3fb87b88ea71d4c3d8476d8ea61e0a3b2c7530ed91b5e3d786d68e331ebc38c46bb90021aea3b0c8010ec91ade3ff86b68e771ffc3d4471b8ffe1c6a303c7ed0c0d1ce63f586068e6f1f9430345898faa1622374c7d30b110dae3b0836a855b1ce415646d78e760ab236ac737055903be37480ee80971b5c02546cf8daa012a366c6cf00951afe366804a80131afc00446bd8d7a002235dc6bb001142261bf85af0c6a102c045826d038e14a2792c34f0bae19bc0b7822f1e490c663398318864319cc190431b8ce60c6a18fc673063d1a1633686849def19b477b46a58cde1a92270c67109c1139633884e489bb19c426e44df8ce2137a271c67109c5149e28885268a531444294507b808e41ea1bcc51b06f10dd602383749f8b19dc7e240a581aa02927e7c5171f9d3d960238f649f7708d47dd4fab8cea3eaa7d6c5d51f593bee33c8efa9ebb19e47ae4f5b8cf63d6a7aac2111ea908f6042823c9e8f00cc7a341178066045a0fcc04503f10ec602383b0876b011c1da43af808e0eba1d6c04707590ece02383b28d5f19dc35746ad8cee1ab2355c6770d551ac633b86b09dd319dc77441e7806a079a275c67909d513a633c84e8866719ec19944e78cf2139a276c67909d91a5633a8694815300c405440a78062029a0e2c51d03890476019811c823300cc08c40b5808202d22a8c5190aa13cc60198f30815700c4055411b8066046a08fc033023d14c628b85308a6b145c29a454f8a32153a2a6c5190a99152e28c854a83cb00d40f241e9806a07a20f5c03503d50e2e01b838a871300dc1c4438f806e0e3a1c6c03707190e4601b8390865b19ec196432f8cf60cba198c67b06613c2e3368f0a8a67145c29945378a2e14da34cc6750d311a5e33a86968d2719d434946918cea1a4283ac66d20e9405633c90149f9b01147e64de5806e379235bc6b70011421e06483b9209d4216148828b1465420e2ce823b0472188c840c47f0902009a83fc59d0b3602247d94e5f9bae397c1af8e30a0fb173c29f507b86e60eba83cc5b10396090a83bc2b706a23f7a83ac6710cde2f02839c047097d41c62888513178541be73c835f1be5384e324864b1749376668182751c25356e65c8d5b030e37721bcc3cd07a60de26acc181030e32626abcd69030e332a670ccd51ab210c46ab47bb9bb233842188dda8ea31d443af87ba9e7f19b479f4f6d845e0d3c2eb87478cda3db2365c6cb0e8d3cf63368f3ca0db18bc2d686818cda1a02393c7e10e4d40261f28ef28e5b4024396506b9dde0d8a341c66d0d053c261178f08a0d311ec27984de9edb1a04408cf6d10211dde3f08776a0cf13cc34e4f3f9e7e1d1a832c80f0eba0d82259c4b30c4541860e59060a0c70a9416447bb903a3f5a3a1c2c90f761f843a150618c6e14442d8828b044e149c12187b90fee1c9282bc28b20ad417e7b5874c9e673ccc303505d90261cb282dc05500b20a5a64ac033006200dc64a8523192141667968754a0af089c13f5055856e0bf2829c7e10f751ae601c86b8a0a3173c29e46d18fde1b4402547118f0606d43a98710a09f118c81bd03700951e6e025879b039941363dc87f71011412e25b81aa8f2f1e5c377c7ff0ddd40f60af903c8fcf201c3f38606a08b06d482286f28dd720043754f5f81c6049236dcf5f0db5412602180450609411e31b87e98fee1fa4303473f900e1cfa370c7ff0dc11e663cc90458fde)) (q (ReplayFast.packedGroup 6 0x3ba2924c7911005491e40587af0bcd3f8e2ef8fe289df13b41fd84eea1a7434c7cd50678c96419a922c1f70601490e7f0817d0b3e0cca920c55d0cc53d3628c8f4c9e2f19ec78b523f902e1ea4331523da04220747cd523b87de3bea91cc17d235d48de0fc82fca3f316c418481cb23f148d62aa85c71f6d48ce157865905fd48c60be8fe8a3eb47d4331522f8cc642dc29e522d8bbe111a39fc73f0fe548ae7cd85810631122e3a087a90fd20b2c2458666a4531994913c7a90fb948961498242a0c70c248314fb78b563eda911c2990526393a910c6610921487e3e68720a43b45fc7cd50af837242ba90dd0530f45486690a840aa42f149420392158eea1ef2909c5c924230d2c8db520f869608ac8d9520da0b20d82905c6770ca64722904c3570d61481e1498360a40b08ac18c52038bb648061ab8ee8a3db1724321855d23da3e6a802c467200942d640c881720a61ea42938665038e42d28f9d1f3103147fe1588f1f05be056c08c47b38f661f6a8fed1a3102d47ee2ae91f98a4e47d433251f78aba14928fac7b30fe5435e86b87f8a297414c8a551f38f5e17a28f8c5a70d0947be776869ca22716f488951298cf644a28f6cfa10bcd04ae010801b0256461a8f5c0f523d545a61d883ad1ea645a220fc58b0b2e107a212c4250b221072388c0c70e2211728f5c159023147a62de85308e1b031c38681b49e970e341c485bb1e95479e2c9859f08410446072818102211d9631f8536889b1d9437c4449889211328f2c5db0d61456e031915aa3bf194c8ef43b3879e0eca8f1c58b0b2e108235cc0730d7147860788118a3bf0d5c35751dd8b4e3e928edc3bb0da147662d3911a84630f142f2827f050a08b411880bd1e71475e32986b30d5d1cd632c81390e6a3f7a8eac3670bd2474e3d7875aa3a316442cf8266882f170431e86988607103c20b85a085f70c0c30b82faa39f088c8a351cd81fa01e4193817ea39703f431151c9855e188a8e3c52b0ae5471607981188dbf1c6436f51c38a560e328e0c079014d46fe37787d6a37b0aec013469f9dda3cb434f51bb8eae1d547868eed0d3d46e630f8613060146de33991b50f621d3440c869ea36b17ec30191b39f3646c67878318a35f0fd42764f29a102461c25e81351e5146b610c81e89f4b3e9434051ab87e645a28d4c21b03cd400e01b9002a34f1e1c3f951a58c8620028d1c7a90cc946863ca87faa1db13cc876519f8fe23bb48cec5d71f35466e2ff8318a33302ec05c8dba9a5b01cc05746f3818e02f466f44618de6048a22dc02b005e00b4696404988b6012423051978cae15428cac5ad0bae08bc3a34c678786319a612cc59184a14ec6365193845e0c728c8c05f00ba0c4a8c7c47b08ee2df2396c72d06c14636315862d14e1462e2e9853ca3131d4c37c5187a10213028c2c6210981460e11782829e8b0f247a25181846616828bfc7a9102d45f612b81e6a2f718ec8bac38d08351a4e11a91750d2545e633d82b71e3945de0ae811ea2eb183c19851739f1a1a128b8c2bf066145be7c68682a2db034c055516b8bba07dc2a851698bba16828b3c10d0595459615b82fea2c7189c34151618c6242828aac2b706a64554356512d8b5e44b28afc6dd0dd94576152831aa2b7017414f515987c6102a821c10d092d1a4e2e083390d2511960f682848137030c23290430135455e40d880d0d461a842ba85f30d011ab632983530d5945562cc8332a2a708bc7845151838e0b3a8a7c5c10d25453602e8118a297071c29351498bba19541d5854aa28f0f6c2b95145821a270a8a1c1cb0c6e149a8a0c5d70d4544fe3188682a27b18f4349513b860e0bfa89cc6450fd144de15c81f8a26b18fc31151338c8a199a888c5b3222144c62d685b5145144be23c84dea25b0dfc294512b83c60b92894c2b121063d6a893c3e50bb210e2852c63f2149449623383eb21c7177487151238b76448631f852ea23f160c26e511d80ee009a3d2c16f0f49446e319868085bb078c16e5119899612aa88bc4cb092144562da8242a227078c29851118b6a27ca79dcf3b0d413d7e2ec8f5ea21f154c2a6510d8c661a0a885c7371005442636886e2a20f167c135510588f611e45b751038aa614c2130c2610b4142fe23b90bea203078c87fc5bd0a6d43f62dd838ca1f715e434050f9866e1a6287bc2a5063d43d626483070ccd43ce23b8490a1e308d419650ef8562188a81bc7890f521fa424982c50ccd117e81b845ea1db190c3138f00a1d71b0434050e98c5e1a02873c2351eb5436623c90d8a1cb0fbc27350e38756111a870c3710711437e32785db0d553c0678084dd0af215fc86ec6811f1a1a7286cc6311dd63c0426e881521b11d7e3af877ea1b73bb426e90d98afe1a7286bd0530a4943562a983930a95434e7c68680a1a31e3440650cf86da0eb2866c681203e0c6a865c37f0922101c864c7730f15431e314847b099642ca862c5db0c9e0f34861c3db0a9543067e384dca17f132c25450bd8b7218ec34850bb8ffe42e633190b78f221fc285ac30705bd426e2dc909aa1670dfc80950b18d821fca343c3df0d0d42be236850ea15b18a42ab8664a157088c2b850a98f521e8208dc15b02353e162d78f84a027404c79150a788ce1432852c1e305bd428e40a8fc71e4539e673c8ee6a14316d4340509f86fe) (ReplayFast.packedGroup 6 0x5842205271a4e206d295cc16323d94ade1ea838ca56b0f3c1d852b382c60f6c26b52b181a6029a957c0d31e8544d61579134a55b0db41e48388a54701bc04c50458ca2317a092c13f208a0492950c22300d14a2603680b7015d4a1e1e683ac92ef01dc9434711877a10140c389770e2213c44ba52878196029a937c2f105d2188a8f6c223062530960798c24a3b700fc8ed51e1801a005403451c78016004c03451c381ea04628dfc36d1e8a0eb48d6c5dd0a9904460a28110a2eb0b4c7a3407b80f601f42d04f1b886a02ba6f2c3d523853786108926e98ef10c40574c6b81963d0a220c03101a601a221dc43b0882168262fc5df0d61314e1a487de989f191c23b862b0cce1fc43c084ac98970d2c115869e882f0cec20b444586e20e3a221c443088a168261cc025074e07e2125c06300ca151c2b84241848215ec125479987aa471a268c1b50f321342616c13f01d241140914c29803e02d2612c15d0231308e0fe81bb039d3076111821b0a61304e0fc801d01690b5e16b928a9823099c13680d5014d30366f081f8980f15645bf46e58dca02ba602c5190aba155c592837f170d2fbe0a6814517dd2fd68df86be97e701bc04b4bed98720d7c6144beb8a2e14748d64be982320b820a8c15123c11e6e0dd879a97cf056c8e241e98b82182c0f4869897cb004c02680a692af01dc05a453b80ce018414f4455819e0a7a0f4c5950b36167428b85190a36170419d895708aa07a40b18bf309fe4a8c5f191910626014402c81fb043e085493e928b0a760ebc225838d00ee106c053453b98de166c2ca844717ca316c29d8c709377400438781b48a7726ec61883bb17ce30342f2853a97cf00fc015814517d2031480080e3094e1bd4092453b885e00ac28c853b180e308c0a28f1a97cb14645fa8bed17ce2f942f28beb0a7710bc29d8b5c97bb1ec43a6831e83d307a422a8c150676255c8c892a303d24a2c305909917ee2f744dd8c7a97bb061c60291c117b907a64ab833b0c3a146428d81e917c61f841d84be380ca2f8a605c5e518612fa65f48f47250e00c403c8bfd008603e47d94be998062ff40c08f3117e107a619c86b30676255c951845518d2184c30e84bd0a1211445f485190a3a07a46098c0b182212745cd853b180e2ffe10a81f89737145c28c8b9b0aba2e8a0f4c95706764a8c22a81e9029a31c49448c6f1836316c1e38259005a082401f849d1862031435f86ef024e0d745fe82ef18912fa628b89bb18ee317c24e89a112ca26a44d2834b166316948f649bb8a2e14644dd445592ae0ce419d85950b36187428c851b0c1617040af92a9255a2fcc35992a306261f84033821f042a0ec4223845518c231ac6368c2d184a31642f2842f16b911560af83130a36019c2cd851722ea16542cd851b0a32057c18980670762111c0f48de52516318c5f484551662316a5f9c5c10c161a425f1c06706252cc6217849d1661115628b851b071e116c5f98c5d183a052401f845509462ffc0cb819518962f8c2188aa306962cf222ac3c315f629945b58b31039211543694be9989e2fa4629848f17e52fa6217849d17d1313e5f5848f189d2fa628b8a5915da260c5f48b4092af182c2e0895725424ab62818690a553141434852a1987631a428c85170ad61984638528182b2047a3cbc1250f2e13421cdc49d0735255e4ab8c3a937726ec4d9c5590aba26ca4abcc0f25524a8419d895725024a1a954cc0f06764a844ab92a918064aae079811ca553060c9408bdaa54f060c05f806f012e1b6e36d81b4a54b0f4494752a38a2e1464111856f00ca0c4a0f4c5170a3a07a2950d29518e14a7e796873c92af0c244ab4c058302301294ec5170a322db42ab8b6aa537184c30e84c0a53331a43308c3a9377145c28c89bb0aae26d294bc0b108954a5628b85190ad54a4e18f858709c54a4610e8268a12716bc1bf909297d304341bf8be8a51f145c28d838ca51b085c17e503b8c26187c81d528b82b6047a4abc5170a3225644ab855512a94a266078bdb030e060c5f88f4718051d461a787510fbd4a1e5ed818717e130f661e835f18654a0612c9280a50b145c28d928387a60e32940cc0f18760d7c618527f981e2f6c0c3818317e24984601527d82c601a410f821b04d149ee0bd81771f6507a610d81e8a4f3305461f835f186d49de62e8c6b09462ffa93ac21303f1444e31d8698a0b341641b24ffb8b92190c7cd4cdb8c7e444a3afc3cf1ff512ee01d84bb19b51b4e36984d087370f0c217839b0ebe1172939c2e724de16f42974ffb842e3fea681c36d071912de0ab84b719f70f3426b4ce787ea112a25dc4bb19ce00f467682f905e6340c67d835919f2084c06c829e897700f467682f905e6340c1ad8cfa897312e425d8622a4e31c2c375810ea4df06fc0f2526d842608842a7526b856e195c17f526983d20b9c10e854ca4cf0af411c832ca4cb14dc10e852ea4c716ec1c28536a4c3057408b51f78c5247da92dc043008206b2277c17d09de496a92fc17d24bb0fbc275525b82fa496c19944ef8c4213ba92dc59f047208ec403525988f6139290bc37f242d495e111815f062547be8f787f0a4ab0cdc89e47ff8a261ffa929cf6f09c549467e39026a49f42847d18fb6a49b1a046edd0b10cc537166dd8ddb06b2371285dc5cb0a26156485d524b8bbe))) (q (q (ReplayFast.packedGroup 6 0x4a3423f80351bc2009c17e830503ae4d9a9b1c34726c608d49b4817d10094da69b1833526d14de67e793778a623c0c29b53738b7a0954298853707aa3dda9b4c2350b7a1ad41a391e5056e194c7f2924b1f62059c9b4928d0c1a18949ba851326e62ef45b18a8b0ce211e41f2864509c61e8481b84c909961f845d45375937a2ee45af8a8708f20f9408684e30f421e2424984c909961f845d25373868e16f415b86b50ca64da49468625046a3ec40b385c524964d942ac9371a6e20a449b653718c8a29fc18486650ff21f1c29f87ff03da41dc5cb536d8c8a059c1a383e526da4dac29f81ed04f60bf4182812d0336403467b536b88f24daa9b6c34726da0bf49b7cbe321554db623c864502ce07b429f936b8f863f1c271528d8a6214dc1ea8f0321564a329b4c1db03be07e417e830526cf04b4189536594c22d4431c847905220c242ac86450cca1fe43f987af1f8e17a42bc84e2a6c71ad41a391e526c605f492d834509de18fc02d8059006e00d42b88534a6c71ad41a39236a6c3089c2ac85ab0ce20f948ff535f80c6085408c82e2a5ab18ac96a535da44e3eda91bd1e50cf60adc3298fe50b1e16647d88175068a18fc89a9237090e3e3c16885310a6e0f5485552378c7e00941b8876524ca0b4491b5151821a18e43d087a70f121d04383849703120dec1ad91510a6d3c560ee8f14a6b714dc93281e4a6b3392469e9357891e38f22c4c3e30b121ec481087a31de14306833847b09e6430440a535580f202a28ffcfb70f9a1f628d4c55d0b4a414c39387af22fa091c20285f0a297157431485a523e63fec14488192296099a079c2b101e52fa631e92670562439c19780f397d203cc78f91a905c12fa615891ff03ce018c10d8be8a6a707b413f53518aa617a29a7c29123e54d362ae91bea19b41b44018f2d1dda18bc2d690cd063a17fc2c08f9aa69716c438d4ff983060d9238dc28b1ff2401a13ec22f0a4e1494332866306160c341df81cd0e261c5438d86cd051e0d9405c918304fa174c0f851bf8b9a46fa9a4c4e909d612149a3c3fb004d4d160fb81c487f3120c1fc84e6a68707640e2516b8cae04e41d590e3098e45ac24083f2a68318742d04f4188e23d0299fc55d267b47f47fd4bdd8ce62f7299dc2230ae547ce2e485a51ff615748f95339957626640b78b78a0f30a2c1139078a66f1ab42cc92f4a66b11f43f05333846a3c12808c29120214cc62e98555237d4cbe23e90e49e33175c1488f190d454cb62e685d7171d1fde2d785a516051a5e34b85910fed0c8633785d7045e0d3c3d8874d0f460c8430284e2a43f0a34113921f048d48a691485e8a61b00741198c10a033170411a9018a60345fc7fd4f0b844e0a3478590790e56203a88dd11b203e1f7a976cb7707ca2cda902c2a52409301e2ae8c06a35714648d550bb8c9a42ea8fcc63723f145ee2df917aa10719ec8414efd87c63bf2974c3c32601053e1e3814ea1e718c487952e18b4e4bb28dfc5a725d104960748124a36b190c9694c4f8996313a095c057025515f62be91b4a02711e480950b38c6a42ca409c5cd102531de05e8c769e3702f478d51358a2e44d27b1c2171ec5304e1e491be819f033c60950ad8c8a42b21b5c51506d54b4606a930c8a870f3c2a151f7866e4b828ccc3f125a11e6610e8798a2fb16948fb47ff8ba21ffa349c3390d2545ae32b916aa26308648be5111817a4662379c0c90de5340e2d3911098d7169c89847e58c921f923ebc13d0fad1f5632487d48f6f087c3db407780ee31aa0acc159238912ee01c84ba92af0f2468140cb8196255a925c3572495479632791e4a20318fc88050cf8792433a7b2c3c91ec93d5601a8f54a6570a449065329852241948ec52f586a63c1215ac2b525e94c9e3a786c709c5418e3169062a64b0c64796875526470a441b0520d86924834629532183da0bf289ec33b22794c7e32991caa63b0b8c0a88300a2df45bc7cd531b8d821a0a98cc3391f8548f61a5816f247a0c7298bd025063d4c5679586a4a6271f1c29f5311869a175c987c22f0d3e200c7cd88151e1a0c642fc8682a063087c818530d8432095c1504221844215ca16bc15b05ad4c2e1c492c307194c261e180c90d7d4c1e06b80aaa60b0f5c26b53038b7e1a6216bc2d7238544860f2912103cd4c0621a845c829f083c0a786d0a5ff035496b52fd8b16166413352fb86de0e2297cc0d101694bde04380850b41150e2a1843d075d4af606b92bca5eb0acc01352f3854a314c94f82caa1df19ec87752f1861241b485890aca5df0f7c20352ed85264284975cfa30bd94ba614885e89e973d2c1c440058dc21bbc057800502454b9e2e68282a5cb0fbc2df84e725c7183434c51138b72444a970cf5b0c7a4b7e2c986989e97479c7a552cda59a106a96ec1db038943f687e8420883b107421085bb1a0503de0ac8119238a03dc27652db8c1e0bfa96cc0d325af01e47a152d58c9a132c85d52d38c4e4372968c0a1011308dc04452cf82f613aa966c5c31e861092965ceed1f5937de0e58df6a593064c2754f5388923d149568f530bba112a963c389255a0dbc22352c5875a46b41d851cb81fe472a04cc06d016e0262961c5bb0a614b0601783bd20014afe1e6806898ef01cc63b46db8db6026295ec415014d09be0dc806884cb09942c9826ea577) (ReplayFast.packedGroup 6 0x48d696f8330a32f0a648cb51f98b9a17a28cbc35103ca38d278ac5bb0a5e3c5429850c383ba009a809c5ab044e1ee412181ed038e4c72025c04b0eda1172782c0951951371e298853507920db42dd83889b7b191c6a6c4cb0ccd33ee1218553038e14c25f4cdbf1a7a06046cb41e585160a4451a41d783ca075c359937c83af07941a3933303ca075c5f4937c989f15749b143a9808e0ea40134be9868e3c1411d859f0b32164c15b832f17d2499c0be817519f6313c15b8f8f17fe41da627cc4f1a7f182434c4c4fa71a191c8fc918f1a9a46341a38d3f060e199c80987f103da1e0418281210336313c2558393089e4d749c34d3f868e0bfc17e812d031e07e46e3806709ad33ee2cc8299068e195c8248d3f1f1e33ec6a6c4cb271934fe32b8be323224cec2a5854d03ea0bcc1898057036e009c0d583a7016933ee32b834705fe04b40c78dbd1467135c67d90c283cb075c0f2919714660cd411a834723ca0adc329924b1f623ba40b3817d0b8a34fc5de8bcd178e2d8c1f286450aae4dac9b682730a7d34fe0be92ab02ce0adc2b5862b246a157469f937126c934fe54389bd05220c240868d3f1a9a4e468ad900ca46b2ecc5ac8bc3052215649b650718b2e13b2519c299210a0adc1a3924b23ca3ba4838856b0b321714199816702fa48d45198bbd178e2d8c2d8867108f20f941138f8309c54d868388bb316b228ac9b08bc2a46b48d42ae8e4ca6ff035c96b523597861564726519783ca1ad22aac5a50aaa48d43d9914283cb075c1a3880503c91e463c887d8a0274e4c9b48647174d0796359833706721a3434582b7068e07945f1901302c60c4c26b82151fbd404e807919117c60adc8c6867b202619647ef81390fc2412410a861d0626015c0db90830a12069c0d58179087602d2809d28b060e4e649c686470996199c3fe875d202606bc1488366a0274a2c9cc850908a24e449bf85190cae3c5c8cb832902ea4b5c8098377090e11cc1b88422a32f3ec40d481a70b3208ec05a843f05e6465a0f2c2b7068e3e3c9cb84ff0a0639a40f2835927130d6c6df4e698ada39a426b41e5a2ee132415b83471f1e46349c686470cce1fe4393939b065205d49ca918d271a191c33387f10f021fe43d78299068e0794809856b27121564710835d1b95404e33d85190cae177478b83770b4107969c68647231e0a6433d90130a32195c9358f1702420ddc24384ab0b420dc42e2841b03ca15745da84f116b54e6e7d881a9034e16642cf823b025a12dc26b844700c202d29cbc2b7068e3e3c9cb5399951a270c5d5810d099635929cbc299271a132c73883591c914e565468a3520f22f228fcca8d146a2f245e7855723f14e4e9b48a8914622f142ae91f89b8f0a649c684cb1b7b371c1ac835b1b794e365d58ba114f2286c830c55d20c14d069a084e6a7174b5c21053638ab22f1280dc08700f21082734c061203538767388d49091e39a26e3ce1d06ba371a0ebd36303ae444a9c0c47909c54d6e021804103554b1e956852f256b0f3c7b151a7a34e198a0ebc347100a075a809d37f231a15649ae901314f226a45f190ab021a35aa809d35d14f2404c50d51458ad20864298437786ee121a402c17d070b20142cf84ea85eb451454641e59f6e4e344fa84531405075e19c83370d6616e431d8517068e19ec1c28fb102ce075c32086590cae079417a92c726b614bc7b18025256a0f6c9c08448a58f3d14963938388920f4c9c0c1910a110bd68c682f4a58f145c9c085a107d64b1a17ac6570cb2190422884ff0a0a10ec9c982f503554e067a980770322478c2848389270a00949c0537f979e26fc5188a8924cb04341498d3c83cb463428b85e10b420f740f293872716144c9ae85590b8e2e6450d867122a316ac11391fe83cb463493281e5231e4d7454689c316ca2efc8a8900883cb29e45cc81e5135149965dd89bf1512079623c915109c9075e7d8817902ea0adc19c83370b7218ec28b867b20923c5c0f28025090e3f7c0fb81d6870b0adc8c685170b32167c11c832904764d6c9bf92650c82196432b93811e8a4e149c18385088e114428281a705ea4e4e14c938927222a3451a8bab06120a2c2658e1ca72315642e3938d0fba1ea4332866306124e3e2658a78a71b0a442f75389979e28c4544901385260c2470f4385a6fe4e049c2935b06f600dc8c6925b004e0e14809850508e603440d45013a4b60a6428481b9036e02d403481ad183a0484809938727124e2e5b28bbf09e22eaa9c4d35d14f2286c5898b4906120a4c2298e1aa6bb171c2ac84cb25aa198c9ae8a02a70f2eec5d384f116c14e0e099938305f546868c880b4a0274e1c8d08b2d177e404c5d551a18ab246845cc8a1b13522c4c5a484791dfb16ac04a84531df94686265918f09564684331538797762e9c59490138996404a932c037056e19ec8248f1721060dc4243813301f60c148c88f491f7b06dc0d34f7987123d8e93285710a5d07962dc863b26b600dc28b862323963ef41b885a1090e079417e8de11ec63de20f2c63b0b7230740f283131ef204c47b18304a70b135c0ab816305f54dfe9ad806707aa4dfa9c1c61525160bd408053819f9e07e29bfc1e50a614d8e9b1937d868e1ad49bdcf050b323ba29b4c6450b8e156429f90b70cc94d9e2d5824683af0adc82485171e2e)) (q (ReplayFast.packedGroup 6 0x9c2658079198e39a465452199a6215fc90c512192e2279c5508095055e0a4c2d583e324322b741c19121262e0b649b0801f004602a408c856d19514c5e69e936b192544861f18095052616ac08182e3038e07740f082410e521cac3ba87e308160dec890855323f10e0e16893610eca14c41c1837121564b0632b9134a4330dfc90c917ca34f469c24a520d83ba3fca781c55d0cc61fe482987af22fa17c470bc37b08a2106a647c0dd019e04ec4f382930d6a18ac70b8a4b06123c0c56e863b26062a844b8810d012a323c08f856d1c553c0e2d581cb0aba47ec29385ff0e85385e06e80cf0276279c14986b50c7a4c0c5508971012a385a647cd3526d6323a70bce2b26d632d209dc0dd0d6a033c2e08f031c2e1a2c5258971021a0c2414892c102ce04ec70f8d4904b24a049c6413b9136226409d8add0aba4832960c33f25164e4469e520d97c64a2c99d8d6a827708fc5f1928b183a34f418982590fa604ec64992a71a55443e22985e6a053172c2ae85a506fe114c8be87b38f66179a70bc0cf01ba3c0c5258971021a0c2414890291a86385c8ad811ea0534a2c9c88d349cb7396c9458d529e07037435a85c10cea033c31e833b26062a841488f03275a2b72781c2af2202336c9ba90a5183a195c7814f89a62e4e526a2c293045616ac23c816f150e0d6c6a2808b0122443c12181c720520c7c3a6874f0f5e1b1c7c4502985460aac171810302a240a40c48d711b2a1c0c09185050f121bd46d292c1092d443e390872b0f3a1f8c7c4c4e307ba15fc7c48420a05347140ac856d1b7d3516123818b0e0a1ca2543c16f08f20a4c11587cf0e9a1d2c3a78f2d0e4e1e24363875526ce138c1b2808b07ba061c211837b092d2926149822b06c21d6c3ab87271e1a4d9c18e81851a791cc60c08d9a867f366c9558d4881bb033c3598731150e03745728a8b0612421490640dd867e0d5c9258ee923ca0a6484285c501ba292457083090ab2385c9b78e2e950f35145728357150d35161ab93b9150f0a648428349068638923dcc5cd1ed61ebc3dc910f1f6d1cc606786b31a8a4eec339873115160c24152835723ca2f3462985130c8a122c3a54731819e1acc6a293bb06ae492c77491e50b8a037606e8a8706124f0206ec6450ab20d24117829120520c1c18480dd02720bec0f6827f0e6214fa814c6450ab218ac9b48665265607b43fc902901b94f069958a86a7772b94524862b061217341ab924b23ca2abc57092d50ab219149b48ac90cca07b43fc90298e6a1f1c8144d459a8a4eea9d8cf6b0f5e09fc2f4910f83da443a6a2c6b30ca60d5c92582af0b1e47946a28b63179a0d2411789c1276e2f1c9d8831d02ce05bc80e8bbca76f0abc31f81e325194ec63a587a90e9a1f1c2ab90ad0ffe0c1c7c78ba89a8b1acc1ab8ee90b8a4794157924b0ca618ac1a4822f05224f049e2831d02ce05bc6a2925d17724edc9d84d4586ae194c359867726ea40746a253c58e9a3cb47b5875504fe0d849e1c1ed060e0bf29e0c62b131a26f496a93b7134d4c961179324a77f154c66d4ff3a4ba43940bd81771fe54d0e1599342a77b176c327854ca7771acc57293b98c560d5c92582af23ca2abc57092d515924ede7ef8f8f03da0c1c9b453b58996124a245c62b09154ece1e98388a7632d445cb92d517714ebe23c83e509c54eb62e68d30a68708cc9a153a587d64e929d5c3e51e11099601a803104c94e5e22583dd0f61100e20185eca6c31d949b08530a6eb440466d913506e24d8288cc64722314d96237838ca6c30f541c4519788ce44ae1f584209f7317347db4e198c7e44aa6a2cbb3177a2c642e682911a630dfc9b64ce1859e06340e38fb899ab02542db8246997b0d4487347bb9aa632d40c38dd283af087c14b40cf83ae465c1a9936121ce033c11a86b3197a0adc32983330f764aac0868c5f19aa0c246a24cd5a3220adc0bc80b519aa33840d58305036e08541894ce185e609d46984cbd85222a2a3ddc291138103765458a7714c24b5454340cf86a6033a06cc23505620cd419840cfa6c2439c11a86b3056e194c999833323ca3f9462f85c50b2a38648ad82590a7640347bb82fd04260a7c0fc80cf01ba036401283af1cc24e5c15b82ff01f24aac0b3867b02fa3e3c24386230c4a4dd49b28ce1197a1eea9b2d36516c532f608681871516156465e4e19a55634dc70c8be3215638e49d5810d151615645434e199c324e5c0868a8b150e298496a8f8f14ed4eae4e085591379439e19a90e6a7530f942724ff18b963fc29d3c5590bd14d861a99360a74b119c2255361a6c24dea9d1c4e909d618842cf8330a743154c9cfc63f1e294e5e184895aa6c34d840be9396a73b177c7f253618d660a6484286b3272e0c948f2924b246e3ba42b585c51c724d849cdcbc70aae2f329b0c55d26c14e5e3599396a7330ccc2cc859f0d6218542765397868a3f9e158841986a63f9c1994411882210642d0539588f24df29c9c10d1aa5465e8cb93190d694e366cd8dc9030632ba844d0530ee642228fdc5a523f54e1e030933aa6fb0f8c271537180f6029a608cc1100f209b29b6c5a50aba45f43d985e8a6d70354055535d8b16165c20d519783ae465a1b7c36f071d4c762df90048a4b28b451a8a2513ea18d42d2855d08f20dfc1f185252436138a96fc2931c55) (ReplayFast.packedGroup 6 0x4ec1b280ad08a229e40d78659265e04e44f381a483bf03744ae887b10ee095412f81db03be3fcc540816f1952365c955856c902714442d2855d26da17a41bd87dd0fb640143d4873314c604ec1f28a79265e2a0209dc62b02751d966f086571826153a298c2910132027c06e86b5019e14c43acc309265514c63158a55069208bc2e685a91a622a1431d85b92226257419e87590a6217a43ee87db0f523f1c786872906320c7454085ff02ce198c7ae938e8a63257452a86730aa614c412a8c2f191e16241fc8a808eb3173411783490eb20d842a985590eb614bc5448f6b255a195c13f81ed0a9d1c967e38f0d0dbf138c320c587063914963158dbc8a3f11dc88b448d86fe45f21c1c07902fd03ae1c684248133037435a863d07064c0c2df83ff013e0a446ea82c10cea18ac0678299186203ac2d5822b091a147c2928e4d01321b7c0e382d90f32090c69e84411c7a1c9424787a91c92198c27f85030c82279c5f446df8522037404f8dd5053218ac1c180eb091a1ad431e85bf260616ac29286df1c3e0c3418582c107fe147c04c82af0eca0b8c1bd810302a235ec01d8d4510260fbc07b8dbf06b64394275847502ce226c61187ce902718ac1a485cd10263edc0f687dd06021e2432c849909962e6236fc2c107fe1ad431e93030a3e1b7c04c45258456154c29881c705a2090c70f87250e4219843c48f2d1c9242ac28186051b7e0d6c18c448d81d6037404f82911baa0a6435a863d070616fc15786750c5612348ea8e4d1a7a149408589111c3e3d2c171830b121e1e646a284411769244699d91cf07aa4d5c724452593723d2c1838758891b03ac06e809f1baa1ad41c185bf0c56154c2ae8c4f13722444486865706922a1c5da84411fe6255c0fb854e81d70a4406e809f1baa0a6461786b50c7a0e0c98185bf055e19cc3158947069208bc2e68a49145a3c0c7268759060e0c2c18680eb05b214943cc8d3d144a401471e848d02de280c18e83e5264d03ae1608df905c607440a887131af61bbc091812701d614ae32384cb0a551d661a4932506c217fc8d187589e07037411783490c56154c298852f05a214941bd8e1f144a198423c816f09220c74611cf2d0f0929262d2855d26da17a41bd87db200a11043998a0307ca2892295c76506f614aa36fc3491491026611585ab069217344098fb70fb61f64391905d048e090c97380990dbe308a292c0dd10ca219c906438381ba027c1488dd50d6a033c78185250d6a19d431e868d07060a6470f901b0b5608ac8909135234e32a41a485cd0bd21f6c3f18f0d0eba3fe418e51a7815645b4054805d003601e408c8be8a26b154c3308c8f0a62392400f802307f20b64281817f17d1448611585ab185e19cc4bf83490b9a44842f491ff0fb60f741f18f0d13620c740b384eaa243154c2ac8c8f0a5e26fc1b892c0a0370a64617867313ea251c2d48349045e17342c48a2507f24d8416c8d3d191e17a43ed87e31e1a1d7418e818106c9323e2a986610a5e4ecc72445259e0618f433986750c560a646478525185e16ac11583490b9a29247a58b23012a1624654921f176a02a41ee92ce9e970abc2ae8f3723aa071c1714a49860e0b4c5244f378aba4482781c2991c55375620b86b499331e747969292991f25fc9d689b893cf406c90c489b8eca0b8c1bd8103092d14964fa8a2d06fe40a48be8a030f7a1e3444d8a2502de149244dc62b1e223c4c23a911714351ede1af8dd48e5305bc9ca452b8c5614c417185530206469a220c3ef0846106c06b92d724b904ee3238f36813f033c09d8c8f013e0cf20f0c5ff0595027e06e86b5191e1a3434580cf0276279c14985ab0cea18ac394809f15aa0fbc9978acb08ee191c2658f0315ba0784295808b084213fc22041e18c560c1c16886670eca1fcc1bd87870921027e06780dd0d6a04ec647868b0d1a1ca44f382930b5619d431584d908f21edc28b809f0a56022c0f0810305b2498c3b2853106f60e1c2a984970f161ebc2f885e908a217142e58f4b156107864b882af1136226417181e1053215b60458d3d030e36fc2828425037206dc1c380688a570abc4f385ab0c5614ac3b2853105c60dec2a98103092e1e2c39387af1cd24d9a295c9e70b56226c44c862b038e07740f082410e4a1cac3c487e30a5614bc1bd849109962b2c32c913509023f0464c856d25a23d042104c99a156387a295c5530a5617a48028c98a15718ac2978e4d06f6488204fc51712e20abc44d8899061e0c4416882d31e821d942988387200642ac32b9135013e022c21091e707e24d148408acb2566132c220c2991c91027e14c8ca90882027c5f49219a39605fa3dbc4d90d6a0abc346868b13ce0a4c33a8add0aba44840e387b705c60a648eacc311c9a15ac32b91c300ca018c2b947b793ce0a4c18782d30f6e34f46b59387054144862d585270f7e1e0c39587dd048639a62c085e88f6f25c44f382930b56226c44c8307061e0c447a087b70116061c21091d507d632662e58ab08f6f0c1c14985ab19321edc0c0836723aa1d6c2c08cc78e4e091a64cd01b02fe0a646188e4d2396195c2b547b79b2e1edc64c472992e2279c14985ab0cea2a8404a912115aa486456e872907f24d82394c9e7012a226c44c81c703ba090439487751f522ac41fa8f111e26120c2428acb09d6)))) (q (q (q (ReplayFast.packedGroup 6 0x173407385530aca1564330865d0bda138c248849306f60394003823195ae448c52241bd852a06f403a8299013218c42d3868107fe08c414888090f5236f4292867d055a0d0c71642ad82ce17342d3880b0f5e0a442f691bf0aca154c407875d1ed61c9c156843508ca2b141ab829d035e0d9a156c29115e614c411380c326cd0a5603a8099055a0a521cdc35906be3772156c63108f2169c34083ff10061e7407389e909c5039e2e684790b0e039a14ac09907fe27a4118c5cd0c62169c34088030f3a11e427184df0b0e160c1f383e5052906f603a809907360ab40de830d06160c2431884790b4e1a04401880b0f5e20246a2878907023dac336934d237e0a442e685530aca198432e85ed0926039438e80078c9e154c2ed854d03da17348f28465068e00e405e82310d9e145400386d70e6d1c7656b8cdb14891b56072814524e1133e7b081b4870300ac0178496855b026431885a70d0220243d485251006202c3d781bd1a8a059c407875d0f3a1e247b5934d237e0a442e685530aca17b41c084cf055a140c21a84650daa2b121c0c3ff08f218c480484dd07ce1c741b380c70302117424b877f0ece0e0238ec96112d645244b244cf8b860ab4213843508ca2b1456b81390fc212fc3068f650a5d11962ed864f23ca15341a38464855b0ffc6f041bd8c62169c34088030f3a11e427184df0b0e15fc2c183e707ca133c23c83ff0c62169c34088030f3a138c2c3857f01cf160c1f383e5061218c42d3868110121e2440587af1ed6200c336934d237e0a442b286610cba17b424884930e6e0e0407387610ed20ab43be81bd08ba02f414044cf87fe0a5631885a70d0220243d48525052a1e2440587af1ed6200c336934d237e0a442b285670bda13f426787ab0e6e1d9c32d83810921133e29884fd017a1eac140871d037a07c21cdc9e900ea170c04c86310b4e1a04401879d10121e2440587af08f2138c26f83dd0afe0f9c1f284cf237e0a4433085ed1c2e124214ac5a70d0220243d4880b0f5e1f1c2ac86450a7a47742f38663052a0e6a267c3ff0c62169c340880f0eba20243d4878910161ebc29284cf269a46fc2b2865b09220e045248762899f14941ff8667099e0a442f68de186ce031c2984dbd8ab219143324af393b627848a489d693cf16ec299453188ba0a1627e873b0ef501d604c867d00ea14c44f389e90509279e03a853113ce27a60b384188a6318c42d3868110061e7440587af08f24e54271857f07ca19f44f4828593aa0d0c14c92de80eb19f457980751b7a0d04142895f147204341848e5a850b194c31885a70d02202c3d78531050936f60b38fae95e718c42d3868110061e7440587af08f24e5427183e50ca60d5c8f28c5f1a8a2bca20cc2b7083135162ac91be93d30d4c32991e518be27a457985591f6d279e32986310b4e1a0440587af13ce0d5c77491e518be17149708fb708a6156455549e7a37e156490189e0913708b43dc478786a64dea36ac357053914c618485a7237e0a442e693290ab217b41a3845323ca317c5554285a37e15649018a44845b0d1c8f2407582ce036416086310b4e1a0440188090f12202c3d78f6b08f219b49a691bf052217342a985590bda336c56b8a990bb6193c2a6845908a607b455491e522920d1c561827f050a191c265858500ea08b4057873709261b8c07386d48a5708d497a445f878a44221f4c35b031103d607a811c824f0fd427540dd88a64bba067d08f0a51026606e8099019e2b9c4f38531138636f4546889b055e105c51a863d0b7e0a641a48787060e0c3422f852b0aa611e40b78d450e4a38d46cb87cf03661fcc0ce819f0e9e04ec6bd8cf30d8e049c27186f507d20f94372445f81ba02640678ae713ce14c42df89c31b7a2a3420b889b0f0e0d2414c8a350c7a248c4938921124a0ffc22f8bbf07f20fbc2208ff3003a00842758f15071a0184237938a88bf0c34185862b08f205bc3928e4d0f9e1d5c330874b0e9e0d9472487890d8e06cc27f849109c639141e083e508bd1e1e1a489c306c21e1c3ab8bbf1e1a37560b78c309b7b18ac18482a5021a0b2c39e87450f3a3cb43fe852517564cbc5df847902de4a4a295cbbf07f24cbc2208bab0f324adc23b852a9a8b11e40b787cf0e9e1b1c38284e30312062c1ee81030116108c3cc82e28f0f28d44e1862b265e11045d5837b08ee132c29287f30ffa3c343c3875d0f9e1254647c18106c5313e3d3902118630d248c94c2fa6261fe2611c1390349304e00486f4950f48548ac4a498e7613f24f3c0cf01ba0264573862b13ce14c433a892712462cb45438a8d06120a945244a87965a105c51a89c3012a0a648d38ca890270d24117881293cf033c06e809915ce18ac44d8a8d06120a944f38675124e248c5968a49938604341658e5b0e7a1d14345833d0f3a1ff40f487290a4a2efc5d583f90cb211f47ae86232396139c15c934693cf033c06e809911362a341848341138a043472d491189921f8244dc0dd0a62105c0f2481382de1ca42b6d025063914c606e86b483bf11f431141658ba21f3204fc4d502c9026604f875901ba027c04c82910a621ad42df86730cea033c4ae8349045e17344098a850c76444c44d8517067a0c740ef91030ad9226e0b3816f24ba2a022b6c5cd0e9a1d2c7968f6b0f5e1ea43aa92e70bde) (ReplayFast.packedGroup 6 0x3d6216bc2df05ae0b9290cd2f7243148de1ab8f8e83c3078433350f1867243c2910c72b0f4d48565148557145d48361d784bea40f176c2a551f9852247e28eac3d30721473e31d91a78b7214da8d0c2912341468e7868ddd0e6546862e685eca32700dc01a8536a187430c9b051398c560dfc848848ca16711e4859513588ee4ed236ac1810da9448689f88031e5a44660b38c30a22f0d246ee8686a1d711dc88c50ab87de1082191c32311f5428611a88fa998f16d4850828b044e331c4054137826e1204080508f9f0a0dfc910501d8a2644e280dc4cb02761c7c2484ff98cb240fa7f0c745101d3ebe35c93ae9f2f184c15b83511f6205e482481751f653d8632c908282ab05548064f4b8d724e5278ac2271e293c8603d80a89e2b0a2c66a49bb818a08344dd4f0386824aac9c94e5b88424d942114e2d9e5a3772712c35109dd026611a8344800f026433e80070d69385e23c816f09c537e62ee854a9bc30ad43114ddd8b0a180c18c4d03837a387a67dc3c50da133860c28ca095e70dfc977498b821a21da47dc17d1f6121ee43d835110ee13bc540471f8aa60dec29746b982ce3ec213ec0bd08ba1ae43bd40078132001c38f834904f91c6e1ef87b084fb262c32983150c6219b433e822f0d06202c401880f0e4e3cb43ae8c310632059c301827d06860a6438d925d1a060d5c7748c5f1c4a171414587b113e60f7c4ff471b944226b42da871a84fb18c434188090f1208bc4018f2d063218141c082a90bfe30c40b38c53101e1d743d4880b1ed6414c4c5827d06ae407213ec23f0ca623ec53e83570b1e47949db8bb71762155c2d6827c936b336c1a146878b661764343498b8ca618c434188030efa3cb4405866d045e314c18c860306ae47943588c5f0b1617144c587b10b6a16b44ac8943276e26d24c5c3e5131522a62ec87b08e3f026400383490c62169c340880f0eba200c796880b1ed60d5c77485c5052230c48c1836502ce3c8222fcd2d0296117a387c71f0e1d229e0b793ae83c7078c1a1489b8cc612248be47b984560a4c3e78ff926cd1df6796879d08f205bc36f47698302124a3b3c045008e1542367c59f04d114fe2e393a6800f001c04c867d0d9e14fc4f1834305320a2c715453f8c6219b44b68683101620243e387890e821ea432983571dd247942c585c515be144c322853f148e0c2408692f1091619941678ad90c0a154c0e3849706f614ca29fcadf0c8a4edc1578ad9215a155c18393210a7d1d8e03381f88d9f001c04c86cf0a2a19f43b183450f0d1d8e1a991e5056244fc40487a90cfa1d8c5db937b246e2ec48568557060e04ec7c78b948ec70d4c8f282b1227e200c3ce88090f5219f423c924b08324dec0b3923709c60f945ae8b57215a155c183813b1f1e2d123b0c3090a491b6e1458a208d9f001c04c83530a2a439c11a86310d062024401880d0e821ea43ce87050d9e439c29286db0ca60adc20c8c5f02ce456c80682ff02722e549d78b448d9f0c2432982b718be0ccc0b386ce8db7439c11a8653056e317c19981671fca162c36786db135a4ebc4c546db821a3382367ca7d275e297a232c34127250a561bf8496847b089c66a41bda71238d2003c0990b4e001c0de83070612119414a86d70b4e1c9c3e387af0d9e439492e860d0c42185430e86db047a479435882fd0b1607b434489e105224d348df822719f62b5a11ec3ef0cee1aa41a387af1ed61c9c9a691bf0aa61d842a687b9047a3e5c4ef4761a37e156414889e12026291236dd0e50c2a18842e1835723ca0bf40f68689148a4d349db8ad68d9f1ebc52086cf269a46fc9df8acc852b169c14a86d790161a1214ac46524be0a5232ec1bf03f10a5618482950cb91a262e385590c8a14fa32ec7af1a8a19f49a6835323ca197214ac295101647c214ad25f0f5e0a52232c5a708ca1a2440587af0b4e0a442e691bf0bda1564329835723ca317c54d845315551b3e32989dd0f5e351456785db113511962d386891016119428ac17d083111963d785a71a8a1ebc14885cd0bda0d4c8f28b1508a6194c62f8b4c852b35141a990e723ca29ea116c35321cd06f600380990c6206f423285150d9e4cbc8f888090f5214946de89db158a08b414a46cf8c622774850829510120d1c3d48dbd23ca2b3a28ac4650c62145499791f110121ea42928dbd24062b1228ac63123e2202c40487af0f524d348df8dbd159a154c5678cdb23ca29041a3932888cb169c31884650a2a0d1c342880b10121ebc3d48dbd100a0d1c8f2867d269a19769bd9237175d11962328347100a0d1c87391e50c6247c4404880f0f521d742928dbd17260a4415b8419208a0d9c0bc81af02723e3c8d081aa852b42847f69206837b001c04c81bd0c620a542928dbd0a2a0d1c8f28acf158a14c677485971f3d145614886310b4e419434041bd8b4e18c43428809101e1ea43ae8dbd0a2a4c8c1a381bc8a2b18c42d3868510121ea46de852510161ebc232834723ca0a442e685ed08a6194c7f28c5f0b2e2d347f08b4288cb169c342880f0eba4c8a14ac5a70c6243ac3f941bda3ca2c5445488a709dd01d676785051bd9001e04c8075052a001c0de42ad80de02fc0c186da81cf030c2b2804a800f0c3418583090c6211e42d3868110121e241c083ff10061e7440587af1ed619b49a691bf0522)) (q (ReplayFast.packedGroup 6 0x2c439a8fdf074a0e7c31082bb0572009c26083f3016606b40d580790a06140420e9012816304e432c888d111e02c40338211042a085c0f98f8f0c1e188415d84c1098e0e9401380b3035a06ac03c85030a024c2c21290128163223c44681391f9a07e415c81c301623dec25f89e109a609ba4f0c139004200740bf81a68163196409c82ff060e223c446924b15c60e7c13781ab016201a40b184c10c86186440093750886278440c85c10b7a1ebc5708adf269a2b5a137c65902720bfc0af826ea82f058403483cd07ae1122963d37508f2206440b881520a61c9c3c494171f8e13242659009158a2aaca2b8a9b091a2b5c2dc863b258e1312a2bc62b08f216fc802919706f6022c24b896b021a291420b89e128ab0a441139366a8a71424264941988f2506456f54178c561e243d484912482198c1bd941715ad50663158643269e4dd456b88170f121ea424894190cc55146321862b22de2b82a26cae10b4e5132809c5071536404c2698a9b157242f456b8391213d404e57085b328991c76a258ae3289a2b7c56b863b0c860a441a6937523f2206440e85530e4e3dac3ae8361060e0c24522871d0cb20abc80989e0a89f3bb47fd544da8962b8c5709445069a190c31390d2a8971a6c32883570d5e51260038ab8a88f1acc84c54458b8a175c9008ae2a8870074010817ea88304ec8bf90668f3707f43cd543f84b24bfa86bd0ad0aae435aa1ec35d1ccd50ee7c2837f150d50e600390988e8b1d143fe8524a86f02a49aa823b066150d600486fd02e150ce23d84f1204d323e64782caa8630f8c3d853cf8a2e4f3a0b2c67102c950be1aa84eea69f0d349a752e9817a4ba2095c04f02554fbe32593eea25b18d489653c78c924f1a7cbc59d1f2d3e1631a8f84a68b0ae49a2501986724062a15c6b3285542d631490b4a06f18b481b46c38c921b0a8a1c5530aae152c5e747438b62450c0e58742a85b355c6f6542ba8561a449ed86090b2e1aaaa15c58b0b221aac30a84e6a6c318fc1fc84e926c207747975429821a4bca903c64f240d509e1f785bf27b516163d087a70fd240842c2831ea84b114421054238c7a4262864d0c90815508601f803b0959507e2dc9192a83b2cac2ae8b20a8372f145188cdb151150661bd94178aa6426aa0acf0d282708bc18c4ff18b523fc2a08ca25227a2a029f9c65527e54f9e23e93e70d31503e66d8bb2a81b17242f3479782861e5a38dc5b30e35502e28885af280d50262cb8422a80f19cc2eb9405845e1ec2a01c63d0d294fc60b391aea48318a492050a3a1461a92928d3f109ea4942a00c3f7089544f62e0913ca7ff408440e874f0d8e11ec27986a527fb15fc27253fb8ab21ffa9fcca2102de250a9fbc16f26f94fd618a833ca7e70eac26353f18baa13d4352509789d213ac3069096a7df175427b86a4a7db4c140b1850aa60b142c982850ca7d705442604e9d89fe3a7280dc62b20354fa631f90c2a7cf182426053dba7b61a429f2c5110b5e1ec29f1cf8d20d94f8679f8318a3eb18ac1bf91f4a26b18ac89a53df8b4e1a029eec0370062108a9edc60d09cd4f661178f32a7af407c18c51f58aba47d48be5255a556047415f832e9eb70cdc7ad859324a93fde3218ff6a7ab1f447959066a7a718f419b9128a7a34bdc0bf511f8ce21a7440b911f10294f3e28c856b18f537e632b8df8a03711dc80d53cda102130a94fd29f059940e632390388e3f132c23b862b0f121ea438f8494a3670d3c2eb822f23651c7e38f813aa07318ac23b84cb0e6e40e29e5c55d0b4a190c3158819102e226c82987a90587149c1618664a7931e8426e4ff589263fd426e489b8aba1444321866f0c56206440b90530f52226c3f44f338bb20f7c3e648a987ca22a239cc479021a18ac152816f0e72138c2c385831e660c7a135c59904d548ae7768f2d24554f1e2e78540a7833f1c36090fba1f64e029dfd26703f14eee7af880aa77320348865069a0d21a0a39cc2a50c561e843d386c70f121d04810849305960c7c32f85850e71435632384cb08ee1e4c3d484a921aa04ea9dac7f1275b3bb49ba51bd857246f23a4c34b0e914e9e054935500fa13b29ccc17d1eb94e4e6258720a6f74dec2cd8f9ea71b16dc1a5938ca71f0c248d2538d84564e1a861d193218541ee26383cd20f54e2e7768720a713190c9ba537b8cf211f432c937a85cb00d401982e4a70f17541ef91b6a6f718f48e45375869a46729b7d0a30d414db604a8cc6a6cb20643938f149f7f3efc79150c78bae312c3908f148e2713cc86341cd85560aa435b87130399402627a9008a23f1fa47e3911e8c0f19bc30347e78ce63c343f350d989e643629abc5d70d3d4d1e3b48364a6574cac40a919ca6573c3461853298b92169c86953279f6a1502245c34b0c8619bc18482a50afa122c3a593268c0f15f430387e920424c9e40b922a8afb16142be53238aae42b485b87e4a6430a4471d5251a4a2205298bc1ab034e01fc05a53138c8645be2eb834d22dd4bc626084bf08fe0eba96fc0cb0349059628983e502c9351e2658d46a5a315648eec29123b94b3e32886aea58337c46b68187199d4a4e1488e4ea4e30f4c85e838c81330264199526386aa05f49cc41e188ee132c0f047e79bba1f9a3c7c12124c507863158309021a124c3c7878d0e8a1fec0f05263860e) (ReplayFast.packedGroup 6 0x466c0b2889b262a0d2c8ca86430d422064829848d26de2ef298ac89b2336190c0b285110c7a2c1455e8b7b0b5e0f8c1a586a1280e206244dc6430c1a226c1a586a1102a3c3498a9119235d4c5698a863d233646540b253158c861a8440c931520a6466c0b2863d091a2d8c0b286430d423db440c5315a3360594288863d160a2cec2d783df280d226e8cd863d157a059426c862511354b469d68802a337190c968489b95ca2b4c7fb855d2242226c6bc8819102e132c30290530f122b24847932f153d46569a78b2aa2ff2a749978ac68957132c23b84aaa2af170c20d51218c863fdc8bf9240a2130d2c350458186961602779cef30d8e455a660c09519814366061904ea167059c1ee938091ab23540b245818d461a842c0919aa03f08bc454429588f20a527d1c60d0c12131a543c37f150e44b27b6c3df28153b9e2b58ee69c0707b48d64b7f8c1a4392590d06d02c9243e32590d891ab0d2c31291948abf20547e3900885b725ac84641cd8522173433685a50a220d24117906d1016200c4078f6b0f5e1ec4796875d1f16460c8d091f918620d841b28203017a10b42af8d2d029644220b2c1cd0c7e2c84312860905b6243c55b88d516ea4c545c28353045a281c1138fe302c923560e6863f121e2adc16d88d511a650bc5c2834d1642189432185d721a5243e16d81cd0c7e2c84312890f1eda2e12487c1cd0c7e08bc16d8b210c4a243c5ba924b06ae059659a8681100605948f28b7e921f243c0b3860d20e24802487cb2105b6242e618901f0d090b6e31f81cd1642169c5c041cd85b6200c7769389039912b60f68fa285b72c84312868285ab0f3c10e8572839b42cc90181cd164218fc1a88add22422c84117863f039a0d1c33686250c1a0b542d98fd127c2200c3018f3316b646bc5da881313710b56590863f039a0d1c312860d16460b545da83ef09d90b5634188030efa26e20e6d3bf0c7e2b744dc8b21227e202411788031e5a1e4c485890f0c7a0b04307860d0c12001c618834902ce05bc0b68e8106322ed416a82db068618142ff91af05fe3e3c7338e03047e2d6c0908ba106160734265839709594efe31f90e7000e28b414593478532393a859d0b3262b190c59092d18c4a45ba408c5d7045e0d3c408913ea49b18343f050b38c4a40f431f8bc5164242cc5e44499805600bc24c50f5874a131a859c5d325a141667c790f50fc13e361a58f259f362ece7c6913e96b319142d3855924991e3e3e7828b20b112ae31286090f261ea4255878f0ccd2c8631f863d21662f2c5908adb16b226dc321860d1e4a3c9c5d9816709d12d6631e863f136e2c8456d90b317960d2c5c186430c4a18345ac8b9f0fc213242eb822f23661a7c8dd8605178e1e1498a8291268d2d6631e863f136e2c8456d90b317960d2c321860d0f4a13dc5d98b59235e059c963d2c726e94c5631e863f16422b6c8598bcb25970d2c7fd92c79e1e30c2950c5d509ea1a72590c63f0c7a42cc5e58643136e18349ba88190e4e4a845d9817d21ca03645908f1514554a8631f863d21662f2c3219375102e1ea43c9834d1706183c304847924a22d649508b9f09e643ac2928121060e0d4417f52a18c1e18341a88f8f027241dc16a830f27e64efa8fec4f3262a1f427bcc3e51ef142ce31e863f170640f634d9013800e477a7d1c30706013da68bf813a9c674b2c3f84d798c8647f47fb4ae39702155c5c34adf90162b5e3d791be959f2e3431e863f170615742d2860918be2cec2e586250c1e47945c48645052247e491487dd060e1f143ff923716e12b1634d800695732b4c55e8adb21662a7a555d3cb1fed2a6e791921b225929161e683b092d73e8c8d0488f86120d82446c3d9254102c60588ab884630c243168664816308c40588ac5111a223c4b58a9b0c8e132c7b48acf24ba50ac0bb817b15c62b7c6bc8aab1f5a205c3d4813b1dea49042a98a45273e2b5a6bcc23112d62a6c7b48acf15be50ac571925d02f64b942df80b1158a119c80291971e8a02942248291069a067c0cd8d791c6e129c7194f69846225ac54d80b1158a404c57186b321323b8c30484f11ed22aaa809c0b1158a08c426594189ef317548604ae18b9243024b5c0b1158a11dc11884cb0c5625ac248837b06fe2b5c2dc863b2136406c2a987f90f5e2b7c2d491f892d702c4562864704621e147768ae1159e50ac4b54ae18f0a1e740588ac51e4650cc2798ae115553c661498ff095c3492c571496ba6ea2b8a232c34d1e3108c6570846504625122232c23123be2b8a137c4f1207908c61188a9b15723f444018eed01622b143259374846325ac55c80b1158a192c56f84cb0c6211dc2d3868110121e243d48493092204ec920810d06f6154c11840b184de2b3c55c80b128962b8c27a944520121b1c40d833f8c861a72137c47d12d62ae41378ad709ce1644446932f111e4d84522810d1eba11940b383f91ef20c245f1833e88cb25ac1378ad70c7618fc55c92ab08ca2912137c26f1572512c57180b115be40a43218a9b258e4cbc56749e189ea3b8a058c0b115551c763ae81c385220d92058c1c324962b8c55c80b1265e2b3ca28846728a509bea268ade816302c41a3924b15c62a6c56f85a91ff64d3c40c87af0e39070e058834724962b8c0d78adf05220d94a278754816304e432c888d111e))) (q (q (ReplayFast.packedGroup 6 0x18f40878357159d0e4614885cd24510de632383990ba22ae2116c10f0c7a0e4435b810f045a0de41c886250c1a43944cc8b0326da282a1bcc63d0722043c1bc86b791be2384a1743918d6e0e4408781650c1216b4336851116f241b44058fe306aa2ce487383e51ebe282a35bc63d171a0e4608781650a2218f42d2855d0b9a0de45bd8671045a283411391ff07ca492c59d43798b9a05942ae862523b9043e087839102ca0de431e8b9120da202c3d791bf171d1aae2e586ec8c7f19cc9ec456187de12b4211847125ad12b61f7841a891b407c405439182ca12b42b08379021e0e442468baa8723059425685ad06f2043c31e86250c1a244435583910c7e198c57385ff045e0d249eb868487231fcc36083908d570de40b284ad091b16b4355848d10151aae59084ad8ac20de408781650c7a1894307860d0c122f4c5d685a50d562ba448881390b9a08bc8fc834905221f743ec87a920ba19ac256827e8d57059431e810f17a616942b08bad06f21aac3ee91f88d570de43d4863f8c4a183c3068609122204e41a8913b0cd515860b2863d021e0de409d87f30d820e442d287f9091b1ebc8fc4391a0da2f4a1bcc1650aba043c1c8848d165a155c5e78b8f0aa639e45d5914906f22d92122c22705160912276c59f08351236276848d02ca0e442d6866d0aba154c08785110c7e18245c78bbf000e41b440588030f3a1adc8a1854d0ac2255c7aa829903ca1aaa35bc5dd16ca0f949d7901f1ebe059c57380d914691aae71f85231bf915860b283910aba043c5c7848d177e41b4401879d0b5a182c2b08ae7121605bc4e1456181b242cc7a7412f8c1a182426a812f098113b60b285570aba043c5e7448d821e05942ae860d07220fbc2d684ed02ce05f44858ae68817191c85f4391821e18f40b2855d17a50de60b2837f07fe16b4087863f0c1a001c836880b0ee62bcc2288ebb06de0e3c1c883790a0d0a1e0fb934282ef001c355410f8c86059420586bb021e0a1c30684e8821f0a1c306810f21ca13dc32181650a2218f4312817d02ee05ec2468a9f159216bc1ef89111ef615841c986f50161158644a8f7b075207dc1a68ef926862792246c6430baa0d2c7cd88151e1a4462205c2870c7a102c246919b0ac22c447898af68ac32dfc143448d8d6e190c0b286250ac212349688fd08ac30dfc32185c90aba45f469887b520a63bb43fc8f9b06b21992246c40b050e18f45d48f1316c5102e35b8165099615841a587810816059435b84cb0ac20d2c3c082870c1a439431e848d16551e0632187ee891b15841a582870c1a43940b28625091a2bd49f890cc8ac30a1c30686b721ca190c0b2863d0c4a15843c0817d235e2bdc2468af48f032a7c2468a9c8ac3132c46a91f516c648e4572440b8d6e11dc265864302ca18942d7837f212612442b085630f161e143c690530ee63bb43c087fb225a3e6ca108525005a15fc186840b21b2101a73cc4cb11a924661a590d291ab0dfc7e890d121e51fbe9809240850f1fbc46a82868fdf0a1c48c8e790c7a043c27986b70bae11e432181650a220d3c7cd8819102a2ea42d287ef280d39e648c82870c1a244473c85d7021e13d431e834b0c8605947cd88170f5249045b146f58c861bd273cc91902723e8c1c9860d12220a1c0b2863d0c4a4fcc32185d7157208bc91e89bc9573155c91747ef89b61c92246c5ad0aba41b42e486431016202440187af0f523bb42f4866506b23fea143c1650bae1fbc143834d09190a1e48c810f09e6190c9ba88170f5205949a7863d050e2ea248cc1650c7a4d3c5de47ef821e190c31e87ef23362b4c9ba84f3102e2b243d490588fdf175c0b28347091a465237ac55721721f52376c55d221d1aee9f193748d6f059431e919b157112ae1a690d2891b190c9f18f9a821f190c087837d8bae1a72143c35120b1043e0b293e321b61234321863d0c1a12ac087837d0bae08bc14384cb21ca4c545cb42878c1218f40b290db09560d2c8a088170c861ea42eb878910323dac34d86250c1e198c33385530ac2158c183830d050e07b42a783010d6a12dc73c437d8c8612ac1a59141102e1ea43c488191ed6436c0b286250c1e183430481391222198c33385610ac60c1c18683010bae07b4143c34b0fde3e2c01c828f1e4e46cc07680730c0a0aa4143802b005e1252143c6cd0d760df4248410fa6de12ac1a59141102e1ea43c488191ed6436c246864302ca18f416086250c1e18343048919122e1bd45d281391222198c33385610ac60c1c18685d7060208bc0f6827f050e0a3c80086bf1e4e46cc376816701da01cc30282a924761adc5dc837d247a043c24a46f58c7a4dbc48b891909560d2c8a088170f521e4c40c8f6b21b6190c33781650a221894307860908ee04ec29290eb0fd240ac2b08563060e048415585d70602048c11781ed0dea09fc1479000a6df12ac1a59141102e1ea486d848d0c86059431e86250c1a155c2e78663027624448728b97045e4c5691e89a68feb205c9ba44aba1b6190c31e860f0c120d348a088170f5246541a890e70956416450c87f52786200282cc6250c1e183482c519582ca18f49a78ae4a1b7059431e8ab9a69e2e3244dc79d21b5123624683510e270d3474f448da336059431f863d0c1a226c98a848d153e2b4c55c871309921f84564448d8c7a) (ReplayFast.packedGroup 6 0x1cb404682d121ce0c1c09c80e32402163c2e2928d18d61a1440588090f8e1ea40898393097e1324313913281c70d4409c82b7248641dc7be82150626196482481d7021e44a49e982d31f2e3d847d8872d03da43bc0bc908103ee02340b3848108ea439c183849b0a82200c3ce88090f520b04071800716fa189c32290ad26fa19945c293a1160d150689f87c1141d044e322854081c735b46c88ee301c604f43eb86f10df21bac3a9811309fa13e442b913e811b059c23a90e70dca023440146e58dca44fc3f28bd08dcb28243e08b88811b439c3ce808d17a240f45c4408d811a2ddc5c584e31fc64bb2046c63120ba1e7424d8007259e28c45dd89bf0516089c663912f27024ebc048808d09fa15fc3d686e505011f9600392ce8e5b41dc1a88f7d042a0c4c83b810f06a2439c7be830703da1cb43f2455594e22e2c5078b8f0aaa2e1211cc23903f1026604c832e8eaf00940fb83ae83af0d447be830710be003c83b821503f2479415b80570626439c42a805503ae043c172833702ce00cc0f692430fca1cb447f884d1256001c145862b2782331c6a08757141b061c1b3472d8bae0d34145872d20ad215647191a510a9217e007907706a23df410a82b702720ccc0fc859f034e015400581ad016a0eac8718501097d1f961a88f7d060e41dc0f687e522f216547cb920110be21923f2c7e506a23df4183907703da196415b9049141a001c96788651ec228bc7d84a0d941e47948eb8a09141628343139368945f05e41a88f7d060e41dc0f68659056e41243158007259e219484081f714624da451a48579ede4eba3f2d07706a23df410a82b70c861f9402b8855062618ac172833722de218a3f2c8570c8611d41a88f7d060e41dc0f68659056e412409c8f611f62059c0bc908103ee06fc9ba8819102a1f1c7e38a2f14124df499187e513d6281c2a992c2945f205c3d488190f8e190c31586670cca13242a984bf0726371c9e38a27072228ba42bc3511efa0c1c83b81ed0cb20adc824924310ae28147b0862b1f6205e484081f7143e4da4510485f8a32145c7cb88592646217a78ed1bd1e393b5623d90ec9d8718243068ad88abf157c9504d139d9e344c2188ec29d8f119c2244ec19a2210dc7604b598c4e2d6268bced51d8e10c468b4ffd998a369c0c28d62867f175419f464f8bb6193c3b34fe1809e014c26b4f0387f23cbc9a44d5fa21a3f8416643858b6a0d348b9919c845b08b4191d23102fa0c8c1c24cb382fa425a590c5bd03b64c3256cc043008e131a460c8c1117e009a3fac2af070f043c1a182e086df043489a422d870e224c448822d15ce1fd455684f7158e45fc7cf847d265e3d744b6859106de2aec9b08d5e86df3d749978f9f07f22b6423e889311222aec1b7837f19662c8432a80b10ad6155c75c4cb3957625b452392ab19651fd61c3822d0fea2b9a6afcf03148d33062e190048feb2b947898ac70c962aec38fc63122dd0e1e449822d15ce0fe47fe8ac709ee2ab47888127157618340bd871f082e0e1c56c87f5071e16fc2b047f593c625b498e8a9d26aa0dfc6604561871e255c233919700ee11221c3c4171e22121430683f90b72430c2b08467232e0e1c03b8f528e3f25b455d864b148e4aac0868d5f0b721c7c3fa4d5f95762b646af838f12ae0e3423393829abf4c7454e837f1abd3ff61fc849b265e3d747cf917f12da3ff4087812f0c76291c8e28ad915760dbc1bf8cb29ffb224c4488f5d1e5e3e7c2cd847d0cf2196415c8622845b0d5c1164fcb8b662c0a7a7c00717191abe34d8007167108b611686530d361abc79fc007157508b60be92630c2e18841164f01808e4afa77cc59f0b264f72744c5c10d313a0e7418d53091e3a22716c34b24091b2e62986cb20f13866115834f0e8f175c3a34dfd8c964ffa6f0c47b0c964942698c63922cd32ce0868d5e97cf0bf40ce830096ff061c6594b2b88f64ea21d8c3cb0761174632685d09643043c33c859b07f63782567c4770c96181a254c483090a16442544ab987ee02cc2274641869613cc325847b02de13949ff864093cb05bc87b491186ae4b3a470c6730d02202c4018e2d203d235628885ad1f9641b245ccf3f063d15de30085f50bf6180c2bb456f8a32145c2b747478e8e22e42fc91b091733e6c2f987468dd316bc87445818a2216bc1ef86e8857b1b1c40d87a72042160211cc2bd04720cca362ceed0f3a11ec27993fd20cd17462e886c4916b1a3488185e88ff711ec279864b1e011fbe31c810d05991e6e08e92ab22e11e2e7768f9c8f030cd406c82b11c322f9c85246f580f2009a0efc67903bd1bb61f792c88d77069c03f81aa8aa3043c01a803305c511a6234929685af043c16b44a987f60fbc9f442d59eaa154416a854c873b043c1ce444d84224d7a1ced2010b2a482a0b2c4a91ffa0e742268122821f059481e810e872316942ae83908c7b00f43cd448d8bb605da116d0710d6107363d7934c82cb059431e85ad045a073455d86bb0d090736246863d02ca16b434286bb16f218f40b285ad0d0a200c35d81cd0a221834872863f16051aee40587af0c7a4d340b2448d839a18f40b2822d0c4a12342ec8abb0aba4772246c5ad0cda14442468684839b08b408781cd24962a8a0e6c63d021e059492588b51172073459c46b78a2218fc3ec86aa8c7b)) (q (ReplayFast.packedGroup 6 0x32546464bf7a27e200c7769388832f0c1c0cb4bef806a00dc2dd853697db40cc3514beb8b9217a25e5ce3f080a32b25cec5c91f6d2e6e2db900a945f24242ae891e941300ec84e498b8a22411a42fc5a30b5a169c8c9890690ab34ac6708d948c3f21dc157861e8ec70d0c172470d911218f444a423991c6015c019805900b621dc18982390612075c47884d71a8d1be6858866a8deb18d484946eb875e131a0efc659021e0abc0ef46e786fe3c1a31ec63b283d0b9608782af05c9020e02280430c4218541824081816a007c00e808101063d5c3b183ae887f10fc06880b50a920fc404085a088ab084c22a40d181a20f2c21f8c29075d16768bb810f2385146e33a867b0681130e40b87a91de912368a480b087230e44246896d12de190c31284ab8b92169c255448d8722190c08789490612189431d8969091a130c332448d8c864ed21c8c10f12920c244b886250c1225b41c889690c7625bc4b191d910121ea46de848d01610e464b6896312e2001c08789490612189486f80b10c8a0e42261c55d12d90f462d7921686670ccc75684311d4d0cce21b84351d4908ee018851d0a362152088c0bf0222457c11d412598a24a1409242f58d9a410411dc1832545049662892a50249053e1119002824b314428b851b0b1a04942cd82f4824b0ccc628823b024a031c63141258dd631c42ce851718a218744ab861318b6049460186f509860f4431e41258a2e3144373895718b600fc5f8802b18d208ec631859d06662fbc092870d23b6053c1018c3b05e6309a31ec5170a32268c2ab89a0824b2ff41e881248b3b3144373928f00c2145c4ab86eb04760ccc638859d180606045f8459d8c3a184c37a92d70986262c94e823f18c62fbc2ce85170a3231cc5f8802b021a310c12f943f18364a6437c863d060e2e745d19323000d1b9e373811f10be0b4c621485f8dd64a6463846e78dce31423a9c62921ad0cce6288753181e0ccc309859503321414358859b0a2e163428d86b503d201dc17a4857973615642ab8b9c86670ccc5f046eb8dd631423b6c0e90f2d1d4e6288753250a141a3a9d2a518a10f4663484a317f90cce6288333015a31442ca859b0a3208ec1e8844b1ec90f463a983d08dcf019494743d198a208ec1e88c6f250a300c37383ff10ad1b9e3738c5718b2217c77f92e88dcf318c63b86e70eda4ba4634485f817a34b21e8c23b0a32109c7b2885e8477145c28d83d104751d4e0568c510b2a166c28c8c0f141201e495e844b1eca217c3098a090dea187428c8c510b2a166c0568079257a112c7b284c7006e1d4c28c8c511eca4a144c547538b2a166c056844b0c2622ec0c987530d623124552834f01e12826628833386664a3a42fc85f18ca10c462e498ba4ee262c24e84a117f1262e62c84a717f51bd602180f90de9217e21a843718ad215e28d8c510a2e0e3a42ac04122390ec628c851b07611bd628e851b00621bd23f2c2590531187e2a888768137179404d459d8b3a0f1c1e28c608b3b319c63643318b3a187c28b851d0c1603cc198475382ea05e47d9472d800e2df21c5c21703f108ee20a838a832f4194836415b8b8e172c5b040f18476145c0cb8007170a08ec0cb86b503d2001c0ad80f1060e14642d286290dca2e2c2e3864524511be66058c7081e3145c28c856b01e11bc62e3924e8dd7145c28d92b683d7001c5c840f1847603c40cbc15b279d03c611d80f1032e15740f58c33000e1b961498a0e83d703c414c41978a2e001c5c2415b8aba145c28c936282272dcc59e84f116f903c60f48113207608ec35a815b03d603c40198c3f032e1b946238c1504b20d6c62681a1033a41fa372c18f032a41fc12c8c46832f30fc93c8c37032e0d6462641eb8a3214748dc9275052230da0adc61f0c160b8c28b851918f6307c61f8bf7058e056a089c6130c3e145c08982e7060204cc28e8517022607ac1738beb0dd6097c37286f08dd700d481d85170226184c30f82e706020bf437581a120fd1bae30f861317cd044e01a903b0c3e145c28e860b02260b8437c82192262079c37580f108aa41fc309861f0a3214740fc8be68dd716742c685190a3a1baa37cc6f90dca08447e646f982261bc65f68c088227044c28b851d04aa08640f3411382261bc493c8fcd0dcb184c30f86e48de30844309861f06020bf40cb927882270b64309861f0a2e146428e86b503d2079c7aa821905fa0c040cb8be7181e30f408981e517d11bae60691b884774a541d485171792146411d8bce8dcb0bf40cb83008753001c5c743338b36145c2c6851b07a20bd6210838e8477155c63d42399316213210ac2f5171d056e54285571511044e4dc8557137d038e54789c5021a2e42046d07706a23df409c8659056e41240eb808d02c6044c0bc817501c6057c03281ab097e4bc421f850882270d447be815b02c6075c83b82150cb20adc8248139066608e409b823b01c719640fb83a9279902360eb8f9720ee0d447be8215060e07b432c82b72092490c189810f22524f4c16890ef1ec23ec40bc908103ee1cb404680e3021e196408986e50b1e4a32372cb910c564da45e9411382264b3c5e585d30c8a155c61790ac8227001c5c186450c520e447a740e38cb20d4415b924320ee07b47be82150626075c82493d31f2e043c87791291ec23ec40bc908103ee) (ReplayFast.packedGroup 6 0x77c4788e7911c500461728177021e015c02a805900b622c45f79035001e0a44491400f85ca002c44c8349047205dc16081970c3d002e11c8177021e0b9402b8055006600d402c805b05623c7c2a88335060e416c0058865109a16d41458227001e22c45f790350c5e1a04405880f0e4e1ebc3ae82470486248c2e68a0d1811003e0bb810f006600d478f82e50016213411c833510ca003678a872710163bda005c1770ca6043c01980351e3e0cd415882390cda3f8c93181d700162084422882b106e20c411386270b9a0f9413788d510522fbc41e400b801a05dc15886531fc609941a9800f00b2479420c81f9060a063c005400d83ae05dc158926304ca194c0878033006a3c7c19a905b006200340088bd7090e43ba132c177021e00cc01a8f1f066a0a2c14888608017002c02a80b502ee043c01980351e3e0cd482d8265030e36e466f827b1b6109966698d2f04f634da11cc177021e18f41728033006200d44958271115a14cc11c8f1f066a218c42485b7044e0a2c04a8f1517aa2f643908f33083d08e631e8895069205dc1578551060e18f4087826510c60a2c48f85cd0472306c8e9836084cb05dc31e803704c914ce31e8177006e416c132d10104c9107e92588c484e318f40bb810f17de099648f8239852218f448482e500aa016402d8573053e21cc00388de82ef18f4138886b0aa605dc45689e7145d05de435855304e208e41728035006e099420f88a10a6a14cc44e86090b1605da20fc27104ca22ac2ae886a84cb21ac2a989e704ca107c430855d10b1107e435855313ce21a443685cd0c6608e4018803723b24b844018f0b08a23cb420f8c531fca2222436c26510d6154c4f3805500b20a7c434863d006a241c14583451bed21ae02a8059053e09c443482e500ae21b4455826510c20a2c189830910d6236a436c05500b20a7c434863d05ca015c148871b0626237c184886b800e388a132c05500b20a7c31e8bfd04c91c6e56f91d8866733dc71c827b1c1509c6199886b04e20b9400388b686670154018803700b20ccc38d829f17951c6e4358271052222fa199c86b04e222fc148805500b20a7c435805500b60ffc2398e4684f3162c436427184e209e41a3871b00aa016c43583ff08e608e400580b50062004401b91e5075e0ccc2028c8b085e321238dc347047221ac007801100b2016c21a843104f647940fc83af1c2909e643882710c7a247c2d9823910d200c401b911b112209e421a83551976101474b42798016015443580b504f20d5411c4279806200dc67e8405190509c631e8871123e16cc43486330cda176402a805b10d60ffc2398239001602d402c827917be423440588030e3618fc14f889119e20d4c1388cfe84f321c431e891f0b6621a4319866d00aa016c43583ff08e621dc13b8279122a3ccc79e491580aa016414f8c2a90ef18f448f85b300aa016c43583ff08e608e4434911b11220d5474d487180aa016c43583ff08e608e400580b5006a114c4388c17183233a443b83571c0121de2d4827704f23fc479987d890e321c402a803300b20a7c1488d3a90e321a402a8059058e21c414f82911c3521c602b8059062521ae925823985ca248c31e892b10d247644018f2d18a608e2434c2e510ee492c434800b00aa02d4438829100b20a7c17288770022016c4358cf921be394c21b83af1c8521ae172800710d509961a08264920b11ec27148f58ca60d4c82a486d80aa00c401a80590b322fea386c6910b820cf235bc5a50d6d0cce1998d071a1210bc68246d5821e482a31ec63d122a234c31e891505ca016402b805500b640d4a1588f5107a1b544508573120e00c4386829b10b22fdc1468095120a1564655470d8cfa015401a8059053e3eec409870c8dab245431e890700b2015441e86d50066508c60588d310da0a6c93288589817170402a8031006a016477c8bfa922b015402c829f122908e6172823911312456314891505220a2c60545898ce21622605c035108a21846058fbb10e2224446d830928512fde36a90de922b1b5431e82e500b2016c2b98873124639342ab90df122921ce2ae8e548dab0b94359800711c50b9636a863d0c864dd440c8815103a1c9c786875d069a2fdc48382e510e62244605822f10c21f3c9a5884485cb2fdc02a8059053e1b5401a8fbb10c24e3c172887097ef015402c829f0daa18f45fb8035269e307c3868fbb10b24e3c172886c983f4d3c1a6864326ea20743ae88151e1a206439386d50c7a1d644368c0b10b21ee441e42e5866e0b9260ac5a5069a175c8088fa11fad21ce3218891181e21c236acbf7123e0a4460a8bf7183e1b54431864317ee247c2eb934f271e4dd448488731032043c3d78c1a8dab2fdc02b805904ca1b5444a833510e60c4c1848e22983f015402c829e983700d401b91930a6a168c9a84c158d361ad2607c2a523653036152864323652fe618490328dab190c2eb8bf7006600c401a8037069e08bc8d9869f237646742fc82a3054a1fc440a88731e1a44042a8831d12122124183836106c6199414781830daa2fe2605c05500b20cec14f82649813169401980370bd2148c69c49e7806a00dc4f34c03a5d64f7a5fec055006200d402c85c3046a2fee14f826897ef0d343138bf70b4e172432190d28e8f0d34117874697ef2fdc46d4bf98aa6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x273c955810d1aa64e6419e42bf857e05d419749098c521e0c3d485270cca071c18382de920f0dfc848912c8807172411582930696312c46d91b70fb2100a481c639054a2b3a111c21d04460b8a47bc34b1f363c3c8ae48f184664b72472cfa10d55238618381ed17cd0fa6698810d07d1237e15782de8637181418d48db84561724149939326cd15b62b693ae914b1a6c90188a5117a477c46bc007171122f61ab91d6914b480c45e84f123be1a6c0038b870b4e189c45280b1011a2db245ed1df2496480c34d8007166d22961a488e090df0f8c929908c90bb001c59d479f82de1e7a420c22f0b9a0a442d393b10e9a202ca09881f8bf24f7a13fc34904fd1976108865c8f3f30c48108031101e23c22bbc6bb117d117e32b85dd0ece3f541d5813903ee2ae443984c684ff15dc117866d0b4e173414886851016200c4078f6b0f5e1ec4796875d25ce09fc8d091f918620d941b080bd085a080c22f479b8ce250c2381c0a90156006c8a646ff89e21e7a317c34b261d17de22982da859b00b401582cc8a530d249924499805200bc1f185a9219218ba18fc029005605bc2fb8703031909260db81b900d109163ff8fb51f59036606c88a5063e1bfc77682492712247206cc249123a190c4208245122e00b424c89130b920364058834b1f36206440b8815103a1c9c3a08f0d0eba1ee4831885d067621ba06cc0d911ee207c4584499848a245c06c88f72226240c314802f005a16bc29487830fba12644728f13117a1aac48944998c5200bc01685af0a521ef43c688d70996126218fc0d911ee0fbc4208029005613ac0b3818c8493036447b82452856245a06cc841005200ac124857b0af20364058816f031a1bfc3ce8f2d09c6181418f40d98492036446d885c81b303643cd47038e0611e43c483808f3708d41228917067200ac3cd8d5281b309242bc8575048a245c33a802f024a00a4015810f0562236c42e80d921ce059c1a3818d0dfe1e7477684e308ea17f423d86231f362394328891c91b716ac4894249849218ac46b45f78bf217dc014802b02de063464c86fe849300a40158249031a1c0c3c488d70c5f11e41c042498c5e22f446f816702de02c41228917005200b47f48fb1011a0ce411288e50bae0d3442e82490c9613cc9c586a48c5f05bc058862f123a02347bc88e48c5f05bc058862f28660234472462f848a245c014802d005e1e8c82987730a52456448188a50c76511a122c62f10ba16d4014802d11b61a044058727048923fe3428f6f28650b363c4874107021814166462f91fe02c431789030f0221bc319802d005e00ac8868d5f101218143c4849711ad23fe317890311fe21bc66d8553120e202c3d791bf1225241e89f88d691ff00b4015863318a60a9494f48f18bee1a0a317c5ad20da413431748e38b8619e41f79181115118be016802f0c5e14a246fd24b1239236e31888d68017002c78048d580163c72469c00b1e0523160059416917f002c8de48b780163cba458c00b1c4922b60058f969157002c9cf48a980163fca277c00b09dd22860058f40913b002c8b542b580160ad244cc00b20612256005927a9123002c93e488d801646aa444c00b1e5121de005918690e7002c84048718016420a3e9c00b0fa50fce00583f290db002c7e048078016201a435c00b1e91009e005802680d3002c034485f8bae217a434cca91c8a101471e44839c52389c2188cee87fb0c941a04087810e0ff21dac48308fa0ed2432c5db03f10b6e2d982da906f173441b48638b5e2bca355c5a50d550de6314837890c31724a20485f8c9647f23c7c3490f1d1136087844c90b31864121451f8c56147a234c3eb08d10a5631a829490a716bca1d484d8b5e2a1a365c6290d9504de15d813685bf043c16f42e1821e0b82388c1450e21212608790b4908b18a4847483d8b7a4eda079c10f01e520de2d5921e906318a479b47438c6e1d0a39cc6710e7120ae33888a8905316ac91248218c5247ea1cdc679268106f61cd81bc8ec7190c99e46cb8c864cfa31ecc05024903762d480dc8c3f0ce4889459d8caa1d9a2a8cca11bd210146f14535866e444a1e6c14d0296199a1bad0e524ba0fbc99790cf06ea0f2c1e68f51084a14242e192d88a673c8c90d8f84864f0d0c1a2832705c7043c171441f801646f47ef42f580162232172c02905e909e64db89c5269e2702138c06100be15c2132c2fb226e0bfa121c15d0b3908e627b912083af09dc13a8e10839b33cc67582731a01065e2d58227244905de3658b8480b735540c38cb680b3007c011817e80af015c6ef83591b99015e1af943c80ab050c0a08e70806f170c11b80a104d100d6727936b199d00c63a790210d8e203c27185790d09004674d8cb9080a3a52007c631210e4e02005c0310016218400782792401002e00881770472043c42f8031001600dc429889122021a144448033839a202a008c291069208e41178177021e217c008906d0d0217e431894130e9a1ebc46d88d30b9a306a018c23f001605dc31e8762802305dc401880f1e5a1d7418c836105460c1c2a8400f801608e40bb810f05ca00d401b889906920044432828b001e243429a89230aa6173460d924f0fb617e4a0a4011847200442d982e5001622641a480f102ee015c02a803700b2016c88090350c5e213483e816f11fe) (ReplayFast.packedGroup 6 0x25cc1378c3d0cd64ab4005886902c62f2c506426f8c4e2644264826f13010b7661f84c90aa64acc8a380071336169c37c82dd129d1ac6359869b0992001c4c08991133625cc313826fa17609bc4cb8993240e0fe4943466ba45a0a7c5fe452d8a5a1464621852d0a32145c34d8bfb18e114b627f86b3188e19ac612852d04a6098c8e086b117ae055c26b920107a6165c61346b18d521a9c1fe810f0d612f5e3358c250a5a140c5ef81aa8a5b3f8433584ff17ae10941e98c3d084a304c1f6838d0b86479c33b82690a5a076c98f886c97af2f5c9018c4297af30f461b8c3f1fc21acc28184ff0d36314426b90c52402162c2cc8269189221945eb871117f6336c1a0831311e931462818c4702ae31366269200986f0f4c61b815709ad30fe0338c3e989b1aa42ef93168e2333347688ee11d721c446b54c498a2a234c0ec8340986f140c27f866b188e0f4c8ea92ad25f648b466d86b307fa4c5a335c66b0ca60d5c2818c5f186d311e030805d09ad310e1ed8571187f018c26b466b8ca619aa5fdc007180d19ae28186b309fe48242c585990d52176c61e826917f630240b182d10cd530f629d915b09ad0dc61e9837126151ac633b86b10b420fbc60f4bd986ba3982432c1bf10c908165ec82051bea08247104c0997ae06f46048e6c97af2f5c6f44c3b9ab2348c0c18c92986f032c0d44c338b4e23fa617cd3506be350a615d401014d30a664b81871a3d075e0eb81cc97ab2f546e84c278142028c9664bcb8bca2f2a60fd1cb064a4f425e5cbcb1cb928365068dd098371b548c84bfd8b22441a135c58b04d52c761aa81aa828315742ac8b1c827f04fc0a0426184a209822f8cbfd0be10eb633b93bd240e0eb47ab4c138b861082335c341062608d47f2821b182519a633485f30cd530660c38c88982f0abc1714c138b1609a20adc5c902b5302e1a991648d9f1644367426586ae09922f7cdc50bde3962604cd030bca2ff2602c5a7248e47625e1c5590aba2f0a5fdc3db1ffd087684d83db043900be015802f00523242063c0c717f517be1ad8e7e828317bc68c81411a4d2ff61ae835f1cc92f661028bd8818f03140634bfb818e03240608c9e97ef00ac016802919192fbe6c58d8f0a4635da276c59309d90996329826497bf492c0654bd79b7e17946f74b7f80762dfa3dbc5e50f6e2f5a5eacbd51cb108762b8856b043a469a10fc0c5043d28be517821e827f051409f4a2f819228ba102c20d040a082c5ee8dfe97b32f645eec1fb24e607fa5ecc207041e37ea5ebcdb50bca372a5eac35f1c512f2e3db8e2e875b0dcc1d64b7f807a00e466c4af3808a084c0344adf828e052473945ef828e051409e8d72818f17bc05f80c7194d17be64e80c31b7502de2f78cdf016e3272379c6f315be030c05e8c7e95bf327c05b8ce28de702fc06380b9190d07560ea82e28be338841ad8e38827f052c09f8d1a843f44443798cf08433086410f82e28bdf02fc05c8c808aeb17c42ba85ee959f169c3138fa4957305046904a878c4e21ba516c145145928be05d8ce28793011c1e48068899f02ec0608c7e822b05142678114945b052409e8d74829b04fc0a68d1c82c31704958826882a71864308815302c21302101c86b1fbd07fe5168203041a07fc7074203945a381c1018e20945b0804107820b1c1528ae1078cfa945318ec2dc92b521351be631383090df21a12513ced3199e101475d4a1d9992101475a4a139a2e10d42178d0c941b0d7c72c4a07a1be02c24fed2e31e2127c631c904293cf043c28c865723910bd619c8faa81b7142c283815f01b60bd24efd07b10ed02be2da8e18800300ec00280af00021afa268c14d09a1273e31683091a99260e08790f88247304c091493f89e63c8a495c58d0d21248e35d817e923f332c6d581851ad12476021804505f5033692d81ad034e03340344913808a085c034446d88da11ac034490d8b22162c0208047089d216e1178bdc89df13cc27a8982888324746e7438f9b32369c2f28dae82ef29c45078177157d0cbe0b793d485af471c8f0817e81e7043c15883372469004607989df06a20042079ca29052224fc16b8a2d0c8600449ba881d0eba205478688170f12281c3158347122646cc2438365143a18143b4890d0996284a012c6430461004616b8a2d0c860044515871f140d004607989df127e0b5c516885b069600945098a0709961e942458a1d139e234c08783f9003a3a7c27b89fd065e16fc4f8838f0152004474e8ea0865f0fe43488561088227c40548e9d0021009632c80f313be24fc16b8a2d140e122c4e7802526f62872079c32f0c4e18b451589cf066e03ca197c2d7145a0cbc515885b011a284c3fd84ef14390cbe0798337139e0c2416b8a2d0c860d349ba881d0eba0d841488a2881e70b5c5168643056e499c197834d26ea20743ae80f3127e273c1848e5706c646447a392d7123b2dfc6a849178c561da216bc2d70d36245a16bc2d713be0d4c8118a29053215ac48e8a2685af0d241ab82d6923b15641488e54922f001c50349158c6243ea243c22f069e0c72198c2a506310b5e51482992641079e2ac871a804b043c48989df066e0cc415884d90cea023431182d7122a079c0128021090d245616b810f00c6086c8e182e0922711e41a5816f0e4a20547fd8a28921b3d747cf859b03be)) (q (ReplayFast.packedGroup 6 0x409a664c191089522e634088030f3a05bc27084df0b0e181445c4cc58d8e4ee2661c299186a20da660c3e51f0650ca65fc5d71fde4f525ffcbff1e291ae640a8fc70d72139265dc5d70d724f525ffd38b26e91f8e5ff83048e471f6c3f18f0d0e461d743dc4cb9854a18b42c2c6730b092cae0b78b2a996f11ec9fb4cad8ab20912655c291194f1564567478ba3e2192c3c588028fab169c31385c927be437440588090f8e1ea42ac87d5093a198a48cc62712313296336863108ee442c89f4ca3855e0c12650c6271bb6458a64fc62708f621ba2b3c5650ace012a64ec3491e1131761a78c5d0fbd326e15283e922b9312619c8e8886fb4d941be4c2598924fba159cc25258107661a08343056607641714c9580f21ac496b4c499e1e121a37cc6f91b8515de9ad857697673cac320492b97663eb2334c5f1189219a2489c6790b22165c1f79370849705145168d28841b0f3c125891283ff08340ff475380ce018c43592c48d7f1854310892a8b7b0f5448941d383a6071229bcf511ea511862de8536800b1d4c0584003992a3a22000c00500021afc371800308c1326676d8d9109463b1264bc5bf2155325630492da81af035c8e04c93821e4722648c8bf24890ae615c8300991b190c8f78664991718a43324c89891629ca643cb09080628420ded2d7232206f2642c233004d181e31682a50696181a641c07701524c1c03e844a83ab0acc0ea4265a40204e42ed826499030eb46724c7f994634cc0c38db297b30d348359374837b06f45ec8dc898f7058c8064bd9837a2f6468143d787a60f5a44ac59b112a3bea63bcef31dd615fc40a86a298db0104023844898d707dc0134c6788f23fd22b6c16f0ad931961a58ea28aef15dc17f4c6183560c940d24baf82ce23da58acb1506fe2eba62fc34928251fae7e4868310061e7477687ea8ea3253c4b18751132d3176787910881d703ac21046eb8a9a1baa62cc5a70e8d03ae1f680ea98af169c97591f084ef183c17e42739bb209cc13b8cec98a3357465f81851b451be637c8d40989b023419e4c49830a0e3a621c07725ae06b20ffc209041e07fc1738df4987b22fc17f4c0b84260a7a166c6390599100e2d48402829b194c6054145828a053242cc61510b12196108886482cb18140b248b58b9a4ec2172c63b116902fe05f82e4987741bc72942b580d20ad4111492b83e60c022e1c07b0b85182e19d807686b7182c495405780ae0d6c71d46b18cea0ce43584bdd8b36165422546b18d6205fa102cbdd0409170e2e18f4287e7167c0e283f28f6742f41e9838d23a9149e3d98526930b195c9bb44ef987613bc4c284f7133d30ee4d489b109e2263a61bcf9d1f422faa615cf31034d30664bb8cc100ed1e663cc82689813169c8da471181be1c42601cd531ba606046cf4bfb9b5635a40c08dec97bf332c6d581831bd912be325869d1fb212ba1fbcbdf1bd102261fb808897bf35840c38cc297af37c466781831b592f2e8ec90b11de90f6e1ed8f630ad5215642a8ebe9427284c7608d168a6f076c29b40bd817a032467c4b83a3820692296c52d1bdd016e02d8dd68e1b1c341a04ad796be0f945dc44cf8b4e300a05bc4cf016d28be63f82751935283618a817090ab10dc68747b7a0be460a388d29100d1002e00591de87af0f5c21246f9830e32b2358c1e923950e3621285bf217a10841f6838c8b87170c12985a0827b04f40a38d8086b7370c1ad8e22899f031426746a9830a32da2f2cd931afa17946c6466b8b16502210fc21f145d19a66568cd10bca331230bc617020117c66a08d6f0bca358a2b7ced30a5f393c2f28ee485df09649b5426f85224b9a0ebcc3b10a907366d28d61030237a20d4cd6d1be206046d6411583ae07341378e348017492c00540c79b6e19a469a401b8b7e1082005c00b02ba311c28191c50232054400d400b8016031c03b85f1018e066c33540c7988e140c00580c725ae15ba063cc3f1fc2311c2f8815700d20f4c1ed90c500160a84359850309fe1a6c06386a91ee60bbc2c782c1021e06a42978bfb1bde1ac40be83430f7604546b546b1884a1c42354cc3f1fc2311c2f8815700d20f6c00582a10a0613fc335819d181119ae27f8c3f1fc2311c2f8815700d20f4c21283db0d66140c00586b108320d0c3dd4115800e04522f8cc470a06313200dc01b0be119a60c38ca48be302d40d245ef884a007c1f890fc8b1b0ac4a1b456f86ae06a2296cd6b030e3332170c2e11b7d0eb660c8cd685c332a40c38d3c85bb16342cd841a84df09ec704426d855e0b82005c35709fe30fc005826d0a5a3ba42cb8c271f0e0f4c97e8865270909b600584ff04da311c137426d987e311c005867705ba0f6c62191470ade176c13642dd86ae0b741d6869b23ca2fec35980070a5a1324183852b0bde2af45c18b050d6e2cea2f7c66915ae1fe21d6c69b23ca2fec28184ff187e002c2968f870bde17c43db8dc085bb0b740058c470a2e19dc2de86a926e10b7661f8cdb1ee6140c27f800b1f0e3022137c9770bbe30aa136c5bd26e1002e296869b099213fc28186b30016170c8cb842523ce09b41e9879909ae0eb40ae87bb000e26444cd89971302189c85d400b8a5a1a6c005815d09ae43140ae84d707b645dc66d8bfb1d1d002e2968c47187e1acc28184ff0d361eec16e80071336) (ReplayFast.packedGroup 6 0xde481e8b8c86f3477c34d9203000e17341ab92010b2a2e2459d93fb0eb20e642ac829106921f2c3e28a6f0d921f7436a91830aea0ed421a8e9882b716a421687d91fe1036606d80d90d36056c8098ab282b7477c34d815b000e2dba0adc69b24061734003815b062e2db20adc5cd19562d0a06cc0db01b2477c34d8f3f06ae48048f285c5195602c206cc0db02b6477c06c869b06f20f84244c00716f10de61bc8b4e81b3480c244862727be202c3e385a711fe4fec47c80d904fd122631393df10063cb440587af0b4e37545a6855923f10e1e2ac8b59093a14f21bcc47b02de00c46ea415b81b6477c06d815b0d36001c901862706ae194c5c38b390a260e641a4868716060dd492e8e7d02ce0d0c1a0890b107a16b45c0415ba406056a143c1ed11e1056e8ef85a70d36001c0ad88b901b2236413f415b8b9a32ac59b40dda592142a06dc0db050e03745d58bad15962d245d3815b062f144c33685a70c4e156432293df10161f1c3d7853d0bce10a4a0240dd850e036c1bc8b47174a03748178ac9202e16cc5cb40dd9c262e944768ba9168e03742d185ab0b52169450c8b11173e439445481db0c1a18841199379038903765b88ac901ba49740b392ca81bb18ac2ac85130baa19bc58883df08a650343ee87db0fb21ea43b887331dda198c06e8fd709120c5c80e4379850e036c1bc8ac7154a02c40ad84a086f30e1c5a28ba30baa19241bc438782b60e1a250c5a70c4e15649ef88031dda405c40587af0f8e192429e842f28190e1e2d3864312310de67c68b6e850f036c143837917a22d9c5e992d517210de606d828709422d945e7864d0a2619b45c78477227e132c652880b10120de481b82a30f8e1e243d48bc9151a1ffc89a85250aa6040c1838cdb070d128627084a10c5f47c440587c727f5138625085a70c4e1a0440588090ee61e243d48b8b0c8e132c09d851f226a49042a9837b021a2f14544941b22463ea459444a182b632ac5b0432f9d0e3a142508d82850f036c143832f16c62f341cc84f71f5a205c3c9840b17190cbe14380db065e2abc65680b0865f036c143832f205e13846568bb91656173e7958ff689c32d445d98ff6865f036c143832f195a0cbc27b891b1fee205478686b518f23a4c1a185e1052e238c593432f96be15641a58ffb102e1ea409d8b3a850f036c143832f0c4e1fec5a78bb709ee3eb41cc88170f26102c5bc432f82b61bfc2d3864b065e138427b92d289c3192c3ea8b4c850f036c14380b109c22ab41168fad0732205c3c9840b15751386058864b0fa90a1e143815b0b4e192c48c42bd865e20445bc42878c960d2c14385d50c5d0a1e59c8b5d0b9e3c9206dc0db050e0af45658b9902de2d241f28bad1756169c0078b72857b13845cb902f057916ce40a8fc7114e2dc215ecac9168e2dc415e900889c313845ca87eb168913862d38c59158219fc5524287850e2eac5d68acb11de1166479827e88af07dc5f3428783b22ea45a385d5159223b45b8834b09163fec53b8819102a207415787271ed63c343ae87b914324d3c14b8f71173e2c440f688f111510766313931281b70a1c0ec8b6715d2036c5e0843796561e9c8108dd481b707645e9892f15d22d9c35a8657086e2cbc87288a906ea497431081f70a9e2f9c95980da886f16a422991a10fb210b679683491bba18fa14bc4530b520d248d08ddd0c7e1f620ecc1d915ce169c323868510121e243d48abf099644d4292813b24823bd408183070aa62b7452589b504d907660ec8297085a169c47f88fd120209fa216cbbf07c313c431384e0852f1e7c5a941d9885a0a5c4938627171e44fc40488030f121ea479691350a4a040c10a830704da0764454911716590a5e21686b5086e0a5c1ba83e124b910de2e584530522315a216cb65119a232c13f43e19d8a3b8c25384371b22066c68a4297916622bc13f42878b661ad41438aaf09ee2b947fb88170f520f8455e813b0996154c2ae8edd15b630fc6238cdb052e421472943e186823a4a143c64b06960a1c81786a1057a206440b8815103a190439387a91e1a1d745de87b91446262c5bd813b0aa61574a07428786961ad414384f71f5a3a8c7498819102e0d041a190530f121ea422b83e1085a2e342928477027621142a98cdb178d115e1f792c927da4c148ad8c3a885b3eb440c834b0afa16a421643e1960a04ec2a98cdb28390a1e5b1864b06963e7440c8727103a1d7440a8f0d0f72232459d8a01120629841f0828711510f8657b85a91186231c1a58f9d103a1d7440a8f0d10321ebc2be8ccd05520aac14891a11862501c8fc836506c2116422b816d07c2083c0d88f38885b0d2c3d78f6b045e0a448d09407085a4b9a2d9c5b30f16169c2e4871f0e9313dc8da471f8c961c7c55146ff8dfe169c2e491730e911e2e556892b15751d268338fad154d1bfe55686ff15a116ce2d9834b0c963174313932919ad16ce1a5864b0f16189c66c85d509ee434c79287490b66059c92e8b0299b3204459c4cd796f22d3c2ea8f2498bb192c0b784f31e752cae2788b2a931740bc62e8a7e85871ea431685a50aba0b0c4c54cd3821a40e2668cc0f14bd33368d98b668dff192c2ea86fe91734fec924868490830d2442046df89e24eaa270d08b09c10c6e18d86de89c305bc45c857909c1331623d84f1198a))) (q (q (ReplayFast.packedGroup 6 0x16dc2168720821718ac321834f08ee0de427b84cb27de05b40b48817102a1e243c987e7226a0e0420590eb28420aa408583970245056e06c815b284e49740b384a10751056e06c815b045e19cc1d48697212e42f40b38181083a1764618874d0e961c9c3c48b2d07be3c5421b93e5174110de27091350022043419d8a84883b2d2457c8b5b18620dfc3a584018f12147a0c0c22f0ce62cf45838b850bb20f7c2d785111f0230c20adc5d7069e08bc33986750d3e15f439087850fe2190c250919d181e059c40a84e909d6405430686150b220f742cb87330302100420b8f2102b6107427b8b0f1e2a285a20ecbdf23d6247a200c34f0c86467440c8c0f19a2294c53a8f6d20362a0a0c0c8dd14da1fdc2548b8082b72bd478a89fe81b317340ad818101b10f8631d901a8303060419083e1069250e43ac810f08d10f8659e843716e50c865be94390eb2043c5404181864216241a7822f23761a7c39087850c863fec9658c0f102a3c3414883650f72060489a8a11082e29ca190c6430b120d3c7fd8c0f1032205440e8a670e4e3c343ae84170f72281206cc15b0b9a10741a7822f0b9a0a448dd869f06ca1e143ec83210b524e1c90980d90bda2ccc2008b3e864316b42c48b0907c24b2a06cc16f07c6036419045ad95fa16260b792ca883b0acc2d48291095a114c21687d90bd6154c216876f045e4bbc1bd909b083a204c4318bb4883b2df420e8b84895b2d4c4098b3c82b717340ad90e524ba188430a828782ce0a441a48c310e9a3cb47b587551ee223841b0415b895a17341488287082e16240ad8349160e27d400387231f7242f42ae8b228b13280c57c8b3d012a001c01a428785220a0c14385a9085a114c7ee455b94063c5457c44ad8b9a12b4872925d0a7b188430a852888af0c1c22b452982ce0d3c243932b0e9a17fc7b58f7111c214a2256c34f045e12b420b8299052246ec1b292cb035e059c0c18be90e0632a2256c34f045e0a448dd869f06ca1e143ec84ad1fe24b2c3ac8181149a44d452744ada5961d640c08a57226a2962250c34d0c864caa234c22f050e2a042508a7888b30d2c32182a50c5a0c2464788f6883b14442c442b3845e2be458d8b1302de11ec1f284f119390a8e3dc89ee850f1d6453142838eb2295213ec22f242103662fa853c80630364925803081bb13cc7df40318062037457480d905462b9406e80d900622b2415980b107fe0d342eb864b112e109c1488c1526ea2b6c40c8f6b0f5e0a1c569885f2182161c2bc828323f246842ad827c850f16ec23390e5115212b431086411e8a425476386c3050e01da159c46707d60d3455e85d70c96225c28c85dd08d242541c983a1083a2b4c27986a5102e1e4c20542a395d22b243258a9f054602c4572834d05c50a8e2ee8ac915d2175c55e834d153e0a3c56983f50c962b942d4937510321ebc8d084510896111c35a8977255a132c2ca8a1c851f192c27990a281bb036492580d90b5a119c01880dd069208bc1478bc1177a2c6422c8ffb052216a42ee86570545037606c85ad07ea0acc28285010692037475042b381b216b423386b5024e142c06b82b28b5b16b41a480d90d6a06e463685071d4230fc0cc88c48cff06dc2ee86571466141a320d1e3084a3d1484a441da4ba238c96b841c8c7f41ac7cd44018802147a301cbad02762e42300cbd10ab22f4a2fdcbc3273516b635a850c8b2b0fd463685dd0cae28cc6738447025a058c05983a7192222dc403445996320d247098bb9177a0b8e14885a90ab230da147c349045e37541478bad0bae190c91e42bd852216a445a428f8e9e1b1c0b78dfd051d0a8e45a8818851f32dc597403181b2492c018426f845e0d2413741e3825a3ef206dcdd516f900c6018862703b22b9c5658abf0b4e191c265868110121e243d491350a3e14949208103021a0dec1838add149644043fa40318cda00c42ca828f179e2eac5c785130c9a44fc06d8ca510122a3415187890f5244d4292813b02060c1c2ab82e304da078c5e4428f8c4e47c4407875d10063cb4404878910161ebc2d382910692242c8df8c5f0a7e0d841b28605171619843b4403181b20af432b85dd084e11642d68627124a24845c7822f069211dc265913f006241a4404880f0f121ea486a875d226a147c3b4813b0a4a13ec08583c106ca0c2c14787aa8b5b195c42042bd8cae17743b3851918b216b42eb8811015e17ec15e88e31415116647784588bf71d1c4088fca8b6717746fc84470aa61144602445988b22eaa2cac59518b216b64088b6e8b2b192c988431d836606c4025403188f605bc018831c8b0b001c59e428f851e1b422c0c5d104f6449a29ec6010bf6180c2c284e289c30dfc2c0878d0a3d0f862658477122d0de61a78c2481b70a9466940d981b603641bc83e089630e649fd87c30f923f1c3bc879509ca10e42588167015a04840d643e1a3be1a6c0038abc86f30de41f08b63175210dc5de43e187c22d1c5cb85cb0eb237541178291069229dc15783570ca64f121f0d2030b9a0a441a483e10eb20d5c32984e127f61f0c3e58f0d0d921d7462f8f7106c20a8c9e144e1869208bc5a88a611baa0abc9e244a188f605bc36f43e196be2b5c5dc847b02de13c48a9437986f22b245728aaf0d362af400392d5140d0de68ef83790d360ed60038b7086f3) (ReplayFast.packedGroup 6 0x65e0038abe831b105c321806d031a2b445238127045a132c184810d2556352c6b38c3f1ee50636321806d0b82065c0b29375102e1ea40c687611481063640b87a90f123c44093860d02ce06349a7901b1485063640a8701102e1e2440c87af0b5211dc08689f1031a10148d0419788ce4c74636837b069a3e7440b881d0f121d740cb8a41269e07dc521419788ee043431c8495099214240d781c282cb28e4265834d09864672036cabb26ea28f41a6829117f100d603a924b02ca00c403a803500da2eac082819701b2286c589829301dd065e89e875914f104160038b7281df08ac66a87210f3a3cb4778406d82ca00c403a803506d20a8c409803506da036421389f505062cb445982c1052608ac18f847b02de19cc2e6834918621df4392874b0e9e1c843c2872f0d8e065c9b392e71f1624140dd806d251207f42c183e70dc61c5c35e81cf0556041407786350fd21294249436d806a170489e88130506119c98e9197214e31b42838c3f07a64aea141c28314a90da60b28007054705940788075006219d415183690b7e0fac98e919700ee3b1c9d28f5106da16648b44369806201d401a81650546109c1b48b2d146a32dc9108f1486d305bc1b489f5116622bc2d583490f1e1c8c0d981b123f2159c8d042a3882e0a8a1b4cc4f196d0a8e15e8b8e8507191c23d816f197232dc1418b2c82cb00c403a803502b705bc25040d9a8460cf47d54035806a056c5df815b01b200d45ca834b120629f41c08b1702ca431c5104165972a240c20b8a7c82b7036401a8f110c1a056c1d49439217a2cb4222909f1791056e09381670941036601a8b79024e059c5c7836916dd00d60ad80d907020a8c1cb8165144a2c6c0038293012a00d21c0c10f0b7e0fac233931d232e4c0c30585371d8d05961cb815b01b20a8c1c086470b920d2c0b28f9b0ab23da21cbc41701b10e066438b9885473c4409384170c42185414c82a303ca001c72743698c964b1a0b5c5b927d105a60f28e4e81ef187407b88590a1503660ad80d906d232245cc40d982b60da40b4847701b24c741bd834b1ff6100440b40d981b205aa1b4cf110c1a0da4386869686d30da40034375a5560cf4972911326aa11143dd85031d050da62e481270a7a3c4210ecf110c1a0fe427f93b30b2a087202dd2ab2382016a19fcc47215d056e0ad833f16d10cee78886970c1a1c320adc15b067e2df42e4864b06963e6c40c8815103a0abc3938f0d0eba1ee4502833b05224d3c1b08b75060e429219fcf11024e188430a932d050d056e19f8b7d0c96056a19fcf11024e188430a82a3057b1d6453842a38b9214a20eed2c124c22f5a0b2c34b1ff6206440a881d0e4e3c343ae87b90546287c32b85dd02c9036632680d906960b8a0b5c64702d61d64540416b81b2181c53d834b0cae17747fd881902cb08bc15e40d98c0e294203ac031117a036403a8ae700ea03640b2816b03ba2a9411cc4f520121b1c40d833e83bb036403a81651ef22ab20b5c16515663de45514165958e2ab455d84f711262b441fc88d3003a22fc7d688170f261ea4875840b0a4a04841cc83070162195c922407581b200c403a8ab115962afc23b816515aa13c481387a10f121ea428f837b0996191c09d92410aa6426c56e4165957e2ac40039427217a2a848148adc80eb036403a8165154a2acc27a85cf2011059623d84f30c86172483388151f8e409c2e49067102a3f1c40b87a90f261e2423d84f3154618ac2658525081604ec3e8851f223e40ac1dd83690ab205ac0b2407581b200c4321807503ba221c56088a925ca0074010823903ee0cf44ed88ab0b560a4c2a982b9869a30da11cd34f1585077615c85bf1f5a205c3c487a903ba2ad4265823907c22b320eecfad102e1ea43c488190f5e1f1c27b85bf0b92509c972868b06ea406c9729427110a22a40fb833d13b207742d5829305c90dd687286150c420fbc92e83f90f5216fc72d8375156e222c9fd85251152115c0584375a4ba4b94a1f85a506ea032c14891a119ea10c472042b98b922a8c5528883154e22a4a1392e5003a00849a78aa903ee0cf44eb81dd115616ac149855305ca489c09d41f7a1ca1884a1392e50d1622a428e85bf11c6076c4788f950a8a4de203ac03101b20e5c1c084f71f5a206440b87730f5e1e4c3d481f71fe2114c1ef85a908123b8c767808b00ea14141af8d571d1a2f7c8ba8e7483ef220454b8a9325aa149487588d301620c1c090865703ee0ae21cbcaa3154a220c5488aa708ee132c1fc913911a62aa400e80210b7218ec88993e9023a0cf451d8461021a4ecc6b2438195962a541bcc64305224dd47d08ff081b300c445e80d885671d6453540d981b200c20c0c11316fa2dcc5078b0708f63bf20b4ca81054a05a20b6c7a720421c1c3d08741193505a618487451a61056e2e48a6706960a94915873d0eaa1162091ca7920c22e82085ca81144a41845da40dba42617b404583dd284903660ad80d9045e042c06d83a90246508c0b483490ada06045404169969205a45a941238752036c0b682b31026060409194108303043431c830925e505b62568af882d3298c323873881b72cf45b98b7d16561e9c81080da8217056c06c81690bae0d3c1178643233a20547e3816d114e042c5ca416da47a2de20b4c34f168a1e945a741239e2a)) (q (ReplayFast.packedGroup 6 0x38c53990e71422189c5ca85590de1038e8f28b9303ce2e52036c06d23be145434d84890a2a0d5408291e50d36172c1488acf0ab2038a082c35521ce479428a8b4d13f6174c3138b4f0ab2493a036c3550a2a01b48ef835523ca145434d84890b4e1b5c3e393fb01c7001c5bb406da3ca296c5a681e7169d0036082806d001a00d4071818d16ce2f4c2ec8bad0ce20a4465e8a37053216ac1138c351981038e082806d03122d9c5d684f107ca038a0c4c10500da06245a3834d031611e45b8418b8c8649420c4c06d006a06241a28cbe81bb043406e4189846a32ea0b2c5b508f60a4c3e0880b1006203440787270f5e1e74382875d120a4df42c3857f1052091c7db85ed041202441e2804b036206240a38366821344348f88a8c820b01b4006803502ca04240dd81050316286c14582270b6a1f04405882b053230d20c5c18b037732f450187c1197a280c113828b021e202c39387af222a156c0e38b65237e4d342a992c316b5059601a800d00da05940dd8a7916922eac2d391d910160754112823510560d1462241d5a3b2200c3ce8faf16e506ee0dd8a6318662a320ddccc50c662d942e68291099e4764407875d10121ea4228864706123bd41b384c9035e143a0b2c16500d905ae1cc858080db003401a806d06462f04817816a832f439c14c8e3a82d70d341a88ea280db003401a806d03b20c8c5cc8b53197a28945be9161101620243c98b7d0f5e289414585b50cda2efc14c91a1186a3d7c2158429081504860f28b2d047a28d2036c06d006a0c8c5408b9916fa44fc08688090f1244d2036c00d006a0d44191806d02420d141a68e80824308d47d8817514e62da408e810d069a3572036c06d06463eb440a86c1024244fc533412183763eb2036c06d068a48c40b5406d846a23ec0cb400d806a01b4006812103d6063626c902f197a06347bc85d5069a1a8c40a8fc720122dc20d9c34d200d063626c902f168e280423d85d720ce0d34113828b1032205440e87271f8e1d741b284dd0af2091c0c193d48243003409080070b0a2dcc0c5d4330d8e20348b14121801a00d403681098fd632f476a89f90c860e12006c06d006a00340f582b1197a0c8c5a88b97205e3eb440c8f6b1446192c2ea834d20ae20040f6830706a20bec17e81210cae2ee412283990cc212ba006c03500da04240038cbd16fa001c92f80f7001a283a084c643021200d40c5818d06460e14508418b83162cfc45d88b08317192c191838513f504260368105997a00d2036c03500da042408281eb068a136481781b314ee062c53041b389b240bc1a281b303164e3c50c41b3868a32fc5a3418b88f63eb41f288151f8e3fbc2724109806a04140f5806d046a1364817818b14ee0424530418b80da1364817818b0366175411a8fb102ce2dc480487a10f4e1b1c3a0870710364a8435185ff07d106ce1f2823508f61ae47d6418b80da2d1c18482351f62059c36287f10a4a2cea084c47b1f5a0f9435c4105806a01b40ea800714e24434401879d0b0a50cc08240c18612138c2fe860504623bd416482cb078e082408486d30366062c060836683ab00d403681658fd6059476a8a5880db01b41a2923103aa288c53f938f17810756918872d02d617540b289cd14e616d43a441bb902a1b04886416b967e27ec325838480db08d403688fb14fe2f045a88b971f5a205c3d483090a4a2dea036c06d24be06ec396925f02d506ee036925f16a6065e52d8b3f0c9618cc8b7406da1421cb403690a102d705ac0c6cfad102a189c98d416b94e60596319931280db428459f8a5b15de3bdc404878900d903de0038b0681c72a3c31680e3172203762658c6680db0dbc599403580ea492c018c03500ea00c4036816b006201d401a816500da03744ed80d9152a025433780f715820f8c56389db0526330a0b5c16502d30a640b440dd80da00c403a803502ca036407b816b01ba2aec1a68ad10bae0a3a06ec64b0b922ffc06e417b8aba00420b5c299152e275414584f31ca503de06c83f51e22049c1fc833b02f642f49ed861501ee11149aa858b121a234c0b5833f144e4b0423581b70322092415a844f0ea607520b5c29913aa0a2c72740e78aba2182036c03100ea00d40b2806d1596276c563864305264e3c9ba8227147e20641c0872719aa2a52036c035032e00c403a803500da05941c0864b084e05ac0c68ad1220a039a0c6c64b0b924dd440c8727031a0a6454b89d5051613cc725418d9e2a037632589dd01ba27620b5c06d0702192c0b2812726aa05ac54e89e3045a0df20b5c12702f63c4424283f905320e040b5818d05322764265934f0522392410e8010831b0a44782416b869a22044ea828b23e605ac54c40e789e6039c54e837d13c5039e2e49375103220543938f6b0f5e3f1c816834d10fa21fc4ea828b20ae20042d58227173a17b4100830d01ce4d9a036c165067a192c036818d037613cc746418d9e220dd4093416582ca2b2c3218ac7069a0a449ba881d0eba223c20b8a3e82cb063489e833b0376059452581e1157d06ee52081e1156906360c6819702cb190c27981bb1576175c9ba8fbf02ca0e0454e41bb8b8211ec279864326ea205c40a87890f523f1c8168165021e0e04549901b269e2a620b2c4f308f620547e3902d102e1e240368165263a0dec28f418d831a) (ReplayFast.packedGroup 6 0x32e6e487311a91016e01a800d007a0c8c0038351056e016c06581b9036e063c078865707521614396811316e62e2c1f2918f27f61f149e440cb806a003401e805b06a24c6406592ff0379032e01a800d007a016c98c92ab06a2356c06580a906b20a6417040cba01e0b8400386e50751016e7f593190646001c7d880cb0a0a4abc8f3805a81974c640f2829906a22fa479881a301960332054cd491b92061c657405b875206042c2403d801a00d401e804986a247da01ec035001a016c01e8109009206bc02bc64301f5012608d82990cf601247f580a906a2015c7a3834d1f25046e33d80491fd602a41a881e3023e0d34628410980b600f40b440f1860a0bfc5f1886a818f0a2c4f940c18516285a024c04901e1016e01e833920321a4c17a8193067e016a01ed319018203c41a88feb015200f47bf8fe90b32167c14c8109018e079492a834d088104262828cc8818f4954063403da63203040788feb01520d4408d8643007a0ca408480cd834e3cc40eb403d8c861a340788feb015222b41a8803d1f620334084c1af01f5033614c8109069a03ec14582911ab60d7c0668a2122ea13cc731411ba6320a6406080f11fd602a41a881e5000e04842cc859f06520594282811b088d059661582e08243001c3469319018203c47f580a9115a3ec408485050322112408dcf4514521552084c67b05c23cc49308c6108761422066c34d142e27b41718a1481834c6433d85dd0092320c1a88feb0cae1d9c0668fe9057e03040368f4724ae1eea066c5dd0cae1d9c1a8867b0092320c28c803d0d161a3478b81090b3e0ca40f191c3019a075c8f6850524d6065422541098bba146433d8fb10b4205d41bb40fba6ea20743ae834d17b20d940d9829106122742078c5bf08ce4c748958f4500ee3b1a024c5dd0b7e119c9d28f4d00ee479a01ec17d024d0036007924b0019003e0068035001e00f41a880490d6a439c842834d032d038e1a6919d1ece415a024c351100a41d4873892f17a628dc5e082930b561ad414c8c3501c62cbc0248bd10c0214fc3ee87a90c05012623383510bba012484a867f0a8e0f3c9c2850e81c702541f18836807b076401e40998c4e024632184aa807b00d4006803d001d012632b8feb115a0d44087867b00da033418880fa807b1ad41a890e7084e0d44402829903ca394c04c854110121ea440587af0e4e30d407185b5044e3c5488a8247005a024401e8bab124a04842338e47171e012409d85250efe0c34515403d8b6a1c9c1138247012244540168f150f5e3dac33685cd237e46843d883c509b611743bd86e10e764a2427e8281007a0592071cfeb06a228d443385a7237e14fc2a98a3100da03340ba81e2813307945df8a2509f6173431387ad159e4b84663876b0aca0254048845c801f003c01a809906a203c435a8ba914ee0c2407140f186a2201435a835101e213cc1a68ea281e30d4453f8309177a038e1a682911cce4e4471d4099806a003400781eb175a24bc4588bc108f60adc1a8809902ce2a3c3168647061224b4494842717a6038c3008bd10cca4da43fc87f30ffa07bc14887c70f5e3f1c3ae918b0aea4df41b383950639038e5e982b706a202640ba8feb125e03c42ee80c100da038c8c88be302364cec8f6856905223f4c8e0824922b61be2082c2152269003e0ec800e818305d47f582b706a2195c036926b05fa151c096819b03ea11b4224400f821220243d4800f17562a341848525171d003e01a800d020a042440587af01e2109c2d38351056e02640b3800f10f221d453c862702ca11ec4e9886f14aa3f4c2ee82910a7e2a22007c03506a20adc04c81670b4e003435a81050212203c3ae880d0e0a200c3ce88090f521d04319818911e623bc1848dbd174e05ac00780c083130d4415b809902ce0424401879d120a05ac18488090f5218cc2928dbd171505ae2bf83dd06a20adc04c81751fd603c433d85dd0cae16cc0718767074e08d4999802704c24d12082c10510f618cc8ec816b10120d443d4880517760c246de416b86a20adc7f58657209202640ba871b0aa601b2082c92711622efa071c3450532079471840cd8cae3fac6fc91ad00da0e840fa817502660332036c6571bf246b41d38c6a801b00d4006806d01c6477c1aa90e723ca14540828b97168e2e945d48a190ce20f942e585130ab24542082c69b1e9e0d548f290e702d6156428a835523ca041414c9085031213c41cc8e51076639020c4c69b10b905ae34d88d6820b2ee45a88bbd1446171c2ac93fb0f223eda071c00d23be01b4006803506aa479428a869b01c60ed41aa91e508f606245b18a8b179a0f9427881050732176427883e50f461e9c3bb87c70eba10e40b585d104ea223a0c4c64708f60d548f2869b0b9a001c59d83e509e212c45c4410593d21392071cbb916a22e5c53f8bbd0c8e15649fd90b7046101b6006803506aa01b40c490e723be19b41aa91e50d36038c0828b451746285c1f291630a2616d49dd4189801a477c01a800d00da0d548f2869b01c604145a28a7511ce23a41f28633221a001c4048803101a203c3a087a90f3a1c143ae89e90181041631393df10161ebc0038d4516d9038e07186270d5e422ca1940e38b4e173431386811016200c3e3879d0c8e11ec20c816709be0e1c452406d86aa479428a806d1726)))) (q (q (q (ReplayFast.packedGroup 6 0x6341d440a981620acc5c3406b860e000c281800d097e0e4c01e86b50a0a126c03580a91b2e35ec3b68e4881530c1c35a80a9061228f2035c06b26b202a601d816f0136015419083a881370a445db406b816250e402ac5d71fae1924993403b9b4a35c466e8dab019200ec02a8001886a0002025c047074607d4124402b9afe39b46cd8d491ce200ec02a87d701d200ac1e187970dde38747b28957079245140fd93091c3d00e6001818f001a140c0c981b9036e19640904003800613fc006803900963cc409181a5097e1954068404b8006003401c81d7009625dc23381808097308c0064039a556012c00184ff001a1eec0cb8383002a00e2025d2ab0a36000c27f800d00960ff40ce868b0d1a4a6c25f806b087a196460f406b801a000c27f804b064a067425f804700720cf41e5805925360ff4346868b033e146c1d78655243213042a185490c420c048c884730cd64c2c12a82e1190209d463f404b800613fc0068197030d00e602c80d70706068c233846f0caa04d49064003807a0034284917709a6135400187bb03ae50b41fb804b0512403405486b50d16313419c825500b2510c5fb8085068e06740cf813f0de619640f0801300d617bc1c490ff044214b4107809b0072227493a8b7f14561b8c78d8c8080730fdc1e286f3036206542a883ad185200e4000409b87ee10d46404085a01a0754006404b801a1424001927f22ee075c3dd84d509a6012c33a868b0d1a032c0cf832501be0cf416b8051010a0bc44488599243102160eb87bb064a067c06f82d700a20cf411f80590d1a0b841fb800d01520d7c32c81e100d602142f782690e220e24108852d0aa20cac04d8a2e81970034284917700061eec02581d70272196404686bb03c100fe25a84b2800700342849177007a000c01f87e5180500fe28484d309aa035457992ff287e4704127825d04ae1ad474491130c1218343078ec30442071401f816510da067461389571f4500fe2698023026a4a0c0b54003801a14248bb804b0cea00fc601868b0006032c95c8f730272196414e8181026e086c0d282e9047630641b886228007000c2849177007e0d7c5f4403f8096003428484d300f200fc8c88f730cb2023496b91c1043601640f081cc807f01e4001804b001a14248bb849b007e06740cf813f043e1964046838300b203f4240903f098e06f40f091131b0e3a3c94182e703fe116c0a341e18d161ac419e414780762f5461783c517e9015e0f08854807f01e40068659011a015a001c04b0cea003428491770006051c601868b0d1a00fc7b992b90272060409b821b034a306411d837124dd00fe006850922ee2fec60186750272069403b897703d2094c12f8181088600fa0a3c1471ba5073674491d122f505ae98e935d08360fb43754147800601e40258675001a1a2c192838300b20cf400a848102d5000e006829d001a4d6c025850909aa134c03c814700064644046886b00b2107a001c1b30356000c03b4147801a142426a84d3239a051c8c88202828f47347c7800c809700f435a403f839a2fa406480cb04160ffc0f18d2b1bce051c01f83b9085e012a0f1c02b005a34920f0c42f086a342a0eac1390cb215da0c3d35b027219640c3418b945a092c0a18d188313062c0c48ecb07823aa20dec20d0a8e09c20c5c3c3031506ee43988890c2e009a0c3c6bb030d060e32c8182836704e400641b18b0a0ea422980f6834701e40c34197811a00320cacaf523e62bc20c6c2bd157d062e1de83c51d6506261df83c71d5d061ea218877026a05fa0c2c08d0681060e09c91851f1d060609c92de823707a408d416b83d223520b2c6990f76183c03c832d02fd04ae1e186d28247047c08e9177025500f6006924b06ae04e4328803d262e140c0db81218982018631080f0807b0d5c8f2924b02721944030805f25e23dcc132400d807a00348ef411b846a17041358bfd0b41044e74584a31b1104360c28d528217455401a400d807a1acc00641099a9e36740c28cb0820b36843548d5481f70c243218bd881cf01440278313123903761a681b31dde4672066c49d094e361202dc5a50a4d015e02c891d02fe04cc61e403d801a015c85e8035007a4c6406e805b019a039c4f080fb168a29648308b4081f711e432584f311361e143ec9135021a297c52e855d1739039e06681091ef24e3c53240cda17a004406680e707ca175427a90c1142e2aac4e540e793fe039c4fc40cd8c5227dc4e485d509ea0c24646855d1415016e85e8cb300b603ec08292230199041607d8b4b14b62cfc0e5862906120434292873f059d03ee9c78a6680b727344fd8a0500b6284206ec035001a00f402b90bd19664c6408580dd01f604140918baa820b044ca1987a10f121ea4082836f150a191c265924082272e3c53890611709037606e8a028217042c5df40dd87ca463450d8a0f13a613c406e4109a71e295a07dca631692078459e40cd94fa2e5402dc643099638cc77a4057806a003498c80571fd2016c0dc81b7031e064c15b8f7f01e2164c69f405ba5561eec9bf92d7188e142202bc00d006a016c06681af2632015a066c05b006a003401e8323263200d414c80fb019a0c940de829925560b82066c0fb053200d40668be900ee3cc41a881a281f70a441a6828b144227fc6f08a16819b36fc6cb81831951) (ReplayFast.packedGroup 6 0x664334844b005e175c0324037801a0004001802b02be47b48068139021a0d6c189821b1f2a19d494580d317c621ac0288037026e0174488808d0cb20c1c748870d067a18343078625003a1a3c7d182531fbe13242808957038a0d1c0b5807b0b8a15bc0328b2d177e2b9c4098b8e806f0234069819300f2470496b80370046107a001c0010096000c0ee402f977e2d9457380cb171d000e0158307009613240068001021a023448891910272017c99790a7213218940c081671f560d6c286840f0cea036400185c502c6134c435860f1fbe0d1c0178c7b252500be0328bbf151a2d94573802f171d0196321921d0ccd017e4bb8b8280ab0d04748404b8002142a01bd32f006e05fa01cc1390cb2023499a9443007100ee2df9196805f05b49d7402b821a0004006808d00be00ac0c98f8f0c1e1c3434a402b80be06e40db800d0cb204e40918001021a023433a804b084e00ac084806b0076134c2808c6d1ffa42f41ad8e910f66092419e870d0d1e00bc0fd860f00ce3e8c81f81990ebe2bcc334805480770034000810d0cb204e4091805f009600ac09b808d098a060c2608047073e04140cc8249067a022435f803a8057109c32c81390cea02cc2e081e90056134c2808c6d217a3a4473b86910492094c12f82590c1e3e8c0fd8443207e255c3af845b00d63b4c297805580ca0152035c13d157101961e283bd1d7900ae05981e90b82109c84b808d0cb204e433a849b098a00742608047073e00ac84c914f25521884870824909760bbc12f903f03f6085c22d80e9031201ac032838f0be2179407280ba80cb01546b18eb11b4e03447664055897602f4827404b80be06e40db800d0cb204e40918001021a24440468065010e134c28090bd1d221ecc1c6870d144e183c7d18f8f207e0e4c3af834703da012c5798669165a015459240878002003432c813900be12fc260862108fe40fc02583af00fb0f2c283406b95be2ae2032c00d0cb204e4091813700be00040868911011a19d403284d306b63a4419e870d0c1e3b0c7d1903f0eae012c2f0807a80cb06e44888659027219d400e84bf09824264310861d014e45b481f807d229e012c2f0800280bf003432c812300020194095806b214e4b0404694430cb20e0c5f291c101ae03f402f889d03f240fa035c001001a196409192c1001a0194046812b2886016432c81390002043433a807900d60e0c01c81e901fa120426984d5207e131c1d7854903ea478406a80a3010e000c72f412b801a19640918001035102ee50480bd0176391a059d2af22da007c84c85bf263a18ec2b0406ba6fe1432033c60f0c1a182492d81ad1f4604040598067088501960868001001a509c032850d212e035c96040659e624aac8bb811f00ca01aa090ce7b1ade0b1c702410d801a061406f40e99a9e39cc7378e6b15be123c05e812a81bf000474840d1891e4ce2065c22f0ad902ee05d8d1081932b4427a8aac815709c4239407b84c601ec0018373004d02a61398e3b1c1a09ec67c409b8cb2007499a84c10c32187401f40858a8e0e2a035c47d097e130432a87ec80cf08cc01d405d9df62254489403f8cb2023490c403d828a062a000c00d000200f42819334807b00040069399007a3d74955805d00ce0d04345833d1f3e166c2cb83f91e264cbc03584d309aa4ecc04d808504aa067c87f8221007d026e000800d273200f47ae92ab00ba019c1a0868b1f3e0fec2cd83f908fa19e404d804111a9026e02e8001001a4e6401e8f5d2556019c19e8f9f1e260d04997806b09fe0fe49d984d509a61a2c2cd85970b3e164401f83db0b3a1c4201fc03f1ef501ae00093350019019e7cf85911eba1eec281818f27ce1ad202ec001001a3d747cf859b0b3e1644997847d007a2f949d3891311a6017c02e83130d6a019c6088b210d320b9c0e08609207d019e01e800d00024cbc35a8f9f0b362f941fc847d07f619e434588d4807f11f433c84b5096e412c01f82f70dd5000e12982630b4100060019281000100ee013887321e900e625f804710ed00ae1d280b3088608cc0dd401d8c12183426040018002000c0dc81b70a0600f400686b5027219643f0860d0c424c0c74480f10156064c65a810d1b3d00060018503001a06cc25f8047003a0e7c12481fb037219640db87e10c4203c40cc834708fe023419e8039026e00f435a868d0d1614140d7849b00560c1c92b87d310d6086c60e8b7f07e64c2c22581890b8a000403580068057000c281800d097e011c1cf824903f60eac0dc8659036e1f8431080f103320d1c23f808d072600f428283010d7e07b460581bd04223f3c0dd80a9261646640c4800700aa02c40158d971c7a05bc58a402b807605bc04d401d803a000c0dc81b3001a19640db85030fc218840788199068e11fc04684bf008e00f435a868d0d1600e428281af093600ac92b8be30fa621ac189821b183a0ebc9858b7f0a9a07ec0c485c526ba019c000c0c90002365a064d33901922fbc2ae876d1db103265ba816f156d019e03381b100d7190c31f40679d9235842478eaa800336946b88cdd1b5236ac06481430001007600181b90366003432c81b70a061f8431080f103320d1c046833d097e00f435a868b00720c1c18081ed181606f402592f100ce07e47b283b71bd600740df820500d60582054c0a900aa)) (q (ReplayFast.packedGroup 6 0x4cc45bb40d796f2009c55a88cf11a209fa013c9930002009c5be864326ea205436080d716f60e1483680d91409035e0138b7d0c864dd440c87270002043c06b810b140a3c549818afc8217009c5be80010f022dd49a78b78804f0004158810f01ae22f45bd810b16d2194401392f481af264c000810d066e035a086c99306a604340cf8b7a821b042c5b4904516662de48f285d90522329c5bb410b8216126c33e800f1325042e5bc924b166618bc9018b76819b17e42f9920e814f00044c9408393320a443ac894f0106266c359913d268d020e2e38ca680eb0d1c87840138026061a034c0130491015e009846c80a7004c0a7405180260432027c013117d013600988a8808f004c450404580262262021c01311210106009888c806f004c4394027802621c200cc01310d9005e0098026802b01a4009c01700ae004c0008041008e00dc22488bb11d60054026805100ea0cdc14f82910905005e02b8001002a010402380370892004c0218075002e0cdc066401780263f8200ac01300ae003c02b80450001004e0e0804f0a06011c01b80410892005400980170032284c0ef88c0809f0104021817f034900de041803700ae013c026805100a600049ad925b0a0a05f416b90e705364a4a041c037008e010c9ad85010a0a12fc04188ea806f064c0858057009e013402880530002043c0be82d703d60c9401b84732606003c0f28e90806f004c02b804d008e010476380a7006d05f602b804d00a605f401a932f08fa3c4423941938326042e02b8047008607a42808505097e042a0bfc05700020054009808d025605fa01bc0370f7507ae027804d0082010c0288053163a0b5a0f4c043008206920f2c4ff0381039e2df80da808b0114021865306ae328a069c5af03c9020e02380431931015e02380410086034c4258083035e015c28285030d66112425f884710a220b441984f708c9015e04180470086015c28084bf106620bc069884b217a20fc0288053108e15cc2ae84cb1dbd015e02380410892015c41640838106010402180e7104e0d5c4288643258e059c0d240e786a2020e42381e9104e07ac428834b01a6212c00a801324b605fc33a8047008a3fec04180e70e6a206478889e710661f1c41693fb108507a6402883b26b601340f58851069a011c0208051108e0a7c1488e3b1c6e141427a81e883d7034c8eb884a81a7034c423867d0d6a077a0f4c4491059034e42386270c9e210c322855900a2014c2b885c70b4e0134022804100860a7c14881df0e3648a419986a7104a0c1c06941df809a014414881de80af015c68941e78c8648fc7fd41bf8516250a0d3c923034d02b614885a70ce61734117834903ce1a042fa85f9037e317c056874d0f5e1ec48d083dd1f4d079e11785cd0ce6202c4018f6b0f5e3cb497391a11bba02b4228939683cb11e41f190ca81b717242d582930456312c46d87d901b5078e113818c83c307b404441bb8b920d2c0dd8fb681d303a47ed41df853e393a0eec0011385075e8c487d683ab089c14688b483130bac260410b821606220e6c3cd061a0d8a0e0c04320e506fe1a487b718bd06ee20180be8367022440081a983da0c1c018419f866e00020c6c5ab05261c9c3d7818c83130624007406d9bf2011c036414b8ed61bf205fc5c90b5608ac46d82930f9e20a41b085ed06ca081c1e2814b017d06664ba819f16222c3c0cc8b13000200d419b934f22262c2a0d1c2c10001067e33e8199001e25d20cecf0d0d82207c62f4199a3be1acc5888199152a0d544ba800122c6439c40589ed0f5e16d458782930a7e479458641999622492c57685d92402176c5868317161d00c60008031055e3fe20cbc62d061201920cac6430c8e26a20c6c829038e0b920c5d34f12a9062600080f30061061e11b8c84830b104c20680de82db0f1c268416b85221b6a0b2c5530ab212320b1c75912b9058649c938f129d057e19b9336818f0a440634113a0663fea03fc07f25f1033619780cd022502ae1ec80aa80bb18c416d402b80ba00aa01fc05d007d051e02e8c92828b01742e1414380ba306a0a0c05d27a104fe02e8410827b017442c413580ba10fa095c05d03bd049602e8242821b017446a40f580ba03d2084c05d25ed041602e91c281fb017493740e980ba12e2072c05d23d5038e02e830281bf01742d040d98f022dd206bc08d001d0356142846281a70abc18040d182de0c6a065c007133502f6318894e8177001c4ce40b38bae09f2044c5d701c5021e35983a880d71734035407b8c1a0dc203ccad913bd01ae1a48f7080cf18d4483405d80ba0d6c03c84ff0c261874035806680f304941bd82dd0a32145c2b58c6318de31c403c840517b625dc5f08bdd086a18f428b851916aa15645ab40798a32145c0a08b1f0aae2c92035c06b27d60ec2035cc6f0a32145c2b58c7118d2184c30e84bd18b6127442b405d98e6146428b856b18e2017456286b480cf146428b856b024a31a46388bf1091e017202fc1550609017628b8519180e145c28c8ae2809740cc3504037802a013c08c402f8ca63d62015c61b01fa4f42006c7e305fd000e32c8300800300ac001815f060e0004006803723da2f8c8c8900d062604e4046891110d6014410d928b021a037c386833d0c1e189400e868f11221b3c7ef84c90a0216647cf83470326) (ReplayFast.packedGroup 6 0x7d47fc404f87fe058c01d801301ee006419c8167082e062a01ec3ff0076004c00f80f70032170419c8675028203fc02c859f049a094c0508423033a1f8414884ef1c9500661ff803b00c200f400c823701424be46114019807a105c32c8123026e007c03083ff0076170433a80df07da0fc400c804f00c611bc052804709aa04c400e84bf013e4bc40bf875726761532052c1f303a5018e00f85c10cea037c1f883ed009e00f420b8659024604dc00c83ff0076018428685090d16134c0bf818101d500f61ff816300760184009801f01ee105c2e4867509de065434e803d00c602fc05080a504be04fc8e7816e814b0ffc01d806102c6105c00f801301ee13bc2e481950d3a00f403185090b8219d405080df07da4a1c1f8804f187e3dcc623850d0d1610941eb928309ae05fc0ab8019020218541808c0b04d237942a581f88143094c8f34063902a3c3440b879306720ffc33a84710072018c1128237049a02d405b834d030e05a461680bf21d62544198896480c70ffc33a81851bda35a46d58ee31d6e332c27f8111091e3b5a01ed1770a1614243458675007211bc1ff85c101ea02fc08f811d0cae018c011803d0b3e09449bb8e5a807b06147b1816e8073094c071401f807a004c03083ff02c600ec2cb85990b8219d409c8039053a06940c083471826108c97c8471003e06743f084bf0c4204d405240398272196419c85c10cea01640c980a108de1f8401c84bf25e2188435d8f57068e02960018307002d02862e084ff033a108c05080a52525064e2e0850d08421a2c0518c94807b165c009833900c20ffc01d85c1007a1434284842122ae1a2c623825f07a630fc26b815725be016464a8985250500f60c9845100260ce4030841707fe058c2e4803b000213bc0ca869d0bc20d340b4818716623a7c01e825f082a473c4aa875912d100f632b85970b32170421190cf007a069409682f9008e153c9368798807b195c238823f0cea068405a801f033a142c01e868b01e9067627f9270807b00f49538cca8327004c19c841707fe058c01d81670002062e2778187869a3c9c4a4804d8612005e148811280270ffc01d85c107de509c27383f90d16188424280130736005c72d804d02ff076c478934503e64dda00bc013002d018620b806107de509c92e84e70a0a063c3108615192e028c37681b701e1018620b83ff02c600ec03093031f56444c28180f7017e49340bec4ef032a05be0b7894d0472254a0b7c5c90d3a205c3d48aab139e2682030c417000206bc0b18061068e3fec1a38168829f0c244a9406187fe058c19c84170076018484c839118ca183c30484ef027204bc0dc80f080c3105c1ff803b0a06053c27786590fc204e40db81b900c1053e3898162802f028412f8017268a17820a2c35d1c9d03de20b8000807703dc1f586750b82105c01d84670146053c19c814504be17740b18001069a3fec0b481af0a1213243a8862b03ce154c7ca89b282d31c7440e4163829e0ce420b800102c625c20a7c4171f563f0c0a780010175053e9819113082e00041c88759031503de07b84170002252a07bd31901ee068c0a3c95f091602b207bc97f000203dc89e40cf8c6a033c248410d85da237a02dc5cb00b5036e32c814681b302fc05680d90002036a085c291268d036e4ce894f0d663eac85e899520c224e419c875912c5036605f80ad01b22674087944681b3105c08780d9066e4c0a06cc10f01b2511c55f40d981b21acc5078293055e00d40958659004e05bc14c85cd050e365a06cd13d23be05a206bc30902f902fe05680d9284616fc05f829301b6000406b810b147902fe05680d92846043417a80be821b02b406c9423021605f206cc0ad01b2042c0a7810d082e05f6000894e829f190c2e485bf01b628f40879303269e4dd41138ab7031a2062086c93913b20d2c7fd88191ed6172434d8291022606a47c5410b82160b040008ffb102a3c343ef896282170b041a5800112c503662df89830522000406bc5bf1306253c184834d022502fe0008938815b2c0c0568b07017e2c1406b8a9301b227ac9a7938f15fe14d452640d9815a2c1c1a68b031ff6035c54980bf160a0ce411a85c1015a2c1c1a68b0301b2452c57f40d9903a1d7406b8a93015a2c1c1a68b0305221e044478a4c81af02b406b40bf815a2c1c05f8a9312e60234056867d001d02b68ef86b3160a02b457d8b0324962bac3179203160102b606c8b05160602b42e59201011a176c5498317160103663598910815b2bac82886b3160a02b49ce8a92815b2c0c2ef80ac81af2c1c05fc0bf160a1d1c2d38b02817f190c6079375149a205478689730696227c58185c9082e27ac1158723173a312c8dd8721017d00de9a18036804f029c06b80270686042c5be8b79014e03645bd410b814e2dec5bc85a70215029e45e8b7d014e28143218993021a0c1c5be802703c200c2086c0a7234a281206bc0d716f6043450280a7882e029a086cb7901ae2dec0a785bf15fa0a4c0868b7d004e2ad4115911316ea18a441890612352071c533875b0ff2237c18383611b7a0d1c8f28b76829f035c5bd911316ea1a64087906114cd043606b8b7b004e2ad45bc840301ce2bf2085c0270e8e2ad206cc5cd0b4e009c55a83490522067488d872f0fb6299c03585e903da154c66d93bd16ea))) (q (q (ReplayFast.packedGroup 6 0x1a6c0654087917a025c03c8071013e444c04d80a1007e01bc4728086814319d41ef85a9072200fc03788190ee61ebc20486ab1fe2022c00882890235026e889809b1d1200fc1a58b310021026e087809a813f00cc79a80a0812f027ca1580970d1618ec087860d00f2028c08786ab20521f6c0218f0d052e0e42051c07107fe25541848e771da6050c5f18472813f025c03c80710c76027c050c9b92052267204fc63b021e00fc037809b10320e443d783390d56004204dc34b166226542458954812f01e41ef85a9012e02cc0198691217a170491186b70021025e03c837900661a442e08097244624ca04bc0330d22170491186910b82162c3568946810f25a4624801080f3025c4c78087012e01e44c6898f082e027c4a6409780f222f44c640798b9a025c2ae8079130d025e03885a90bce1f6c3608ef680f301c431392e1126e16a42a98cdb129a25ac8ec407180f2114c038809b08a6202c038898f012e437c4c487af1a89026e003898080f3025c229807880e3114c038809788a6263404b894d0136027e321803f00de24dc40b87410f5208c42a9855d130e18ec8f481c720c631244b0409b88a600cc8ef898e812f114c4c68097006644f49118936812f114c4c68417010f00fc49b407180e201e67e8898080e3200c776806f869a3fea01fc5ab0526190c15c806f0aba190c11f85c924464dd411380711032063401f407180de1574889803e80df08fc34d86b5244500fe01f89690806039c4bc403f8c8616ac149823f007e0c1c1848955056e0cdc8fb826d11be0d1c0a88f55186e0c0432b89b2807f16ac149803f271e255201fc6430b92260c8fb85bf068e25e461b8f9b0aa626cc40c88170f5e1ea47f8898722922684292899480671acc05d4009937200244d8402d934a00fc0168032807f00b445e89a8805b26940168951181a2592019c9a7135247c436087db1a8a480c4d1402d8052269c2d3874712c900a64b284171276100c0738198801301e400481dd005200cc8ec400980f2002400089c30026270c8308946805300044e24009807e0024014800112e100a6014837f07c601bc03c8235010e1e8c3d086c70f12203403886e9005a2712043c06f046a3d2c014402d867217048444009801201e4043852301361e140168b0712fe01c623c89f0805b026c3c2876f0012021c29180790392148401682a500de08fc31b83e3007e11e48ac89f100c6124420380c3078e213c366904117e6025c0388f88813700fc03c82a50c6e144433884790e6e0024043809b0f3a1ca479183e30a42154c11787cd0a7226fc04f89a92292263c219865b01a5027e24d819481373cb43ce8b0712fe27942c38e16810f021c2c3809b0f3a027c5838e1712fd027e04d80870af601e415280090c6e00fc288867108f20dfc39b865b019d026e03c87b5013644b401f4087810e11e401f408780f20a9431b85110ce2027c0438736813f01e43da809b225a26749fb902513c9026e39e82a5160e1fbc4bf408780f23cb44f2897f00f23cb44f280090a2219c41f185af0f9a26741bf912d109a2a6c03387bd078e127c3ba84070186178c21980d480df01e4000899d12fe251c37387bf0e5641e2004c029001201e431b85110ce20f8c01f847909320dfc42985331f0a1bd43da87bd0f3a1e349ca829513e201bc0838087093a127c1b58737054a0a9c4279434810f01e4004803f08f2214c299863707c60f440618f850f6a1e749ca87bd0f1a0dfc4f88453010e2fcc52486d8810f00fc23c80791f0a1ef43c686f500121ed43388295010e18dc28887430cbe1cda043c1cb0bfe0b144104009807e0024014c00112fd002603c8f850f7a1e3414a810710a61ed43ce939500de0dfc23c89f11e5a14cc37a83e30c6e0f441e185af0a2219c442780090dfa314c0b84009818600a43b586dd08c6025c219842f0f9a0dac114800880f300044ae406388f20dfc14a814909210186184893080b3254c9c7893c80a3252c9c78934808b010c079803d008a0d340538167011a217c5b74045807a010c1a880871eb5010e01e8001133100f601e83390a5601140218001269e2672022c03d00860ce488980448087105c01ec03d0086000401e86b3244624e2023c3ff01b100f601e803f007a00040b040458002265201ec03d014e14d40088b85017e0f8c5708b6b0c860a4c2d591f7068e3fec61b88190aa6301c3d791491fe22cd201ec03d008a00fc08783372606011a027c55d0526169441881c705be0c1c1b0875b0f5e39a48d44047960e283c4ce858d012a32d2022c6b30215010e359815e807f00044ce403d8b92169432186290aba0a449148beb0fba035c19b82b1121100e6315862d0c5229a2015c525215224fa00fc0db000100662ae82308027105c1ff81630076004c97291130032004c7d5801f09fe4934981401f80264c0c307860d0c12444c9728061082e0ffc0b1803b0b82142400f84d309aa03ac0518015011a060409c80592886131c94183af09da4d7493481f504ce0114001401fa22600ec00cc00102fa02fa009c061082e0ffc0b1803b0b8219d419c8013003e03dc00c816700b2050408480ff005614343458051031500ae00f85c10cea00f406f80190672004c0a080ff026600ac084944307fe00ec238846f0072013c32c803f013601e40978043008e) (ReplayFast.packedGroup 6 0x168c484855300764852024c643003600a40189375102e1ea41848049142e14945054049811a278a018c01b0052005c1a58c0d13a2043c98189f3021e1a642d182af062a444c00885110c86175c1178f9b103221243cd8071025600d44a14029802e444c00d80c90052190c0304029802e00a474484171f8600041c84029802e444c00d80c8802f002c024841700361a344c18017126600d409589dd13b200d44f1862b0472275c0b285c90c860d3414893750ec630dc40c83070af63dac9a98030802f01243468983082e006c3218017128600d409593f9258d005e00580490d1a260c20b801b005224e41a58ffb10323dac00b830700d500a61a58ffb102e1ea42e48049082e1a2c00d862b00520c1c168852500ca1b2c0898763014a132400885530272371c25f40298016012420b834b0b923fec40c8f6b102a3c3440e875d102e1ea4321862b039a1a344c18029009a01ae01881ed00d50136053941304de070c7c58361055202e40da830b0e1e07c2014c62b055e3fec40b87a910321f1c2ac86891b7a04ec0f6830700623fe401440498c8601240268061981e0072026d3f500930004345801b009225b4624894280930124030804d0039018600d89c7009b0d34026404980021a2c00d86430cde3124191808d12620184037893d127618b440b84f308f61ea46bc809b1b7a154c008894121361d947ca401b8c86002c02481b30bae0d3400d822f00e7190c7cd88151e1a0c6415487cf01da38b440c8f6b2376312c3f880cd039a1c842be828b2306200406e8073061602e40da87090e161b8437d87151a5a05cc9c6882b055a16c40e782408037012400d8643001606cc4b6404980924e3c03a403b8cae153416a810c8037006c88985c9069a3fec0f1881880374d3c03d80770b560a4c2e486430cde01fc01d8ffb186e206440a881d0ab21c9c3d78f0d0eba3e64228808111b608ac8d181bb01160f7400d88a281031c9c2d58a990162195c0ea94550116478a01dc23f0cea0d1c1a58a99007e00d406d812b090200ea03fc34d080616ac14986431ff630dc40c85530ab21ebc0588f190cae02247018aa880f701dc149823f05320cdc7154077800200fa01dc139034e00ec2818505036e06e418784bf18860f24212407182f62882017c00b0d69007620b8074801b0ea4005c00b0d661a6c925835723ca003401a802d000e266c00e896d016218bc4b0401d8016479401a869b000e265c00580350d36001c041400d8ca6163c1ab91e52496002c33b8531027200bc28181b9097e060c00e809101d200340409443035900be09c80a10539002e1a991e500160c1c0a688f50d661064096865d0f0e00bc8e28326805f002c3c38335061201d2005c353001606dc0dc8419031e00bc32982b701e100be0058419031e059c03d81b90a2a1acc1a991e50a0a06bc08790e7056201c4621802f1fca1e1c2c7808d05a20c3c8f193770ad601dc72685fb0166458a03dc41902b2002a03bd085014a05ac64f80c680171acc925800b00020d4c8f280770d36032c15b9237000e265c4cc89810c5e264203bc00b273a46441a9841902f24c5c05a82f302aa0452005cfe70562002c90080770f0d002e7f3835321ce002c0d58299025a01ec8e28c1680f70bcc08a40778ca60b444328be680171e1c359835323ca3f9c0bc924b016a09c403f85090336439c03b82990a2a059c33b814d0ca648041ce808d024a0b448f1847500f6002c05e82e1210a05ac54380c6817b0a64053886912f5028605081a6816f183431d8f110011000e001830f06220052059cfed06cd028e1a18e90812318840c440758002004a01dc13924660002009c01312a600ec4a680bf12ba08e44a7403b817e25744ac803b129202444ad803f1262170430f8235067231244aa860f00ea452a048c0bd12b202fc048895c8077028c4ac80bf12ba01bc40a86c1007e24c401d91f112b5028e4ac801312a602fc4ae83e30b5202ca009c05d0c4e02fc4ae86430026253c789895112b217242d380a321a501764ad80131e2218344ac812702ce02fc4ae803f00de24c440a8c491e1a121c4a44013816e01744ad80bf12ba256401f80131261017605f895d12b2253402e894b265e254427b864b0b4e17544a7863121b902fe81e894e816f252c02e89588147243c4a98347100a0d2c4a440538b7a014c1804095882e0304087869128060cdc05f89e3016e508c54e80950b1600d47e28ae71dc6333c64180a2817f02fc067815b016d02fe06080b7021e1a442c59403066e105c06980bf1469034e06780c1016e043c348858b28060cdca1190bd0cea00d47e28b2d1792036c1f18475171e2e6c7ba93f6819f030405b810f0d221644a0183372846033c58b8f9f0069033e060810f0d221644a1190bd0cea033c7cf8bb101b6111484f8026819f500c19b8035016d03269a780108183105c08540bf9f8a00d205bc41701570a6472780a7852206fa052c2910181028e11680c880c718d403140a18576008407c800c813f1acc0d8409b8f060b0a04bc60904ed021e3088619098101e60008a0d067901c610c82a080bb021c04b807900ba0de44e2405d80e2021c02e809a812f01c4043809b0d36025c00390de812f021c0388079013618ac2fb808707fe01c404b89bd1da615640558ee48137266c31382da812f)) (q (ReplayFast.packedGroup 6 0x5742698119004600840708085261631546008c21188231f409482070a461bdc38c81d0801f0494072850a801312fc09e84c6800f001c00a80090155002e0278323001d002602782351efe002412a80151c9e0a440054009997a00040468195046a3ec40b390a100ea002400980170036002c2e680190d3a007440a83dd0d823e448ec804c803b175c34e8817102a20743d48fc70eba496402388351072053c1a6862701f600940e68ef5009613344dd401b808626a44cf834d0c5a0c2407d85d718ee2fb40cb8c8d018a05b200bc00b0b8a065400b8019069a0a44184804a803300c45e584cb1339005e0218c091351004e65e8001214202342778015046a3ec40ba8feb011a002c1488e4f22b614ec109845515e6015c22490af037a30e40368a44801308d47d88175197a00041a8808d21423dfc03a82b70cf6071400484ef001600541488e4f04b6005c8ad853b0082045c8068f7726e626cc0904009846a3ec415b8cbd06a23dfc0058015002602a40c880088027005400080170026195c02f8be680274dcc00940178c12017c04b401393663b9a007c013000d002e00a91df0016458c4018f2d002e270c009800f00223754573401783b2002e016800b0056006c00f801d002e450440a8f0d003200bc0134019811a0062016c019011a009c016802b0696006c32186a1102a3c347e3801f003a0344019402f9baa00ca016c9110031006e00f801d003600bc27a802c8037007c00e924b0056006422f801b0c920234013822f0bae48f4019401f803211f433c801f0065006600c802d809e00aa00cc69b000a00ca00bc34d0055004e000812b000900460468004801b043c07e82ed006d001e027803f000e0034016804d0062190c1a5822f0bae4dd40398817102a01143d48f0d18a6004c66d8553027600f2006c00d007e001c018803d0916004c0268cdb008a08ac1a585d700e5003600380310c8600fc1a58553001a00646068013055e04ac023803d00221fe43f890531dda3e147eb92a1006a00ec8928038802304e431485531916198c18384c91ff21d7c25f400d802a001c0188643007e0d2c008800d2202467c1ea8007001a0abc2a980310c86014406d8481027200a400b4051801a001c15785530cb200c43218139002e054c0dc8052802f142c01e84c90c56198a003c04f00b2005c00389b920da202c3d7934d1385001e00380510059005e00b803e80b30164005801080b30164008803f015e02ea02cc03f128e005e8b18017100500fe4b6803f009e25c201fc099007d015600a8e90802f08bc1a79356800f191c018899d0996001c0098cdb0aa63282003c99d000e0b04748801700a226a401882350f02004c184899d0a4a1fcc47d8fb11f8e1b044d881671229014604680310c4e2674003800d220204ac1578cdb06f60f544d884790d0620243c48491092e1324081850b044601a2027c00b23bd003e396804f0a161cb4000810f000a126c26a800e809f001424d872d000206dc087800f8cb204e463a8ee31b22041427c81d71ad90016002800e809b001413c4049800a0d0a023c005135d01160028944808700144d3403f800a25ba01ec005133500ee00289bc807300144c64035800a25f2019c005138100c600289c4805f00145b1402b800a2f4a013c00515c900760028bbc803700145e64019800a26da00bc00506810056002802e80230014051400d800a0152004cea3028a37ca002c00d23be0074004800500220004009800d1f5642642458391067202aa002c005004d0046004801d003213640218014800b002400e8011000a00560008013181a258a002c0110036005400e80130032002400b86430612122c2af802b12d2258401685af06fe117c002401b8022002400e8001028e004a008c01d00120ce4008801500a1004600e80010672002400e80170026006c9c7801080370074009801909b201141f18339001216bc1bf801b0f461e8436390530ee61e24166881b1e0e3e14203915900c601bc41183c50ac6030c11c904e80370074009801909b2011419c8009127e006c804939506fe16bc1f18479039600fc373884d00ce1ef4049808f0eea1e3420382950786041c231814b00f1002600e801909b2005c0008008802b0074000400380060052014c1b900d2000e2268002804f00347484019802e003400c8027284e32cc34b8095067a1c3484b800100ea00a42e080b702ce25fc4dc82a527b6263c2d7851107ba176442d40278032007400089b08033006400e800d196600041a8901900b100662eb800d012a009c1a580170002190c7cd88170f5200c44a989ab003226b2018c001001a19f402e8baf212d009e00e802700530004006869707221c32013c00112cd007600680948037023449d4017a17a003600b800d002e00cc00d8017000e002c0008417141d006e00e80170066006c003800b006a04ac14980d9004e03bc55f401d847e005c00d800700160cf488981768037005c019819f002e001c00591130036011c00e841723ee0ac41a38b85015a013c507401d8016005c003801b008e444c5c28a71007200f42ae90612746283c2e0823513fa30442c2809f038e016a00dc00d002f007400b801b0052105c7e18001181a25b200ec01d003700a400b91130036190c008803113c64dd440b804913a2260c8fb82b10b16) (q (ReplayFast.packedGroup 2 0xabc63a80db0902000c25f850b00fa00a2001c055009e00440248005000231d406d8481001204e400582af09a613540148003034e003c60b800d013a4b02007c04f000a000463a80db090204e400882af09a600a402a80490012097c9604009847e04e432c849b055e043c16082d905a600247fc800f010e) (ReplayFast.packedGroup 0 0x7002a013c00281390002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30287 : (runProg 6 (evenMask 217) (s30287,get4 s30287 0) p30287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h23 h30 h32 h46 h60 h64 h78 h79 h87 h91 h96 h106 h110 h111 h112 h120 h124
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30287 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z978 4),Z5146,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1925,(R Z6232 u64 64),Z1925,Z1925⟩,⟨(R u57 Z2926 57),Z7533,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4376,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u23 Z1152 23),Z5396,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u121 Z2125 121),Z6719,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7740 u30 30) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z436,Z4647,Z436,Z436⟩,⟨(R u91 Z1391 91),(R Z5667 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 Z2498 112),(R (R Z7005 u46 46) u110 110),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3452⟩,⟨⟨Z653,(R (R Z4849 u78 78) u106 106),Z653,Z653⟩,⟨Z1735,(R (R Z5775 u106 106) u120 120),Z1735,Z1735⟩,⟨(R u53 Z2729 53),(R Z7247 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3978 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R Z5168 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1974 u110 110),(R Z6400 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2944 121),Z7641,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z264,Z4490,Z264,Z264⟩,⟨(R (R Z1234 u96 96) u120 120),Z5531,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2196,(R (R Z6789 u46 46) u110 110),Z2196,Z2196⟩,⟨(R Z3234 u64 64),(R (R (R Z7793 u46 46) u64 64) u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z493,(R Z4717 u120 120),Z493,Z493⟩,⟨Z1473,Z5696,Z1473,Z1473⟩,⟨Z2573,(R Z7052 u64 64),Z2573,Z2573⟩,Z3527⟩,⟨⟨(R u79 Z748 79),(R Z4870 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1797,Z5806,Z1797,Z1797⟩,⟨(R u117 Z2752 117),(R (R Z7361 u30 30) u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4029 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1097 u30 30),Z5332,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2013,(R Z6532 u64 64),Z2013,Z2013⟩,⟨Z2999,(R Z7670 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z346 4),(R Z4540 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1288,Z5551,Z1288,Z1288⟩,⟨(R Z2238 u111 111),(R (R Z6859 u46 46) u110 110),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3331,(R Z7822 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z554 4),(R Z4763 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5719,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2639,(R Z7117 u64 64),Z2639,Z2639⟩,Z3566⟩,⟨⟨(R u65 Z845 65),(R (R Z4899 u78 78) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1834 4),Z5837,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2788 117),Z7432,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4174 u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1120,Z5371,Z1120,Z1120⟩,⟨(R Z2054 u48 48),Z6654,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u60 Z3072 60),(R (R Z7701 u46 46) u110 110),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z387,(R Z4584 u106 106),Z387,Z387⟩,⟨Z1337,Z5579,Z1337,Z1337⟩,⟨(R Z2319 u46 46),Z6937,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3382,(R (R (R Z7849 u46 46) u110 110) u111 111),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z590 68),(R Z4815 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5746,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u60 Z2680 60),(R (R Z7159 u46 46) u110 110),(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3629⟩,⟨⟨Z905,Z5110,Z905,Z905⟩,⟨(R u53 Z1877 53),(R (R Z6086 u46 46) u110 110),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R (R Z2857 u87 87) u120 120),Z7462,(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R Z5152 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1948 u46 46),(R Z6310 u30 30),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2930 121),(R (R Z7574 u46 46) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z225,Z4398,Z225,Z225⟩,⟨Z1182,Z5411,Z1182,Z1182⟩,⟨Z2138,(R (R Z6727 u46 46) u110 110),Z2138,Z2138⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z7759 u30 30) u46 46) u110 110),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z452,Z4686,Z452,Z452⟩,⟨(R u60 (R u32 Z1407 32) 60),Z5672,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u112 (R (R Z2502 u110 110) u111 111) 112),(R Z7013 u111 111),(R u112 (R (R Z2502 u110 110) u111 111) 112),(R u112 (R (R Z2502 u110 110) u111 111) 112)⟩,Z3469⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4854 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1760 u106 106),(R Z5781 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2736 53),(R (R Z7254 u30 30) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4002 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1030 53),(R Z5179 u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1978,(R Z6454 u30 30),Z1978,Z1978⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7646 u30 30),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R Z279 u78 78),Z4496,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1253 57),Z5536,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2210,(R (R Z6825 u46 46) u110 110),Z2210,Z2210⟩,⟨Z3246,Z7803,Z3246,Z3246⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4729,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1481,Z5701,Z1481,Z1481⟩,⟨Z2585,Z7077,Z2585,Z2585⟩,Z3533⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4875 u78 78),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1805,(R Z5812 u120 120),Z1805,Z1805⟩,⟨(R u53 Z2756 53),(R (R Z7388 u46 46) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3750⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4042 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1101 u30 30),Z5338,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2025 u111 111),(R (R Z6586 u46 46) u110 110),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z3010 57),(R (R Z7678 u46 46) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4548,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1310 u30 30),Z5557,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2242,(R Z6877 u64 64),Z2242,Z2242⟩,⟨Z3339,(R (R Z7833 u46 46) u110 110),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z561 4),(R Z4785 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z5724,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨Z2658,(R (R Z7124 u46 46) u110 110),Z2658,Z2658⟩,Z3591⟩,⟨⟨Z879,(R Z5078 u106 106),Z879,Z879⟩,⟨(R u68 Z1848 68),(R Z5859 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2808 53),(R (R Z7440 u46 46) u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4270,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1125,(R Z5376 u106 106),Z1125,Z1125⟩,⟨Z2060,(R (R Z6674 u46 46) u110 110),Z2060,Z2060⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7708 u46 46) u110 110),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4607 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1368 91),Z5586,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6953,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3405⟩,⟨⟨Z605,(R Z4820 u78 78),Z605,Z605⟩,⟨(R u1 Z1663 1),(R Z5753 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2696,(R (R (R Z7167 u46 46) u110 110) u111 111),Z2696,Z2696⟩,Z3637⟩,⟨⟨Z914,Z5127,Z914,Z914⟩,⟨(R u53 Z1891 53),Z6138,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2881 u64 64),(R (R Z7475 u46 46) u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),Z5157,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1957,(R Z6338 u111 111),Z1957,Z1957⟩,⟨(R u121 Z2935 121),(R (R Z7601 u46 46) u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z242,(R Z4406 u120 120),Z242,Z242⟩,⟨(R u32 (R u23 Z1191 23) 32),Z5521,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨(R Z2157 u46 46),Z6740,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3205 u110 110),(R (R (R (R Z7765 u30 30) u46 46) u64 64) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z462,Z4692,Z462,Z462⟩,⟨(R u91 Z1423 91),Z5678,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7026 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3475⟩,⟨⟨(R u79 Z733 79),(R (R Z4859 u78 78) u106 106),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1764 u106 106),(R Z5788 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2740 117),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4014 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 (R u23 Z1039 23) 53),Z5186,(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z1984,(R (R Z6478 u46 46) u110 110),Z1984,Z1984⟩,⟨(R u57 Z2952 57),(R (R Z7651 u30 30) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z316 79),Z4510,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 Z1268 121),Z5541,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2215,(R Z6838 u64 64),Z2215,Z2215⟩,⟨(R Z3263 u111 111),(R Z7807 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4752 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1498,(R Z5708 u106 106),Z1498,Z1498⟩,⟨Z2608,Z7098,Z2608,Z2608⟩,Z3539⟩,⟨⟨(R u32 Z770 32),(R Z4882 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1815,(R Z5824 u120 120),Z1815,Z1815⟩,⟨(R u53 Z2760 53),Z7411,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3757⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4048 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1107,Z5355,Z1107,Z1107⟩,⟨Z2030,(R (R Z6614 u46 46) u110 110),Z2030,Z2030⟩,⟨(R u121 Z3037 121),(R Z7685 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4559 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1325,(R Z5562 u120 120),Z1325,Z1325⟩,⟨(R Z2264 u48 48),(R Z6883 u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3353,(R (R Z7838 u46 46) u110 110),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z574 68),(R Z4790 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5730,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2665,(R Z7128 u30 30),Z2665,Z2665⟩,Z3596⟩,⟨⟨Z890,(R Z5084 u120 120),Z890,Z890⟩,⟨(R u68 Z1857 68),Z5868,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2818 53),(R Z7447 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4298 u120 120),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u23 Z1131 23),(R Z5381 u106 106),(R u23 Z1131 23),(R u23 Z1131 23)⟩,⟨(R u112 Z2071 112),(R (R Z6694 u46 46) u110 110),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7723 u46 46) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4618,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1374 91),Z5657,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2412,Z6976,Z2412,Z2412⟩,Z3424⟩,⟨⟨(R Z620 u15 15),(R Z4825 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1694 65),(R Z5759 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2717 u120 120) u124 124),(R (R Z7184 u46 46) u110 110),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3672⟩,⟨⟨(R Z941 u27 27),Z5132,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1907 117),(R (R Z6154 u46 46) u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2885 u64 64),(R (R (R Z7485 u46 46) u64 64) u110 110),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),Z5163,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1969,Z6379,Z1969,Z1969⟩,⟨(R u121 Z2940 121),Z7634,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z250,Z4418,Z250,Z250⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),Z5526,(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨(R Z2162 u46 46),(R (R Z6775 u46 46) u110 110),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3209 u110 110),(R Z7779 u111 111),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4703,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1469 u30 30),Z5685,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7038,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3495⟩,⟨⟨(R u79 Z739 79),(R (R (R Z4864 u78 78) u106 106) u120 120),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1782,Z5795,Z1782,Z1782⟩,⟨(R u117 Z2745 117),(R Z7342 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4019 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),Z5328,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2003,(R Z6494 u30 30),Z2003,Z2003⟩,⟨(R u57 Z2956 57),Z7658,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4515 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5546 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2230,(R (R Z6852 u46 46) u110 110),Z2230,Z2230⟩,⟨Z3318,(R (R Z7813 u46 46) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R (R Z4758 u78 78) u106 106),(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1535,(R (R Z5713 u106 106) u120 120),Z1535,Z1535⟩,⟨Z2618,Z7110,Z2618,Z2618⟩,Z3559⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4893 u78 78),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u4 Z1825 4),Z5830,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2784 117),Z7425,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4166,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1116,Z5364,Z1116,Z1116⟩,⟨Z2046,Z6634,Z2046,Z2046⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7691 u30 30),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4571 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1331,(R Z5573 u120 120),Z1331,Z1331⟩,⟨Z2295,Z6904,Z2295,Z2295⟩,⟨Z3372,(R (R Z7844 u46 46) u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4795 u78 78) u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1611 32),Z5741,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u60 Z2671 60),Z7139,(R u60 Z2671 60),(R u60 Z2671 60)⟩,Z3616⟩,⟨⟨Z895,(R Z5105 u106 106),Z895,Z895⟩,⟨(R u68 Z1863 68),Z5983,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 (R u23 Z2822 23) 53),Z7454,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4311,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u23 Z1143 23),Z5389,(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨(R u57 Z2089 57),(R (R Z6706 u64 64) u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7731 u64 64) u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4631,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1384 91),Z5662,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2424 u15 15) u48 48),(R Z6981 u64 64),(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,Z3430⟩,⟨⟨(R u79 Z639 79),(R Z4843 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1706,(R (R Z5764 u106 106) u120 120),Z1706,Z1706⟩,⟨(R u53 Z2724 53),Z7229,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3686⟩,⟨⟨(R Z966 u87 87),Z5139,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1914 117),Z6206,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2918 57),(R (R Z7508 u46 46) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z980 4),Z5147,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1928,(R (R Z6278 u46 46) u110 110),Z1928,Z1928⟩,⟨(R u57 Z2927 57),(R Z7538 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4380,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u23 Z1153 23),(R Z5404 u120 120),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u121 Z2126 121),Z6722,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z7744 u30 30) u46 46) u110 110),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z440,Z4673,Z440,Z440⟩,⟨(R u91 Z1392 91),(R (R Z5668 u106 106) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 Z2499 112),(R Z7008 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3454⟩,⟨⟨Z654,(R Z4850 u78 78),Z654,Z654⟩,⟨Z1741,(R Z5777 u106 106),Z1741,Z1741⟩,⟨(R u53 Z2731 53),(R Z7250 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3979 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),Z5170,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1975 u110 110),Z6402,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2945 121),(R Z7642 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z270,Z4491,Z270,Z270⟩,⟨Z1235,(R Z5532 u106 106),Z1235,Z1235⟩,⟨Z2198,(R (R Z6814 u46 46) u110 110),Z2198,Z2198⟩,⟨(R Z3235 u64 64),(R (R Z7795 u64 64) u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4718 u120 120),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1475,Z5697,Z1475,Z1475⟩,⟨Z2576,(R (R Z7064 u46 46) u110 110),Z2576,Z2576⟩,Z3528⟩,⟨⟨(R u79 Z752 79),(R Z4871 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1799,(R Z5807 u120 120),Z1799,Z1799⟩,⟨Z2753,(R Z7369 u64 64),Z2753,Z2753⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4032 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1098 u30 30),Z5334,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2016,(R (R (R Z6554 u30 30) u46 46) u110 110),Z2016,Z2016⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7672 u64 64),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u4 Z347 4),Z4545,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1290,Z5553,Z1290,Z1290⟩,⟨Z2239,(R (R Z6870 u46 46) u110 110),Z2239,Z2239⟩,⟨Z3333,(R (R (R Z7827 u46 46) u110 110) u111 111),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4764 u78 78) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5720,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2645,(R Z7118 u30 30),Z2645,Z2645⟩,Z3568⟩,⟨⟨(R u65 Z849 65),(R (R Z4900 u78 78) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1836 4),Z5855,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2789 117),(R Z7433 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4182,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1122,Z5372,Z1122,Z1122⟩,⟨(R Z2055 u48 48),(R (R Z6658 u46 46) u110 110),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7702 u111 111),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4586 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1338,Z5580,Z1338,Z1338⟩,⟨(R Z2320 u46 46),Z6940,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3385,(R (R (R (R Z7850 u46 46) u64 64) u110 110) u111 111),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4816 u78 78) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5748 u120 120),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u60 Z2681 60),(R Z7162 u64 64),(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3632⟩,⟨⟨Z908,(R Z5111 u120 120),Z908,Z908⟩,⟨(R u53 Z1879 53),(R Z6090 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2865,(R (R Z7464 u46 46) u110 110),Z2865,Z2865⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R (R Z5153 u106 106) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1949 u46 46),Z6322,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2932 121),Z7576,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z228,Z4400,Z228,Z228⟩,⟨(R u32 (R u23 Z1184 23) 32),(R Z5413 u120 120),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z2140,(R Z6728 u111 111),Z2140,Z2140⟩,⟨Z3197,(R (R Z7760 u30 30) u111 111),Z3197,Z3197⟩⟩,⟨⟨Z453,Z4689,Z453,Z453⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5674,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R (R Z7018 u46 46) u110 110),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,Z3470⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4855 u78 78) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1761,(R Z5782 u106 106),Z1761,Z1761⟩,⟨(R u117 Z2737 117),(R (R Z7268 u46 46) u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4006 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),Z5181,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1979,Z6469,Z1979,Z1979⟩,⟨(R u60 (R u57 Z2949 57) 60),(R (R (R Z7648 u30 30) u46 46) u110 110),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4498 u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1254 57),Z5537,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2212,Z6827,Z2212,Z2212⟩,⟨(R Z3258 u111 111),(R (R Z7804 u46 46) u110 110),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z523,Z4730,Z523,Z523⟩,⟨Z1487,(R Z5703 u120 120),Z1487,Z1487⟩,⟨Z2602,(R (R Z7078 u46 46) u110 110),Z2602,Z2602⟩,Z3534⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4877 u78 78),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1808,(R Z5813 u120 120),Z1808,Z1808⟩,⟨(R u53 Z2757 53),(R (R (R Z7392 u46 46) u110 110) u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3753⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4044 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1102 u30 30),Z5339,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2027 u111 111),(R Z6590 u111 111),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z3011 57),(R (R (R Z7682 u46 46) u110 110) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4549,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1311 u30 30),Z5558,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u60 Z2245 60),(R (R (R Z6878 u46 46) u110 110) u111 111),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3341,Z7835,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z563 4),(R Z4787 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1557 32),Z5726,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2660,(R Z7125 u111 111),Z2660,Z2660⟩,Z3593⟩,⟨⟨Z882,Z5079,Z882,Z882⟩,⟨(R u68 Z1851 68),Z5862,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2809 53),Z7442,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3792⟩⟩,⟨⟨⟨Z175,(R Z4274 u106 106),Z175,Z175⟩,⟨Z1126,(R Z5377 u106 106),Z1126,Z1126⟩,⟨(R u112 Z2061 112),(R Z6678 u111 111),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7711 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4608 u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u91 Z1370 91),(R Z5653 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z6967 u46 46) u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3413⟩,⟨⟨Z606,(R Z4821 u78 78),Z606,Z606⟩,⟨Z1680,(R Z5755 u106 106),Z1680,Z1680⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z7168 u46 46) u110 110),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3645⟩,⟨⟨Z915,(R Z5128 u106 106),Z915,Z915⟩,⟨(R u117 Z1900 117),Z6142,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2882,Z7477,Z2882,Z2882⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),Z5159,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,Z6342,Z1962,Z1962⟩,⟨(R u121 Z2936 121),(R Z7604 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z244,(R Z4408 u120 120),Z244,Z244⟩,⟨(R u32 Z1197 32),(R Z5522 u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2159 u46 46),(R (R Z6744 u46 46) u110 110),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3206,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3206,Z3206⟩⟩,⟨⟨Z464,(R Z4693 u120 120),Z464,Z464⟩,⟨(R (R Z1446 u96 96) u124 124),Z5679,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z7031 u46 46) u110 110) u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3488⟩,⟨⟨(R u79 Z734 79),(R (R Z4860 u78 78) u106 106),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1765,Z5791,Z1765,Z1765⟩,⟨(R u117 Z2741 117),(R Z7292 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4016 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),(R Z5188 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1985,Z6486,Z1985,Z1985⟩,⟨(R u57 Z2953 57),Z7653,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z322 79),Z4511,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 Z1270 121),(R Z5542 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,(R Z6839 u30 30),Z2217,Z2217⟩,⟨(R u112 Z3293 112),Z7810,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4754 u78 78),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1499,(R Z5709 u106 106),Z1499,Z1499⟩,⟨Z2609,(R (R Z7103 u46 46) u110 110),Z2609,Z2609⟩,Z3540⟩,⟨⟨(R u32 Z772 32),(R Z4889 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1816,Z5826,Z1816,Z1816⟩,⟨(R u53 Z2761 53),(R (R Z7419 u46 46) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4134,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1110,(R Z5359 u120 120),Z1110,Z1110⟩,⟨Z2033,(R Z6618 u111 111),Z2033,Z2033⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7686 u64 64) u111 111),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4566 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1326,Z5564,Z1326,Z1326⟩,⟨(R u112 Z2273 112),Z6889,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3355,(R (R (R Z7839 u46 46) u64 64) u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z577 68),(R Z4791 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1592 91),Z5731,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2666,(R (R (R Z7133 u30 30) u46 46) u110 110),Z2666,Z2666⟩,Z3613⟩,⟨⟨Z891,Z5087,Z891,Z891⟩,⟨(R u68 Z1859 68),(R Z5871 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R (R (R Z7449 u30 30) u46 46) u110 110),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4306,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u23 Z1134 23),Z5382,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R Z2079 u120 120),(R (R (R Z6698 u46 46) u64 64) u110 110),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7726 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4619,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1375 91),Z5658,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2413,(R (R Z6978 u46 46) u110 110),Z2413,Z2413⟩,Z3425⟩,⟨⟨(R Z621 u15 15),(R (R Z4839 u78 78) u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1698 65),(R Z5760 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2718 u120 120) u124 124),Z7191,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3675⟩,⟨⟨(R u91 Z945 91),(R Z5134 u120 120),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u117 Z1909 117),(R Z6158 u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2914 57),(R (R Z7487 u64 64) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),Z5164,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1971 u110 110),(R (R Z6386 u46 46) u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2941 121),Z7637,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z251,Z4420,Z251,Z251⟩,⟨(R (R Z1231 u87 87) u120 120),Z5527,(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2189,Z6780,Z2189,Z2189⟩,⟨Z3211,(R (R Z7783 u46 46) u110 110),Z3211,Z3211⟩⟩,⟨⟨(R Z490 u106 106),Z4704,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1470 u30 30),Z5686,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7042,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3498⟩,⟨⟨(R u79 Z742 79),(R (R Z4866 u78 78) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1787,Z5802,Z1787,Z1787⟩,⟨(R u117 Z2747 117),(R (R Z7349 u46 46) u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4020 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),Z5329,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2007,(R (R Z6518 u46 46) u110 110),Z2007,Z2007⟩,⟨(R u121 Z2977 121),(R Z7659 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4520,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5547 u106 106) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2235,(R Z6853 u111 111),Z2235,Z2235⟩,⟨Z3319,(R (R (R Z7814 u46 46) u64 64) u110 110),Z3319,Z3319⟩⟩,⟨⟨Z546,(R Z4759 u78 78),Z546,Z546⟩,⟨Z1544,(R Z5715 u106 106),Z1544,Z1544⟩,⟨Z2623,Z7112,Z2623,Z2623⟩,Z3560⟩,⟨⟨(R u1 Z814 1),(R (R Z4894 u78 78) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),Z5831,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2785 117),Z7428,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4168,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1117,Z5365,Z1117,Z1117⟩,⟨(R Z2051 u48 48),(R (R Z6638 u46 46) u110 110),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u60 Z3060 60),(R (R (R Z7693 u30 30) u46 46) u110 110),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4574 u106 106) u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1332,Z5575,Z1332,Z1332⟩,⟨Z2310,(R Z6916 u64 64),Z2310,Z2310⟩,⟨Z3373,(R (R (R Z7845 u46 46) u64 64) u110 110),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z586 68),(R Z4797 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1612 32),Z5742,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2672,(R (R Z7141 u46 46) u110 110),Z2672,Z2672⟩,Z3617⟩,⟨⟨Z897,Z5106,Z897,Z897⟩,⟨(R u68 Z1864 68),(R (R Z6014 u46 46) u110 110),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2843 117),Z7455,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4312,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u23 Z1146 23),Z5392,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R u57 Z2095 57),(R Z6710 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7732 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4635 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1388 91),(R Z5663 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z6991 u64 64),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3441⟩,⟨⟨(R u79 Z640 79),(R (R Z4845 u78 78) u120 120),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1712,(R Z5766 u106 106),Z1712,Z1712⟩,⟨(R u53 Z2725 53),(R (R Z7234 u46 46) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3689⟩,⟨⟨Z970,Z5140,Z970,Z970⟩,⟨(R u117 Z1917 117),Z6214,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2920 57),Z7510,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R Z5149 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1937,(R Z6290 u64 64),Z1937,Z1937⟩,⟨(R u57 Z2928 57),(R Z7566 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4384 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u23 Z1154 23),Z5407,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u121 Z2128 121),Z6724,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7749 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z447,Z4674,Z447,Z447⟩,⟨(R u91 Z1393 91),(R Z5670 u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 Z2500 112),Z7009,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3456⟩,⟨⟨Z657,(R Z4851 u78 78),Z657,Z657⟩,⟨Z1744,(R Z5778 u106 106),Z1744,Z1744⟩,⟨(R u53 Z2732 53),(R Z7252 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3988 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5171,Z1023,Z1023⟩,⟨(R Z1976 u110 110),Z6430,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2946,(R Z7643 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R Z275 u78 78),Z4493,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1242 57),Z5533,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2199,(R Z6819 u30 30),Z2199,Z2199⟩,⟨Z3237,Z7797,Z3237,Z3237⟩⟩,⟨⟨(R Z515 u15 15),(R Z4719 u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1476,(R Z5698 u120 120),Z1476,Z1476⟩,⟨Z2581,Z7068,Z2581,Z2581⟩,Z3530⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z4872 u78 78) u120 120),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1802,Z5809,Z1802,Z1802⟩,⟨(R u53 Z2754 53),(R (R Z7384 u46 46) u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4034 u78 78) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1099,Z5335,Z1099,Z1099⟩,⟨Z2022,(R (R Z6565 u30 30) u64 64),Z2022,Z2022⟩,⟨(R u60 (R u57 Z3001 57) 60),(R (R Z7674 u46 46) u110 110),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u4 Z351 4),Z4546,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1291,Z5554,Z1291,Z1291⟩,⟨(R Z2240 u111 111),(R Z6873 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3335,(R (R (R Z7829 u46 46) u64 64) u110 110),Z3335,Z3335⟩⟩,⟨⟨(R u4 Z557 4),(R Z4766 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5721 u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2646,Z7119,Z2646,Z2646⟩,Z3570⟩,⟨⟨Z859,(R Z4903 u78 78),Z859,Z859⟩,⟨(R u4 Z1837 4),Z5856,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2806,Z7438,Z2806,Z2806⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4186,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1123,(R Z5373 u106 106),Z1123,Z1123⟩,⟨(R Z2056 u48 48),(R Z6662 u111 111),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7703,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4601,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1339,(R Z5582 u120 120),Z1339,Z1339⟩,⟨Z2321,(R (R Z6942 u46 46) u110 110),Z2321,Z2321⟩,⟨Z3386,(R (R (R Z7851 u46 46) u64 64) u110 110),Z3386,Z3386⟩⟩,⟨⟨Z595,(R Z4817 u78 78),Z595,Z595⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5749 u120 120),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u60 Z2683 60),(R (R Z7163 u46 46) u110 110),(R u60 Z2683 60),(R u60 Z2683 60)⟩,Z3633⟩,⟨⟨Z911,Z5113,Z911,Z911⟩,⟨(R u53 Z1885 53),Z6118,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2878,Z7466,Z2878,Z2878⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R Z5155 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1951,Z6326,Z1951,Z1951⟩,⟨(R u121 Z2933 121),(R Z7577 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z236,Z4402,Z236,Z236⟩,⟨(R u23 Z1186 23),(R Z5414 u120 120),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2145,Z6734,Z2145,Z2145⟩,⟨Z3199,(R (R (R (R Z7763 u30 30) u46 46) u110 110) u111 111),Z3199,Z3199⟩⟩,⟨⟨Z459,Z4690,Z459,Z459⟩,⟨(R u60 (R u32 Z1413 32) 60),Z5675,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u112 (R (R Z2504 u110 110) u111 111) 112),(R Z7021 u64 64),(R u112 (R (R Z2504 u110 110) u111 111) 112),(R u112 (R (R Z2504 u110 110) u111 111) 112)⟩,Z3471⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4857 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1762 u106 106),(R (R Z5784 u106 106) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2738 117),(R Z7282 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4008 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 (R u23 Z1036 23) 53),Z5182,(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z1981,Z6474,Z1981,Z1981⟩,⟨(R u60 (R u57 Z2950 57) 60),(R (R Z7649 u30 30) u111 111),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z281,Z4506,Z281,Z281⟩,⟨(R Z1256 u27 27),(R Z5538 u120 120),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2213,(R Z6828 u64 64),Z2213,Z2213⟩,⟨Z3259,(R Z7805 u111 111),Z3259,Z3259⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4731,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨Z1495,(R Z5704 u120 120),Z1495,Z1495⟩,⟨Z2606,Z7087,Z2606,Z2606⟩,Z3536⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4879 u78 78) u120 120),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1813,Z5816,Z1813,Z1813⟩,⟨(R u53 Z2758 53),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4046 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1104,(R Z5353 u106 106),Z1104,Z1104⟩,⟨(R Z2028 u111 111),(R Z6598 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z3013 57),(R (R Z7683 u46 46) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4551,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1313 u30 30),Z5560,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u60 Z2250 60),(R (R Z6879 u46 46) u110 110),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3351,(R Z7836 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z564 4),(R Z4788 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u23 Z1562 23) 32),Z5727,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨Z2661,Z7126,Z2661,Z2661⟩,Z3594⟩,⟨⟨Z885,Z5080,Z885,Z885⟩,⟨(R u68 Z1853 68),(R Z5864 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z7443 u64 64),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4290,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1127,(R (R Z5378 u106 106) u120 120),Z1127,Z1127⟩,⟨(R u112 Z2065 112),Z6682,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7719 u46 46) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4616,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1372 91),Z5654,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2346 u110 110),(R Z6970 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3417⟩,⟨⟨Z607,(R (R Z4822 u78 78) u120 120),Z607,Z607⟩,⟨(R u65 Z1689 65),(R Z5756 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2714 u120 120) u124 124),(R (R (R Z7169 u46 46) u64 64) u110 110),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3651⟩,⟨⟨Z917,Z5129,Z917,Z917⟩,⟨(R u117 Z1903 117),Z6146,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2883 u64 64),(R (R (R Z7483 u46 46) u110 110) u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),Z5160,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,(R Z6346 u64 64),Z1963,Z1963⟩,⟨(R u121 Z2937 121),(R Z7615 u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z248,Z4414,Z248,Z248⟩,⟨(R u32 Z1202 32),Z5523,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2160,Z6746,Z2160,Z2160⟩,⟨(R Z3207 u110 110),(R (R Z7772 u46 46) u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z466,(R Z4694 u120 120),Z466,Z466⟩,⟨Z1447,Z5682,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3489⟩,⟨⟨(R u79 Z736 79),(R (R Z4862 u78 78) u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1773,(R Z5792 u120 120),Z1773,Z1773⟩,⟨(R u117 Z2742 117),(R (R Z7303 u46 46) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4017 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5189 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1986,(R Z6489 u64 64),Z1986,Z1986⟩,⟨(R u57 Z2954 57),(R (R Z7656 u46 46) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4513 u106 106),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u121 Z1271 121),(R Z5543 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,(R (R (R Z6844 u30 30) u46 46) u110 110),Z2223,Z2223⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7811 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4756 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1531,(R Z5711 u106 106),Z1531,Z1531⟩,⟨Z2610,(R Z7108 u30 30),Z2610,Z2610⟩,Z3543⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R (R Z4890 u78 78) u120 120),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1817,Z5827,Z1817,Z1817⟩,⟨(R u53 Z2762 53),Z7423,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4150 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1113,Z5362,Z1113,Z1113⟩,⟨Z2034,(R Z6628 u64 64),Z2034,Z2034⟩,⟨(R u121 Z3039 121),(R Z7687 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4568 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1327,Z5565,Z1327,Z1327⟩,⟨(R u112 Z2275 112),Z6892,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3357,(R (R Z7841 u64 64) u111 111),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z580 68),(R Z4793 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u79 Z1595 79),Z5738,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2667,(R (R Z7136 u30 30) u64 64),Z2667,Z2667⟩,Z3614⟩,⟨⟨Z892,Z5103,Z892,Z892⟩,⟨(R u68 Z1860 68),Z5981,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2820 53),(R Z7451 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z192 1),Z4309,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u23 Z1135 23),(R Z5386 u120 120),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2083,(R (R (R Z6700 u46 46) u64 64) u110 110),Z2083,Z2083⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7727 u46 46) u110 110) u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4626,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1377 91),(R Z5659 u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2415,(R Z6979 u111 111),Z2415,Z2415⟩,Z3427⟩,⟨⟨(R u79 Z637 79),(R Z4840 u78 78),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u65 Z1700 65),(R Z5762 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2721 53),Z7197,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3677⟩,⟨⟨(R u91 Z952 91),Z5137,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 Z1911 117),Z6162,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2916 57),Z7501,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),Z5166,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1972 u110 110),(R Z6390 u111 111),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2942 121),Z7638,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z257,(R Z4474 u106 106),Z257,Z257⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R Z5528 u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z2194,Z6781,Z2194,Z2194⟩,⟨(R Z3232 u64 64),(R (R Z7787 u46 46) u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4705,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1471 u30 30),Z5693,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7048,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3501⟩,⟨⟨(R u79 Z743 79),(R (R Z4867 u78 78) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1788,(R Z5803 u120 120),Z1788,Z1788⟩,⟨(R u117 Z2748 117),(R Z7352 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4026 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1070 u87 87),(R Z5330 u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2009,Z6526,Z2009,Z2009⟩,⟨(R u121 Z2979 121),(R (R Z7663 u46 46) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4533,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R Z5549 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2236 u111 111),Z6854,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3321,(R Z7817 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z548 4),(R Z4760 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5716 u106 106),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2634,(R (R Z7114 u46 46) u110 110),Z2634,Z2634⟩,Z3563⟩,⟨⟨(R u1 Z825 1),(R Z4896 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1831 4),(R Z5833 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2786 117),Z7429,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4169,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1118,Z5367,Z1118,Z1118⟩,⟨(R Z2052 u48 48),(R Z6642 u111 111),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u60 Z3061 60),(R Z7695 u30 30),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4576 u106 106) u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1335,Z5576,Z1335,Z1335⟩,⟨(R Z2316 u46 46),(R (R Z6928 u46 46) u110 110),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3376,(R (R Z7847 u64 64) u111 111),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z587 68),(R Z4798 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1614 32),(R Z5743 u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u60 Z2677 60),(R Z7144 u64 64),(R u60 Z2677 60),(R u60 Z2677 60)⟩,Z3619⟩,⟨⟨Z899,Z5107,Z899,Z899⟩,⟨Z1871,(R Z6026 u64 64),Z1871,Z1871⟩,⟨(R u117 Z2844 117),(R (R Z7457 u46 46) u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4373,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u23 Z1150 23),(R Z5393 u120 120),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u121 Z2121 121),(R Z6712 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3158,(R Z7734 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z430 65),Z4645,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1389 91),(R Z5664 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2426 u15 15) u48 48),Z7001,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3446⟩,⟨⟨(R u79 Z641 79),(R Z4847 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1720,(R Z5767 u106 106),Z1720,Z1720⟩,⟨(R u53 Z2726 53),(R Z7237 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3690⟩,⟨⟨(R u4 Z973 4),Z5142,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1919,(R (R Z6218 u46 46) u110 110),Z1919,Z1919⟩,⟨(R u57 Z2921 57),(R Z7511 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3875,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z984 4),(R Z5151 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1945 u46 46),Z6298,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2929 57),Z7567,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4388,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u23 Z1155 23),Z5410,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z2131 u106 106),Z6725,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7751 u30 30) u111 111),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z450,(R Z4678 u120 120),Z450,Z450⟩,⟨Z1394,(R Z5671 u106 106),Z1394,Z1394⟩,⟨(R u112 (R (R Z2501 u110 110) u111 111) 112),Z7010,(R u112 (R (R Z2501 u110 110) u111 111) 112),(R u112 (R (R Z2501 u110 110) u111 111) 112)⟩,Z3458⟩,⟨⟨Z663,(R Z4853 u78 78),Z663,Z663⟩,⟨Z1750,(R (R Z5779 u106 106) u120 120),Z1750,Z1750⟩,⟨(R u53 Z2735 53),(R (R (R Z7253 u30 30) u46 46) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3996 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z5178,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨Z1977,(R (R Z6434 u46 46) u110 110),Z1977,Z1977⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7645 u30 30),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R Z276 u78 78),Z4494,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1244 57),Z5534,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,Z6823,Z2207,Z2207⟩,⟨Z3244,(R Z7800 u111 111),Z3244,Z3244⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4720 u120 120),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1479,Z5700,Z1479,Z1479⟩,⟨Z2582,Z7071,Z2582,Z2582⟩,Z3531⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4874 u78 78),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1803,Z5810,Z1803,Z1803⟩,⟨(R u53 Z2755 53),(R Z7387 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4036 u78 78) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1100 u30 30),(R Z5336 u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2024 u111 111),(R (R Z6566 u30 30) u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z7677 u64 64),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u4 Z352 4),Z4547,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1302,(R Z5555 u120 120),Z1302,Z1302⟩,⟨(R Z2241 u111 111),(R (R Z6874 u46 46) u110 110),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3337,(R (R Z7831 u64 64) u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z560 4),(R Z4767 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1553,Z5723,Z1553,Z1553⟩,⟨Z2649,Z7123,Z2649,Z2649⟩,Z3589⟩,⟨⟨Z864,Z5074,Z864,Z864⟩,⟨(R u4 Z1838 4),(R Z5858 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2807 53),Z7439,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4188,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1124,(R Z5374 u106 106),Z1124,Z1124⟩,⟨(R u112 Z2058 112),Z6666,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7704 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4605 u120 120),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1340,(R Z5583 u120 120),Z1340,Z1340⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6945 u64 64),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3390,(R (R Z7852 u64 64) u111 111),Z3390,Z3390⟩⟩,⟨⟨Z599,(R Z4818 u78 78),Z599,Z599⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5752,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u60 Z2684 60),(R Z7164 u111 111),(R u60 Z2684 60),(R u60 Z2684 60)⟩,Z3635⟩,⟨⟨Z913,Z5114,Z913,Z913⟩,⟨(R u53 Z1888 53),Z6122,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2880 u64 64),(R (R Z7470 u46 46) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R Z5156 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1954,(R (R Z6334 u46 46) u110 110),Z1954,Z1954⟩,⟨(R u121 Z2934 121),Z7586,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z238,Z4404,Z238,Z238⟩,⟨(R u32 (R u23 Z1190 23) 32),Z5417,(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z2151,(R Z6738 u30 30),Z2151,Z2151⟩,⟨Z3202,(R (R (R Z7764 u30 30) u46 46) u110 110),Z3202,Z3202⟩⟩,⟨⟨Z461,Z4691,Z461,Z461⟩,⟨(R u91 Z1422 91),(R Z5676 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R (R Z7023 u46 46) u110 110),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,Z3472⟩,⟨⟨(R u79 Z732 79),(R Z4858 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1763 u106 106),(R (R Z5785 u106 106) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2739 117),(R (R Z7288 u46 46) u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3715⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4012 u78 78) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z5183 u120 120),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1982,(R (R Z6477 u46 46) u110 110),Z1982,Z1982⟩,⟨(R u57 Z2951 57),(R Z7650 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4509,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5540,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2214,(R (R Z6835 u46 46) u110 110),Z2214,Z2214⟩,⟨(R Z3260 u111 111),Z7806,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u79 Z526 79),Z4732,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1496,Z5707,Z1496,Z1496⟩,⟨Z2607,Z7095,Z2607,Z2607⟩,Z3538⟩,⟨⟨Z758,(R Z4881 u78 78),Z758,Z758⟩,⟨Z1814,Z5823,Z1814,Z1814⟩,⟨(R u53 Z2759 53),(R Z7397 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4047 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1105,Z5354,Z1105,Z1105⟩,⟨(R Z2029 u111 111),Z6602,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z3036 121),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4557 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1314 u30 30),Z5561,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u60 Z2256 60),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3352,(R (R (R Z7837 u46 46) u110 110) u111 111),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4789 u78 78) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u23 Z1568 23),(R Z5728 u120 120),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2663,(R Z7127 u64 64),Z2663,Z2663⟩,Z3595⟩,⟨⟨Z888,Z5082,Z888,Z888⟩,⟨(R u68 Z1854 68),(R Z5865 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2817 53),(R Z7444 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4293,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1128,(R Z5380 u106 106),Z1128,Z1128⟩,⟨(R u112 Z2067 112),(R (R (R Z6690 u46 46) u110 110) u111 111),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7722 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z410,Z4617,Z410,Z410⟩,⟨(R u91 Z1373 91),Z5655,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2347 u111 111),(R Z6972 u30 30),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3422⟩,⟨⟨Z609,(R Z4824 u78 78),Z609,Z609⟩,⟨(R u65 Z1692 65),(R (R Z5757 u106 106) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2716 u124 124),(R Z7172 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3671⟩,⟨⟨(R u23 Z924 23),Z5130,(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u117 Z1905 117),Z6150,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2884 u64 64),(R (R Z7484 u46 46) u110 110),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R Z5161 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1966,Z6377,Z1966,Z1966⟩,⟨(R u121 Z2938 121),(R Z7633 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z249,Z4416,Z249,Z249⟩,⟨(R (R Z1229 u87 87) u96 96),Z5524,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z2161 u46 46),(R (R Z6760 u46 46) u110 110),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3208 u110 110),(R Z7773 u111 111),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z487 u78 78),Z4701,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1458,(R Z5683 u120 120),Z1458,Z1458⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7035 u64 64) u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3491⟩,⟨⟨(R u79 Z737 79),(R (R Z4863 u78 78) u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1776,Z5794,Z1776,Z1776⟩,⟨(R u117 Z2744 117),(R (R Z7339 u46 46) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4018 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),Z5192,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1995,(R Z6490 u64 64),Z1995,Z1995⟩,⟨(R u57 Z2955 57),(R Z7657 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4514 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5545 u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2224,(R (R Z6847 u30 30) u64 64),Z2224,Z2224⟩,⟨Z3317,(R (R (R Z7812 u46 46) u110 110) u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u91 Z535 91),(R Z4757 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1533,(R Z5712 u106 106),Z1533,Z1533⟩,⟨Z2611,Z7109,Z2611,Z2611⟩,Z3557⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z4892 u78 78),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1818,(R Z5828 u120 120),Z1818,Z1818⟩,⟨(R u53 Z2763 53),(R Z7424 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4158,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1114,(R Z5363 u106 106),Z1114,Z1114⟩,⟨Z2042,Z6630,Z2042,Z2042⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7688 u30 30),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4569 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1330,Z5572,Z1330,Z1330⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z6897 u46 46) u110 110),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3359,(R (R (R Z7843 u46 46) u110 110) u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z581 68),(R Z4794 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5739 u120 120),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R u60 Z2668 60),Z7138,(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3615⟩,⟨⟨Z894,Z5104,Z894,Z894⟩,⟨(R u68 Z1862 68),Z5982,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 (R u23 Z2821 23) 53),(R (R Z7452 u30 30) u64 64),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4310,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u23 Z1137 23),Z5388,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R u57 Z2086 57),(R Z6702 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7729 u46 46) u64 64) u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4629,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1378 91),Z5661,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2418,Z6980,Z2418,Z2418⟩,Z3428⟩,⟨⟨(R u79 Z638 79),(R Z4841 u78 78),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1703 65),(R Z5763 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2722 53),(R (R Z7211 u46 46) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3684⟩,⟨⟨(R u91 Z958 91),(R Z5138 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1913 117),(R Z6166 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2917 57),(R Z7502 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3954,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),Z5167,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1973,(R Z6398 u64 64),Z1973,Z1973⟩,⟨(R u121 Z2943 121),(R (R Z7639 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z258,(R Z4475 u106 106),Z258,Z258⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),Z5530,(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2195,Z6787,Z2195,Z2195⟩,⟨(R Z3233 u64 64),(R (R (R Z7791 u46 46) u110 110) u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4714 u120 120),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1472 u30 30),(R Z5694 u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2560,(R (R Z7049 u46 46) u110 110),Z2560,Z2560⟩,Z3503⟩,⟨⟨(R u79 Z745 79),(R Z4868 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1796,Z5805,Z1796,Z1796⟩,⟨(R u117 Z2751 117),(R (R (R Z7358 u30 30) u46 46) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4028 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,Z5331,Z1076,Z1076⟩,⟨Z2010,(R Z6530 u64 64),Z2010,Z2010⟩,⟨(R u121 Z2981 121),(R Z7666 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4538 u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),(R Z5550 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2237 u111 111),(R Z6855 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3323,(R (R Z7819 u46 46) u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z551 4),(R Z4762 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1548 u96 96),Z5717,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2635,Z7116,Z2635,Z2635⟩,Z3564⟩,⟨⟨(R u65 Z840 65),(R Z4897 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1833 4),(R Z5834 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2787 117),(R (R Z7430 u46 46) u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4170,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1119,(R Z5369 u120 120),Z1119,Z1119⟩,⟨Z2053,Z6646,Z2053,Z2053⟩,⟨(R u60 Z3062 60),(R (R Z7696 u30 30) u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z384,(R Z4582 u106 106),Z384,Z384⟩,⟨Z1336,(R Z5577 u120 120),Z1336,Z1336⟩,⟨(R Z2318 u46 46),Z6934,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3378,(R Z7848 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z589 68),(R Z4814 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1623 32),Z5745,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2678,(R (R Z7148 u46 46) u110 110),Z2678,Z2678⟩,Z3620⟩,⟨⟨Z903,Z5109,Z903,Z903⟩,⟨(R u53 Z1874 53),Z6077,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2846 117),(R Z7460 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4375,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u23 Z1151 23),Z5395,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u121 Z2123 121),Z6716,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7735 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4646,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1390 91),(R Z5666 u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 Z2497 112),Z7003,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3451⟩,⟨⟨(R Z650 u78 78),(R Z4848 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1729,(R Z5774 u106 106),Z1729,Z1729⟩,⟨(R u53 Z2728 53),(R (R Z7244 u46 46) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3691⟩,⟨⟨(R u4 Z976 4),(R Z5144 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1924,(R Z6222 u111 111),Z1924,Z1924⟩,⟨(R u57 Z2922 57),Z7520,(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30287 ok30287)
