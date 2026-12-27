import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s26473 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 927853678659469340) (lf 155659) (lf 155659)) (node (lf 126455045701766) (lf 139646433361974) (lf 126455045701766) (lf 126455045701766)) (node (lf 121509793800333) (lf 990876589946519566) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248886969) (lf 8560226107782356140102) (lf 17248886969) (lf 17248886969))) (node (node (lf 7453250302387237781643) (lf 927836086473244716) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914660876304) (lf 1135023662652325972) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311307530437) (lf 1153049057888632852) (lf 119311307530437) (lf 119311307530437)) (lf 3326221)) (node (node (lf 83418980840614172431630340) (lf 116561923440716) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816351084699) (lf 1022418280818081818) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556769360) (lf 122058408493092) (lf 193520556769360) (lf 193520556769360)) (lf 3440975)) (node (node (lf 34636696870927) (lf 837768492777685044) (lf 34636696870927) (lf 34636696870927)) (node (lf 98531217785703672605851654) (lf 1022431477910601798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056363) (lf 936852088934760504) (lf 2056363) (lf 2056363)) (lf 3506559))) (node (node (node (lf 1597587) (lf 116555749425180) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 9371909862027747311674) (lf 11879653541) (lf 11879653541)) (node (lf 131405666967751) (lf 7969849201842958352398) (lf 131405666967751) (lf 131405666967751)) (node (lf 1711436586065756268) (lf 127558248792168) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 9961593089371192508422) (lf 94564443177004) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482805) (lf 138546787516512) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788998) (lf 122058408378390) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3326231)) (node (node (lf 118207768879251) (lf 139651802185806) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341883) (lf 140752723410980) (lf 8523341883) (lf 8523341883)) (node (lf 1062977070778040484) (lf 7674674288259443916838) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3473755)) (node (node (lf 105014032031887) (lf 9298122882434240004148) (lf 105014032031887) (lf 105014032031887)) (node (lf 5436416071) (lf 17181728988) (lf 5436416071) (lf 5436416071)) (node (lf 16980484301) (lf 140752388030520) (lf 16980484301) (lf 16980484301)) (lf 17046741118))) (node (node (node (lf 1237127) (lf 10603986974) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 9298086866831360507980) (lf 1417261) (lf 1417261)) (node (lf 62127843434573) (lf 7231862348601457147924) (lf 62127843434573) (lf 62127843434573)) (lf 1720444884832075838)) (node (node (lf 5436219409) (lf 117659824472116) (lf 5436219409) (lf 5436219409)) (node (lf 828761849185206420) (lf 124809334849548) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332287348821) (lf 846773497304055834) (lf 53332287348821) (lf 53332287348821)) (lf 3391789)) (node (node (lf 1253527) (lf 786522) (lf 1253527) (lf 1253527)) (node (lf 21475295280) (lf 1044959919931719728) (lf 21475295280) (lf 21475295280)) (node (lf 62129454243941) (lf 122060555993126) (lf 62129454243941) (lf 62129454243941)) (lf 3424615)) (node (node (lf 11476967587) (lf 927853678659469366) (lf 11476967587) (lf 11476967587)) (node (lf 14564335817) (lf 990888684440387596) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510992464) (lf 120960776110168) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 94564442800156))) (node (node (node (lf 1646745) (lf 116559775957036) (lf 1646745) (lf 1646745)) (node (lf 130304007577741) (lf 1035941170838716494) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 122058408362004) (lf 6107603027) (lf 6107603027)) (lf 3260675)) (node (node (lf 10403094675) (lf 15435874358) (lf 10403094675) (lf 10403094675)) (node (lf 12416622761) (lf 140754333843470) (lf 12416622761) (lf 12416622761)) (node (lf 139103053717709) (lf 1153025968546758682) (lf 139103053717709) (lf 139103053717709)) (lf 3375425)) (node (node (lf 50031738740763) (lf 16912449648) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289283) (lf 138003206340696) (lf 117111747289283) (lf 117111747289283)) (node (lf 811083) (lf 7969849220534656024624) (lf 811083) (lf 811083)) (lf 3252619)) (node (node (lf 99517413531813) (lf 1035945568885194806) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388921869) (lf 990900779068473356) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 8560226103384309628990) (lf 1859763) (lf 1859763)) (lf 17046683676)))) (node (node (node (node (lf 548883) (lf 112157702848540) (lf 548883) (lf 548883)) (node (lf 3825541159) (lf 918836586081779770) (lf 3825541159) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 846773496498749454) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17181769912) (lf 122060556255302) (lf 17181769912) (lf 17181769912))) (node (node (lf 81000833945388945089052676) (lf 837764095133827116) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879645328) (lf 1144031961552732246) (lf 11879645328) (lf 11879645328)) (node (lf 117112149942421) (lf 7674593214670058078230) (lf 117112149942421) (lf 117112149942421)) (lf 3260687)) (node (node (lf 117110136316053) (lf 126457528238156) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224218816401005428890) (lf 1022435873004388378) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892579) (lf 1153030367264423972) (lf 1892579) (lf 1892579)) (lf 3424597)) (node (node (lf 10671579287) (lf 7600977391653600460852) (lf 10671579287) (lf 10671579287)) (node (lf 127007486189767) (lf 1044959921408114758) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389533805) (lf 1044938479991849016) (lf 8389533805) (lf 8389533805)) (lf 229383))) (node (node (node (lf 172037) (lf 126450683035676) (lf 172037) (lf 172037)) (node (lf 15637815465) (lf 1144016568389943354) (lf 15637815465) (lf 15637815465)) (node (lf 113813078204559) (lf 1153029266276384782) (lf 113813078204559) (lf 113813078204559)) (lf 141304224653533)) (node (node (lf 113810124955787) (lf 94565516967980) (lf 113810124955787) (lf 113810124955787)) (node (lf 103916265447603) (lf 1144052852273938544) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748119) (lf 990896381692985366) (lf 119311441748119) (lf 119311441748119)) (lf 3522845)) (node (node (lf 7895918115861830975622) (lf 125358553464916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638576148511) (lf 138001327112230) (lf 34638576148511) (lf 34638576148511)) (node (lf 57731273252903) (lf 855787294433984550) (lf 57731273252903) (lf 57731273252903)) (lf 3375457)) (node (node (lf 122608365592719) (lf 1144013269855060020) (lf 122608365592719) (lf 122608365592719)) (node (lf 5973286981) (lf 140753059471464) (lf 5973286981) (lf 5973286981)) (node (lf 7584211047) (lf 972881985733853246) (lf 7584211047) (lf 7584211047)) (lf 6040240135))) (node (node (node (lf 598057) (lf 954849988058726430) (lf 598057) (lf 598057)) (node (lf 11068532859376786292772) (lf 1144026463994593356) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 62128917192781) (lf 846767999343181844) (lf 62128917192781) (lf 62128917192781)) (lf 141304358756543)) (node (node (lf 14026940559) (lf 126455917625396) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930775) (lf 1022401787338113038) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691760790363645214744) (lf 846777895350632474) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3506485)) (node (node (lf 12416393365) (lf 16912449626) (lf 12416393365) (lf 12416393365)) (node (lf 13356277955) (lf 124807187726392) (lf 13356277955) (lf 13356277955)) (node (lf 15638257865) (lf 7010591507102250238000) (lf 15638257865) (lf 15638257865)) (lf 3457387)) (node (node (lf 12013887651) (lf 1135019264605519926) (lf 12013887651) (lf 12013887651)) (node (lf 5302231115) (lf 1153022669072302092) (lf 5302231115) (lf 5302231115)) (node (lf 958547) (lf 17181671612) (lf 958547) (lf 958547)) (lf 442396))) (node (node (node (lf 1006739467) (lf 125355869110316) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884109) (lf 1026933971449806926) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839151171) (lf 990896381558767636) (lf 5839151171) (lf 5839151171)) (lf 3547567)) (node (node (lf 12013723795) (lf 112162668904506) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 1022431474555158548) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16913244364) (lf 1153035864151556122) (lf 16913244364) (lf 16913244364)) (lf 3227973)) (node (node (lf 102815008776339) (lf 954862082686631988) (lf 102815008776339) (lf 102815008776339)) (node (lf 125907840344261) (lf 17181728956) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958125) (lf 7969876242132420296752) (lf 1958125) (lf 1958125)) (lf 3375485)) (node (node (lf 8412490009117514285188) (lf 126450683035702) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 121510062301387) (lf 1153040261258608652) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389566549) (lf 122060556189758) (lf 8389566549) (lf 8389566549)) (lf 98962489376796)))) (node (node (node (node (lf 1204357) (lf 113256140750876) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 927843785336537146) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898083468) (lf 1153018271159943182) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1024123) (lf 8560262142076933308496) (lf 1024123) (lf 1024123))) (node (node (lf 112711552868493) (lf 918828889500385324) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959857203) (lf 1144031961552912470) (lf 3959857203) (lf 3959857203)) (node (lf 121510330671253) (lf 990888685111476246) (lf 121510330671253) (lf 121510330671253)) (lf 3195157)) (node (node (lf 954862087049461892) (lf 116562057658446) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 139100906021037) (lf 1022413883442593828) (lf 139100906021037) (lf 139100906021037)) (node (lf 57731139018789) (lf 140752387866660) (lf 57731139018789) (lf 57731139018789)) (lf 3178841)) (node (node (lf 10671546511) (lf 9371864822732938641460) (lf 10671546511) (lf 10671546511)) (node (lf 127008023044291) (lf 1044959922079203408) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315693645) (lf 990896383974686776) (lf 7315693645) (lf 7315693645)) (lf 954857684640038917))) (node (node (node (lf 1220741) (lf 139646433230876) (lf 1220741) (lf 1220741)) (node (lf 3959791659) (lf 1026922977138868282) (lf 3959791659) (lf 3959791659)) (node (lf 8781650092566125297862) (lf 1153040261392826382) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1153060609606910172)) (node (node (lf 927828394321764486) (lf 9371981911925203976236) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 103915996995733) (lf 1022407284762116108) (lf 103915996995733) (lf 103915996995733)) (node (lf 118211661586583) (lf 990906277297782806) (lf 118211661586583) (lf 118211661586583)) (lf 3227941)) (node (node (lf 1253401) (lf 139652204838996) (lf 1253401) (lf 1253401)) (node (lf 12819316894) (lf 140752723427366) (lf 12819316894) (lf 12819316894)) (node (lf 131407277777063) (lf 140750106181670) (lf 131407277777063) (lf 131407277777063)) (lf 3490145)) (node (node (lf 1294488) (lf 918836583665713206) (lf 1294488) (lf 1294488)) (node (lf 7047159881) (lf 7231790286609372577804) (lf 7047159881) (lf 7047159881)) (node (lf 7449927759) (lf 140750240579646) (lf 7449927759) (lf 7449927759)) (lf 139646433181701))) (node (node (node (lf 1384583) (lf 954849989938020382) (lf 1384583) (lf 1384583)) (node (lf 97318390292621) (lf 1144026463994642508) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858317001) (lf 990888684977258516) (lf 114912858317001) (lf 114912858317001)) (lf 1153061709118423230)) (node (node (lf 1450129) (lf 12482723894) (lf 1450129) (lf 1450129)) (node (lf 93696104730988573316399126) (lf 124807187382286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384921) (lf 936852086921494554) (lf 14564384921) (lf 14564384921)) (lf 3309881)) (node (node (lf 14564139161) (lf 917600) (lf 14564139161) (lf 14564139161)) (node (lf 14161600707) (lf 124809335210040) (lf 14161600707) (lf 14161600707)) (node (lf 1049465172316979368) (lf 882808892869345328) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3441009)) (node (node (lf 55528894341157) (lf 1026933971449659446) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107521035) (lf 122058408296460) (lf 6107521035) (lf 6107521035)) (node (lf 974899) (lf 7674728344649111994430) (lf 974899) (lf 974899)) (lf 14227767324))) (node (node (node (lf 2885902347) (lf 7527082324569524437036) (lf 2885902347) (lf 2885902347)) (node (lf 8707709976289488486540) (lf 1144027563506401358) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 1153030366190682132) (lf 14295916691) (lf 14295916691)) (lf 3227913)) (node (node (lf 7748434236364146507923) (lf 12482986042) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124557991190806554) (lf 1022401787874983958) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202699579551) (lf 140752387784730) (lf 140202699579551) (lf 140202699579551)) (lf 3227975)) (node (node (lf 102265185853578) (lf 1026919677798301748) (lf 102265185853578) (lf 102265185853578)) (node (lf 8412670170696942895236) (lf 124809469476926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941675) (lf 1153030368069730352) (lf 1941675) (lf 1941675)) (lf 3473789)) (node (node (lf 10846928731713944436742) (lf 125351037239350) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 121509793849485) (lf 140752387670028) (lf 121509793849485) (lf 121509793849485)) (node (lf 7852433461) (lf 1153049060707205182) (lf 7852433461) (lf 7852433461)) (lf 117653515976732)))) (node (node (node (node (lf 1204363) (lf 1135020364117164060) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 954865383100809274) (lf 11342766245) (lf 11342766245)) (node (lf 12322920481182758551566) (lf 120958896685070) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2072827) (lf 140752388227152) (lf 2072827) (lf 2072827))) (node (node (lf 918828891648401540) (lf 954857685043019820) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148170899) (lf 138546787516506) (lf 12148170899) (lf 12148170899)) (node (lf 990909030104334484) (lf 1153022669743390742) (lf 990909030104334484) (lf 990909030104334484)) (lf 3211543)) (node (node (lf 47832447049751) (lf 125358150811726) (lf 47832447049751) (lf 47832447049751)) (node (lf 138551150198956) (lf 1022435873675477028) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076771388835266596) (lf 990888686185218086) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342681)) (node (node (lf 14966579343) (lf 954862083089530932) (lf 14966579343) (lf 14966579343)) (node (lf 8486466154191170060422) (lf 124809469689944) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315497005) (lf 1153035866164822072) (lf 7315497005) (lf 7315497005)) (lf 12483354682))) (node (node (node (lf 188423) (lf 94568603549726) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 7896134317226884448332) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092566125265038) (lf 1153049057485979662) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2089087)) (node (node (lf 3288473615) (lf 102266661453876) (lf 3288473615) (lf 3288473615)) (node (lf 101716973625493) (lf 1022424876948422668) (lf 101716973625493) (lf 101716973625493)) (node (lf 972895731106496662) (lf 140752387751958) (lf 972895731106496662) (lf 972895731106496662)) (lf 3227943)) (node (node (lf 3825410069) (lf 126458199326806) (lf 3825410069) (lf 3825410069)) (node (lf 175926021652528) (lf 1022424879364341808) (lf 175926021652528) (lf 175926021652528)) (node (lf 1071984270166999206) (lf 999903582021468198) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3424613)) (node (node (lf 1335331) (lf 102260621656118) (lf 1335331) (lf 1335331)) (node (lf 15638012103) (lf 846766899294666764) (lf 15638012103) (lf 15638012103)) (node (lf 17114718415) (lf 140750777450566) (lf 17114718415) (lf 17114718415)) (lf 94561624227868))) (node (node (node (lf 1253521) (lf 11543167020) (lf 1253521) (lf 1253521)) (node (lf 103915728511141) (lf 8412679181188222074958) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912791167120) (lf 1153022669609173012) (lf 114912791167120) (lf 114912791167120)) (lf 17249059068)) (node (node (lf 1543675923) (lf 14362001462) (lf 1543675923) (lf 1543675923)) (node (lf 3825655833) (lf 1022431474152505358) (lf 3825655833) (lf 3825655833)) (node (lf 1558312547387064394) (lf 140750106083354) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3473723)) (node (node (lf 32437539397651) (lf 139653278580836) (lf 32437539397651) (lf 32437539397651)) (node (lf 55531042086981) (lf 138001461510206) (lf 55531042086981) (lf 55531042086981)) (node (lf 892971) (lf 1044938479454978096) (lf 892971) (lf 892971)) (lf 3391859)) (node (node (lf 88255274414894044227608580) (lf 116554273030198) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13893198019) (lf 990896381021896716) (lf 13893198019) (lf 13893198019)) (node (lf 2056419) (lf 1153030369009254462) (lf 2056419) (lf 2056419)) (lf 15301640220))) (node (node (node (lf 13624254603) (lf 810742497369554988) (lf 13624254603) (lf 13624254603)) (node (lf 62125695672361) (lf 1144030862041104468) (lf 62125695672361) (lf 62125695672361)) (node (lf 48933972254741) (lf 122060555845652) (lf 48933972254741) (lf 48933972254741)) (lf 3178765)) (node (node (lf 46731190542357) (lf 12483166266) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399648939) (lf 1022424877619511318) (lf 103916399648939) (lf 103916399648939)) (node (lf 139652943691934) (lf 1153018272636338212) (lf 139652943691934) (lf 139652943691934)) (lf 3457357)) (node (node (lf 156132597465100) (lf 7527109350565335220276) (lf 156132597465100) (lf 156132597465100)) (node (lf 47834058006599) (lf 124809335308356) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958059) (lf 122060556075056) (lf 1958059) (lf 1958059)) (lf 3383707)) (node (node (lf 92370185240710) (lf 1135032458745249846) (lf 92370185240710) (lf 92370185240710)) (node (lf 130306960662733) (lf 1153002877996924942) (lf 130306960662733) (lf 130306960662733)) (node (lf 7986798679) (lf 8560262135479863541828) (lf 7986798679) (lf 7986798679)) (lf 7516635164))))) (node (node (node (node (node (lf 286731) (lf 112156629106716) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 1144052852273938486) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 1153006176531857422) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248755897) (lf 1153035867104346182) (lf 17248755897) (lf 17248755897))) (node (node (lf 1155085) (lf 94564442882092) (lf 1155085) (lf 1155085)) (node (lf 97318323159184) (lf 1144030862041284692) (lf 97318323159184) (lf 97318323159184)) (node (lf 119311307530389) (lf 1153006177068728342) (lf 119311307530389) (lf 119311307530389)) (lf 3162383)) (node (node (lf 83418980840616371454885892) (lf 117661435084876) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9224227824150620029098) (lf 1022424877887946778) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827491) (lf 1044938478649671716) (lf 827491) (lf 827491)) (lf 3457359)) (node (node (lf 34636696838159) (lf 837768493180338228) (lf 34636696838159) (lf 34636696838159)) (node (lf 98531217821732469624815622) (lf 1022435875957178438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1663147) (lf 972880885953790008) (lf 1663147) (lf 1663147)) (lf 3539327))) (node (node (node (lf 1597603) (lf 1144030862041055260) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 102261024571450) (lf 12416524453) (lf 12416524453)) (node (lf 131406606508239) (lf 990896381156114446) (lf 131406606508239) (lf 131406606508239)) (node (lf 208915598884980) (lf 17181688028) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 9961593097067841052678) (lf 94565516918828) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 31339638464533) (lf 139646433362016) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788950) (lf 140750106050582) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3244315)) (node (node (lf 118208171548823) (lf 117661971955796) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309023) (lf 1022413883576811558) (lf 4228309023) (lf 4228309023)) (node (lf 1044961022799544484) (lf 990893084231794726) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3490139)) (node (node (lf 122606218076303) (lf 9371909858729212428340) (lf 122606218076303) (lf 122606218076303)) (node (lf 5973286983) (lf 17181925596) (lf 5973286983) (lf 5973286983)) (node (lf 16980484269) (lf 882809993186279486) (lf 16980484269) (lf 16980484269)) (lf 17046757502))) (node (node (node (lf 1368199) (lf 10604118046) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 9371873843126332932172) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412361) (lf 990882087907393556) (lf 53331750412361) (lf 53331750412361)) (lf 14093884496544902529086)) (node (node (lf 9731956877) (lf 12080332852) (lf 9731956877) (lf 9731956877)) (node (lf 846776247694688404) (lf 124809469067276) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332287348809) (lf 7010555466210603302938) (lf 53332287348809) (lf 53332287348809)) (lf 3457325)) (node (node (lf 12416393367) (lf 15301640282) (lf 12416393367) (lf 12416393367)) (node (lf 1597507) (lf 140749300326448) (lf 1597507) (lf 1597507)) (node (lf 57731273498665) (lf 140752253665318) (lf 57731273498665) (lf 57731273498665)) (lf 3457383)) (node (node (lf 12013838499) (lf 112156226453558) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 1153018271025725452) (lf 15638077641) (lf 15638077641)) (node (lf 13577312605488510992432) (lf 140751985410136) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 94565516541980))) (node (node (node (lf 1646761) (lf 117659287601196) (lf 1646761) (lf 1646761)) (node (lf 103915460010125) (lf 113257214591054) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933443) (lf 1044938477575929876) (lf 5704933443) (lf 5704933443)) (lf 3293443)) (node (node (lf 12013707411) (lf 917558) (lf 12013707411) (lf 12013707411)) (node (lf 12416622745) (lf 1022413882368851988) (lf 12416622745) (lf 12416622745)) (node (lf 138553297895628) (lf 1153029267081691162) (lf 138553297895628) (lf 138553297895628)) (lf 3408193)) (node (node (lf 50031738707987) (lf 17046683760) (lf 50031738707987) (lf 50031738707987)) (node (lf 125907840311491) (lf 15235514556) (lf 125907840311491) (lf 125907840311491)) (node (lf 811051) (lf 990896383437815856) (lf 811051) (lf 811051)) (lf 3449251)) (node (node (lf 125905692598437) (lf 117655261069366) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535388872717) (lf 1153030365653811212) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 1153035866567475262) (lf 1728691) (lf 1728691)) (lf 918833285130780700)))) (node (node (node (node (lf 548899) (lf 954876376337989660) (lf 548899) (lf 548899)) (node (lf 7046766631) (lf 9371864826031473524794) (lf 7046766631) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 7010555459613533536270) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17181638840) (lf 140752253927494) (lf 17181638840) (lf 17181638840))) (node (node (lf 81000834017446539126980612) (lf 9371783753541599313964) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318323159184) (lf 117655261151318) (lf 97318323159184) (lf 97318323159184)) (node (lf 121510599237829) (lf 990883187553255446) (lf 121510599237829) (lf 121510599237829)) (lf 3293455)) (node (node (lf 810731505810817156) (lf 13691125836) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227823600260169882) (lf 124809334964250) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859779) (lf 1153035864822644772) (lf 1859779) (lf 1859779)) (lf 3490133)) (node (node (lf 10671579279) (lf 918833286070501428) (lf 10671579279) (lf 10671579279)) (node (lf 127008023060679) (lf 140752723689542) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194637) (lf 140750106329144) (lf 7584194637) (lf 7584194637)) (lf 1105948))) (node (node (node (lf 303109) (lf 7516930076) (lf 303109) (lf 303109)) (node (lf 15637881001) (lf 1026922976333529146) (lf 15637881001) (lf 15637881001)) (node (lf 131406606491847) (lf 1153030365788028942) (lf 131406606491847) (lf 131406606491847)) (lf 141304224653501)) (node (node (lf 711647915559436422) (lf 1144008871808598060) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101716973740197) (lf 1022395190134030348) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 999903580947726358) (lf 122610110881991) (lf 122610110881991)) (lf 3490079)) (node (node (lf 963853893275631750) (lf 126458065109076) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216705591) (lf 1022424878693253158) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798918) (lf 936852087726800934) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408225)) (node (node (lf 8191210140077751713934) (lf 98963563479092) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7047028805) (lf 990869992742436876) (lf 7047028805) (lf 7047028805)) (node (lf 8523751535) (lf 120959031279678) (lf 8523751535) (lf 8523751535)) (lf 963883579015348302))) (node (node (node (lf 79791760605869320014184452) (lf 7600896314765679738910) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11068532859376786292748) (lf 1026932871938179148) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62128917192777) (lf 1153012774004375572) (lf 62128917192777) (lf 62128917192777)) (lf 140203773386943)) (node (node (lf 1187981) (lf 12080513076) (lf 1187981) (lf 1187981)) (node (lf 31339772698647) (lf 1022408384407977998) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691792317210438467608) (lf 990893083426488346) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3408183)) (node (node (lf 14563877013) (lf 17046683738) (lf 14563877013) (lf 14563877013)) (node (lf 13624713411) (lf 138001327259704) (lf 13624713411) (lf 13624713411)) (node (lf 15638257833) (lf 8560118009296671146032) (lf 15638257833) (lf 15638257833)) (lf 3285391)) (node (node (lf 8338730055520019054755) (lf 1144026463994478646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107537483) (lf 855787292689154060) (lf 6107537483) (lf 6107537483)) (node (lf 958515) (lf 127558248530024) (lf 958515) (lf 958515)) (lf 12482723868))) (node (node (node (lf 1812045835) (lf 126455380754476) (lf 1812045835) (lf 1812045835)) (node (lf 6936768500368374268044) (lf 113257214640206) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107586627) (lf 999903580813508628) (lf 6107586627) (lf 6107586627)) (lf 3383707)) (node (node (lf 14161207443) (lf 113262180548666) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 124809334915092) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138553297895628) (lf 122060555894810) (lf 138553297895628) (lf 138553297895628)) (lf 3260741)) (node (node (lf 102815008776331) (lf 963869282075590708) (lf 102815008776331) (lf 102815008776331)) (node (lf 125908377247941) (lf 17181925564) (lf 125908377247941) (lf 125908377247941)) (node (lf 1941731) (lf 990899681972748336) (lf 1941731) (lf 1941731)) (lf 3391869)) (node (node (lf 8412526037914533249156) (lf 7516930102) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724082829) (lf 122060555780108) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389566517) (lf 140752253861950) (lf 8389566517) (lf 8389566517)) (lf 98963563118620)))) (node (node (node (node (lf 1138823) (lf 1026933971449659420) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 9298086856935755857978) (lf 3825606697) (lf 3825606697)) (node (lf 1695823) (lf 846777894545326094) (lf 1695823) (lf 1695823)) (node (lf 1040507) (lf 1153040265822011472) (lf 1040507) (lf 1040507))) (node (node (lf 774698310208405636) (lf 9371864818334892130348) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959873587) (lf 7516979290) (lf 3959873587) (lf 3959873587)) (node (lf 990910679573217476) (lf 1153018271696814102) (lf 990910679573217476) (lf 990910679573217476)) (lf 3227925)) (node (node (lf 954862087250813060) (lf 117661569302606) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 139100905971885) (lf 1022418281489170468) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076773038304280644) (lf 6789194543922755797030) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211609)) (node (node (lf 12819095703) (lf 927840485727911988) (lf 12819095703) (lf 12819095703)) (node (lf 127008023109831) (lf 140751447810128) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693613) (lf 1153025970560024632) (lf 7315693613) (lf 7315693613)) (lf 1105974))) (node (node (node (lf 1351813) (lf 125351842578460) (lf 1351813) (lf 1351813)) (node (lf 3959775267) (lf 1135009369001164858) (lf 3959775267) (lf 3959775267)) (node (lf 8191291231262545068174) (lf 122060555796494) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1153060609606910140)) (node (node (lf 927828394254614662) (lf 1135001672419770412) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 99517816152213) (lf 1022413881831981068) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 1153035863883120662) (lf 122609976533143) (lf 122609976533143)) (lf 3309861)) (node (node (lf 1677910037) (lf 14362034262) (lf 1677910037) (lf 1677910037)) (node (lf 17047216314) (lf 1022418282294476848) (lf 17047216314) (lf 17047216314)) (node (lf 128108608413863) (lf 7674701309857208188966) (lf 128108608413863) (lf 128108608413863)) (lf 3514795)) (node (node (lf 1294480) (lf 927843783054671926) (lf 1294480) (lf 1294480)) (node (lf 13490512069) (lf 1153002877862707212) (lf 13490512069) (lf 13490512069)) (node (lf 8523735119) (lf 972885284268736580) (lf 8523735119) (lf 8523735119)) (lf 139646433181703))) (node (node (node (lf 1646727) (lf 1134993975838375966) (lf 1646727) (lf 1646727)) (node (lf 103915460059301) (lf 1135019264605814860) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858316945) (lf 1153018271562596372) (lf 114912858316945) (lf 114912858316945)) (lf 9445881521099197104318)) (node (node (lf 1712273) (lf 13690830902) (lf 1712273) (lf 1712273)) (node (lf 1515577) (lf 1022421578547707918) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 120958896783386) (lf 14564368585) (lf 14564368585)) (lf 3359035)) (node (node (lf 1269787) (lf 16912449632) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 124809469427768) (lf 14161633475) (lf 14161633475)) (node (lf 909421) (lf 936852088397889584) (lf 909421) (lf 909421)) (lf 3457393)) (node (node (lf 88253503491431971867082756) (lf 1035941170838618166) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893214411) (lf 1044938477039058956) (lf 13893214411) (lf 13893214411)) (node (lf 811059) (lf 990899682912272446) (lf 811059) (lf 811059)) (lf 14362001436))) (node (node (node (lf 9597722763) (lf 7600869300864496861228) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 8412679184486756958292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134467) (lf 990906277163565076) (lf 14430134467) (lf 14430134467)) (lf 3260681)) (node (node (lf 1220629) (lf 12483035194) (lf 1220629) (lf 1220629)) (node (lf 105016045559987) (lf 1022413882503069718) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202699514015) (lf 1153049058291286042) (lf 140202699514015) (lf 140202699514015)) (lf 3260743)) (node (node (lf 102264984453258) (lf 1035926877187260468) (lf 102264984453258) (lf 102264984453258)) (node (lf 8412670172895966150788) (lf 1022425980218163268) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1958115) (lf 990906279042613296) (lf 1958115) (lf 1958115)) (lf 3506557)) (node (node (lf 10847144904496058220550) (lf 7516979254) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 121510062301381) (lf 1153049057351761932) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523800679) (lf 990900782826569796) (lf 8523800679) (lf 8523800679)) (lf 6442893340)))) (node (node (node (node (lf 1335435) (lf 1144027563506122780) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 9371900854828492554298) (lf 11879653543) (lf 11879653543)) (node (lf 12322920480632667160590) (lf 122058408312846) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2089211) (lf 1153049061915164752) (lf 2089211) (lf 2089211))) (node (node (lf 1171471) (lf 954857686519414828) (lf 1171471) (lf 1171471)) (node (lf 12550824099) (lf 139646433362010) (lf 12550824099) (lf 12550824099)) (node (lf 990910679573102740) (lf 855787293360242710) (lf 990910679573102740) (lf 990910679573102740)) (lf 3227927)) (node (node (lf 84022336846697872777953286) (lf 126457662455886) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 138551150149804) (lf 124809335046180) (lf 138551150149804) (lf 138551150149804)) (node (lf 130307766132933) (lf 8560081975002093977638) (lf 130307766132933) (lf 130307766132933)) (lf 3359067)) (node (node (lf 14966841503) (lf 954862084565925940) (lf 14966841503) (lf 14966841503)) (node (lf 8486466157489772093574) (lf 1044959922616074328) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16980484325) (lf 990910677626060856) (lf 16980484325) (lf 16980484325)) (lf 737285))) (node (node (node (lf 319495) (lf 7822194193255813709854) (lf 319495) (lf 319495)) (node (lf 11611234443) (lf 927853679464792140) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092016033906830) (lf 1153003977911222292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1720444884832141422)) (node (node (lf 5435957263) (lf 112162266251316) (lf 5435957263) (lf 5435957263)) (node (lf 103915996881045) (lf 1022425976460066828) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917878962077846) (lf 1153049058022850582) (lf 999917878962077846) (lf 999917878962077846)) (lf 3260711)) (node (node (lf 5972893717) (lf 14362214486) (lf 5972893717) (lf 5972893717)) (node (lf 21475344440) (lf 1022435874480783408) (lf 21475344440) (lf 21475344440)) (node (lf 1044962122311188646) (lf 1153025969352065062) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3457381)) (node (node (lf 2617548835) (lf 102261024309302) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 1153011673955860492) (lf 14027399365) (lf 14027399365)) (node (lf 139654017630414) (lf 120960239239248) (lf 139654017630414) (lf 139654017630414)) (lf 918828887084204060))) (node (node (node (lf 1384593) (lf 102266124582956) (lf 1384593) (lf 1384593)) (node (lf 97318390243469) (lf 8486466157483194499150) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912656949392) (lf 855787293226024980) (lf 114912656949392) (lf 114912656949392)) (lf 3162371)) (node (node (lf 1812111379) (lf 737334) (lf 1812111379) (lf 1812111379)) (node (lf 3825639465) (lf 124809469083662) (lf 3825639465) (lf 3825639465)) (node (lf 1558312547387064346) (lf 7674701303260138422298) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3506491)) (node (node (lf 50029725442067) (lf 15435956326) (lf 50029725442067) (lf 50029725442067)) (node (lf 97926090784102505085681668) (lf 124807724630084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909411) (lf 140750106263600) (lf 909411) (lf 909411)) (lf 3424627)) (node (node (lf 99517413499043) (lf 116555749425206) (lf 99517413499043) (lf 99517413499043)) (node (lf 13893197963) (lf 999903580276637708) (lf 13893197963) (lf 13893197963)) (node (lf 2056403) (lf 7969930293024530235454) (lf 2056403) (lf 2056403)) (lf 15435874332))) (node (node (node (lf 10403045515) (lf 8486313016404165951532) (lf 10403045515) (lf 10403045515)) (node (lf 7583703085) (lf 116555749523540) (lf 7583703085) (lf 7583703085)) (node (lf 12544308436063486623764) (lf 1044956069761974292) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3195149)) (node (node (lf 46732801187861) (lf 138550948364346) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399648923) (lf 1022431474689376278) (lf 103916399648923) (lf 103916399648923)) (node (lf 193520556769360) (lf 855787294299766820) (lf 193520556769360) (lf 193520556769360)) (lf 3490125)) (node (node (lf 1302559) (lf 7600896326860307644468) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 124809469526084) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859787) (lf 140752253747248) (lf 1859787) (lf 1859787)) (lf 3408255)) (node (node (lf 1035920284480454790) (lf 1144039658134208566) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301325) (lf 846759202847375374) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986798647) (lf 1153040265016705092) (lf 7986798647) (lf 7986798647)) (lf 139646432886812))))) (node (node (node (node (node (lf 548875) (lf 1026932871938015260) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 7600977394952135344186) (lf 2751782949) (lf 2751782949)) (node (lf 130306960629901) (lf 1153011674090078222) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638143161) (lf 990910678565584966) (lf 15638143161) (lf 15638143161))) (node (node (lf 42334217805837) (lf 1144008871808253996) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879678120) (lf 117654187360342) (lf 11879678120) (lf 11879678120)) (node (lf 121510330785989) (lf 8560027923010472411158) (lf 121510330785989) (lf 121510330785989)) (lf 3211535)) (node (node (lf 83418980840616371656237060) (lf 13690945612) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9224227824150620029082) (lf 1022425977399590938) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843875) (lf 140750106165284) (lf 843875) (lf 843875)) (lf 3244369)) (node (node (lf 1288063580369010710) (lf 837768494254080052) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 98531217821735768226848774) (lf 124809335324742) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444023323630321834) (lf 120958897029176) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 229381))) (node (node (node (lf 7158066364012550996100) (lf 117654187327516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 102262098313274) (lf 15637749925) (lf 15637749925)) (node (lf 122609573945487) (lf 999903580410855438) (lf 122609573945487) (lf 122609573945487)) (node (lf 208915598884972) (lf 140753059414120) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 9961593097067773902854) (lf 1135001672419590188) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11363716797751741530148) (lf 1135032458745348196) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122610110882003) (lf 7674701301061115166742) (lf 122610110882003) (lf 122610110882003)) (lf 3391773)) (node (node (lf 118208171532435) (lf 14227816532) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341879) (lf 1022418281623388198) (lf 8523341879) (lf 8523341879)) (node (lf 1062975421309026468) (lf 8560118003799113007142) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3539291)) (node (node (lf 122608365592731) (lf 98963563429940) (lf 122608365592731) (lf 122608365592731)) (node (lf 7047028807) (lf 127558584352872) (lf 7047028807) (lf 7047028807)) (node (lf 15906480301) (lf 891817192441036862) (lf 15906480301) (lf 15906480301)) (lf 1144013270325116980))) (node (node (node (lf 1630343) (lf 139648580960286) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 963882477960216652) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192783) (lf 8560027921910960783380) (lf 62128917192783) (lf 62128917192783)) (lf 141304358887647)) (node (node (lf 1187983) (lf 12080382004) (lf 1187983) (lf 1187983)) (node (lf 846777897163456660) (lf 1022398488803180558) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 53332287332377) (lf 990888685379911706) (lf 53332287332377) (lf 53332287332377)) (lf 3309873)) (node (node (lf 14563877015) (lf 15435874394) (lf 14563877015) (lf 14563877015)) (node (lf 4765294659) (lf 140752723509296) (lf 4765294659) (lf 4765294659)) (node (lf 13282128667113555558440) (lf 140752387883046) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309929)) (node (node (lf 11476983971) (lf 112156629106742) (lf 11476983971) (lf 11476983971)) (node (lf 15638143177) (lf 846777894411108364) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488510795824) (lf 14899970236) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1144008871808172060))) (node (node (node (lf 7379454317793767374980) (lf 11543461932) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812884133) (lf 1135020364117262414) (lf 130304812884133) (lf 130304812884133)) (node (lf 5704933395) (lf 140750106034196) (lf 5704933395) (lf 5704933395)) (lf 3416479)) (node (node (lf 14161191059) (lf 16912449590) (lf 14161191059) (lf 14161191059)) (node (lf 101716906541208) (lf 1022424877485293588) (lf 101716906541208) (lf 101716906541208)) (node (lf 14832795852) (lf 1153030366593335322) (lf 14832795852) (lf 14832795852)) (lf 3522881)) (node (node (lf 50031738707979) (lf 139654889193596) (lf 50031738707979) (lf 50031738707979)) (node (lf 125908377182403) (lf 16846143676) (lf 125908377182403) (lf 125908377182403)) (node (lf 614443) (lf 999903582692556848) (lf 614443) (lf 614443)) (lf 3187075)) (node (node (lf 125906229502117) (lf 1144031961552699446) (lf 125906229502117) (lf 125906229502117)) (node (lf 12249124497688531386436) (lf 990906276626694156) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 137454121795762) (lf 990910678028714046) (lf 137454121795762) (lf 137454121795762)) (lf 927840484519739420)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963883575726948380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 7896134307331279798330) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 7674638246268285353998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15571026104) (lf 140752388145222) (lf 15571026104) (lf 15571026104))) (node (node (lf 112709673787531) (lf 918828888023990316) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466419) (lf 9298194958719975735382) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 846773497035620374) (lf 121510599237781) (lf 121510599237781)) (lf 3326223)) (node (node (lf 954846693886673028) (lf 138552156323916) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399665325) (lf 124809469181978) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859747) (lf 1153040262869221412) (lf 1859747) (lf 1859747)) (lf 3408215)) (node (node (lf 12819095707) (lf 918833286473154612) (lf 12819095707) (lf 12819095707)) (node (lf 118211393151171) (lf 124809335406672) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584194605) (lf 7674701319752812838968) (lf 7584194605) (lf 7584194605)) (lf 112159246352412))) (node (node (node (lf 565253) (lf 139646433181724) (lf 565253) (lf 565253)) (node (lf 8560118009301034123428) (lf 102262098362426) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609439662223) (lf 990906276760911886) (lf 122609439662223) (lf 122609439662223)) (lf 141304224522429)) (node (node (lf 7600770206283894702214) (lf 1026915280557473836) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716973740181) (lf 1022398488668962828) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881943) (lf 1153025968278323222) (lf 122610110881943) (lf 122610110881943)) (lf 3178789)) (node (node (lf 963857191877664902) (lf 14227996756) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 69823216705567) (lf 124809335062566) (lf 69823216705567) (lf 69823216705567)) (node (lf 108203214782563847118798886) (lf 120958896881702) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440993)) (node (node (lf 10604445840) (lf 1135006070466281524) (lf 10604445840) (lf 10604445840)) (node (lf 5973352521) (lf 1152999579327774732) (lf 5973352521) (lf 5973352521)) (node (lf 7584211023) (lf 122058542907454) (lf 7584211023) (lf 7584211023)) (lf 7516930053))) (node (node (node (lf 1187975) (lf 837756399626174494) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786243596) (lf 1035940071327137868) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 62128917192721) (lf 846773496901402644) (lf 62128917192721) (lf 62128917192721)) (lf 1153061709118554334)) (node (node (lf 11879456909) (lf 138550545711156) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 1022413881966198798) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384981) (lf 1153022670011826202) (lf 14564384981) (lf 14564384981)) (lf 3424567)) (node (node (lf 1515673) (lf 15301640288) (lf 1515673) (lf 1515673)) (node (lf 14161584323) (lf 1022421581366280248) (lf 14161584323) (lf 14161584323)) (node (lf 15638241481) (lf 1153022671488221232) (lf 15638241481) (lf 15638241481)) (lf 3375473)) (node (node (lf 1351717) (lf 113255738097718) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 936852085981970444) (lf 6107553867) (lf 6107553867)) (node (lf 974947) (lf 17181687996) (lf 974947) (lf 974947)) (lf 13690830876))) (node (node (node (lf 5033271307) (lf 138550008840236) (lf 5033271307) (lf 5033271307)) (node (lf 8707709976289488486564) (lf 1144027563506270286) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430150867) (lf 1153025968144105492) (lf 14430150867) (lf 14430150867)) (lf 3178761)) (node (node (lf 12013756563) (lf 116560715481146) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 124809469132820) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202699579599) (lf 1044956070164627482) (lf 140202699579599) (lf 140202699579599)) (lf 3342661)) (node (node (lf 86871821664394) (lf 98962086740020) (lf 86871821664394) (lf 86871821664394)) (node (lf 7822338331541218279556) (lf 1022424880303865918) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2056429) (lf 1153029268558086192) (lf 2056429) (lf 2056429)) (lf 3416479)) (node (node (lf 8412526040113556504708) (lf 138546787336246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121509793849541) (lf 1044956069225103372) (lf 121509793849541) (lf 121509793849541)) (node (lf 7852564565) (lf 1044957172092174398) (lf 7852564565) (lf 7852564565)) (lf 113254932594716)))) (node (node (node (node (lf 1204359) (lf 1035941170838618140) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 9371873833230728282170) (lf 7046832169) (lf 7046832169)) (node (lf 44535523106831) (lf 855787292823371790) (lf 44535523106831) (lf 44535523106831)) (node (lf 1007707) (lf 122060556337232) (lf 1007707) (lf 1007707))) (node (node (lf 918813498284261508) (lf 927836087278747692) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550840499) (lf 139646433230938) (lf 12550840499) (lf 12550840499)) (node (lf 990910679573217428) (lf 846777895082197014) (lf 990910679573217428) (lf 990910679573217428)) (lf 3277077)) (node (node (lf 1237015) (lf 13825163342) (lf 1237015) (lf 1237015)) (node (lf 103916332548268) (lf 124807187562532) (lf 103916332548268) (lf 103916332548268)) (node (lf 107598678076773038304280612) (lf 846773498109362214) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277145)) (node (node (lf 14966579351) (lf 927840486801653812) (lf 14966579351) (lf 14966579351)) (node (lf 7896134315035445444742) (lf 140752723771472) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501005) (lf 990899682509619256) (lf 8389501005) (lf 8389501005)) (lf 12482723845))) (node (node (node (lf 1613957) (lf 126451354222620) (lf 1613957) (lf 1613957)) (node (lf 3959775243) (lf 1144016568390123578) (lf 3959775243) (lf 3959775243)) (node (lf 8781587041621250719886) (lf 140752253468686) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1153060609606779068)) (node (node (lf 1187857) (lf 1144008871808729132) (lf 1187857) (lf 1187857)) (node (lf 103916265447589) (lf 1022418279878557708) (lf 103916265447589) (lf 103916265447589)) (node (lf 999917878962176198) (lf 122060555862038) (lf 999917878962176198) (lf 999917878962176198)) (lf 3326245)) (node (node (lf 3825410071) (lf 14362083414) (lf 3825410071) (lf 3825410071)) (node (lf 17047216286) (lf 124807187660848) (lf 17047216286) (lf 17047216286)) (node (lf 131407143297191) (lf 7969849215037097885734) (lf 131407143297191) (lf 131407143297191)) (lf 3375461)) (node (node (lf 10604445840) (lf 954865381221548086) (lf 10604445840) (lf 10604445840)) (node (lf 14027399367) (lf 1153003977374351372) (lf 14027399367) (lf 14027399367)) (node (lf 17114718439) (lf 120959433932868) (lf 17114718439) (lf 17114718439)) (lf 10603446300))) (node (node (node (lf 1187973) (lf 1144001175227334686) (lf 1187973) (lf 1187973)) (node (lf 95119232770189) (lf 1144026463994773580) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912791199944) (lf 846777894947979284) (lf 114912791199944) (lf 114912791199944)) (lf 1148555359906676926)) (node (node (lf 14027202705) (lf 13825065014) (lf 14027202705) (lf 14027202705)) (node (lf 3825655861) (lf 1022424877082640398) (lf 3825655861) (lf 3825655861)) (node (lf 14564368537) (lf 122058408411162) (lf 14564368537) (lf 14564368537)) (lf 3391803)) (node (node (lf 32437673631771) (lf 17046683744) (lf 32437673631771) (lf 32437673631771)) (node (lf 8338874188302428700867) (lf 140752723574840) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893027) (lf 120958896963632) (lf 893027) (lf 893027)) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 113257214492726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980291) (lf 140750105968652) (lf 13758980291) (lf 13758980291)) (node (lf 679987) (lf 990900782423916606) (lf 679987) (lf 679987)) (lf 737308))) (node (node (node (lf 10403029131) (lf 7896017206044386557996) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488437388) (lf 963886876006727764) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 1153035863748902932) (lf 14430134419) (lf 14430134419)) (lf 3293449)) (node (node (lf 29139004465171) (lf 125356808634426) (lf 29139004465171) (lf 29139004465171)) (node (lf 105016045559979) (lf 1022418280549646358) (lf 105016045559979) (lf 105016045559979)) (node (lf 139652943757518) (lf 7674593222366639472676) (lf 139652943757518) (lf 139652943757518)) (lf 3342663)) (node (node (lf 15944730714125) (lf 1135006070465806388) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172896167501956) (lf 1022431477776384068) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2056431) (lf 1153035865627951152) (lf 2056431) (lf 2056431)) (lf 3539325)) (node (node (lf 10847144912192706764806) (lf 138546787385398) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 130306155323589) (lf 990873291411587086) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523800663) (lf 7969930296323065118788) (lf 8523800663) (lf 8523800663)) (lf 125351036895260)))) (node (node (node (node (lf 1597579) (lf 116554675683356) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 963872582355566650) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300615) (lf 1044938477173276686) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056379) (lf 140752254074968) (lf 2056379) (lf 2056379))) (node (node (lf 9961376916589078724614) (lf 9371900847131911159852) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12550824083) (lf 1144052852273938522) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 936852086653059094) (lf 1761367) (lf 1761367)) (lf 3277079)) (node (node (lf 84023517438318590189256710) (lf 13825343566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 124809469263908) (lf 1564735) (lf 1564735)) (node (lf 128108474179749) (lf 1153018272770555942) (lf 128108474179749) (lf 128108474179749)) (lf 3391835)) (node (node (lf 105014032031895) (lf 9371900851529957670964) (lf 105014032031895) (lf 105014032031895)) (node (lf 1646665) (lf 15235530972) (lf 1646665) (lf 1646665)) (node (lf 15906676941) (lf 122060556140600) (lf 15906676941) (lf 15906676941)) (lf 917509))) (node (node (node (lf 581639) (lf 10603642910) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 8412643151291691417676) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 1153006176934510612) (lf 1712209) (lf 1712209)) (lf 14093884496544902529086)) (node (node (lf 3288473613) (lf 113261777895476) (lf 3288473613) (lf 3288473613)) (node (lf 846777897163571364) (lf 1022431474018287628) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 999917328870719638) (lf 846766900234190874) (lf 999917328870719638) (lf 999917328870719638)) (lf 3309863)) (node (node (lf 5973155865) (lf 138552827412566) (lf 5973155865) (lf 5973155865)) (node (lf 21475344432) (lf 124809335144496) (lf 21475344432) (lf 21475344432)) (node (lf 1071983720075411622) (lf 990906278371524646) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506533)) (node (node (lf 2885984291) (lf 102262098051126) (lf 2885984291) (lf 2885984291)) (node (lf 14564270277) (lf 846773496364531724) (lf 14564270277) (lf 14564270277)) (node (lf 62129856716849) (lf 122059750867024) (lf 62129856716849) (lf 62129856716849)) (lf 927836086473162780))) (node (node (node (lf 1646737) (lf 112161729380396) (lf 1646737) (lf 1646737)) (node (lf 130304007577765) (lf 963883577471844430) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 936852086518841364) (lf 1728595) (lf 1728595)) (lf 3195139)) (node (node (lf 1812127763) (lf 786486) (lf 1812127763) (lf 1812127763)) (node (lf 3825639449) (lf 1044959917650018318) (lf 3825639449) (lf 3825639449)) (node (lf 1558312547386998810) (lf 990896381961420826) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3522875)) (node (node (lf 50029725442059) (lf 138553901154406) (lf 50029725442059) (lf 50029725442059)) (node (lf 97926681079912863791333380) (lf 138001864163396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909387) (lf 7305766433879904206896) (lf 909387) (lf 909387)) (lf 3506547)) (node (node (lf 125905692565667) (lf 1144030862041055286) (lf 125905692565667) (lf 125905692565667)) (node (lf 927853687049044106) (lf 1153025967607234572) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056371) (lf 990906279982137406) (lf 2056371) (lf 2056371)) (lf 917532))) (node (node (node (lf 11476885643) (lf 9371756731943835041836) (lf 11476885643) (lf 11476885643)) (node (lf 7583703081) (lf 9371972926716181774420) (lf 7583703081) (lf 7583703081)) (node (lf 12544308434414017740820) (lf 140752253517844) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3244301)) (node (node (lf 83417800140907063963435012) (lf 139650460008506) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916399583387) (lf 124809334931478) (lf 103916399583387) (lf 103916399583387)) (node (lf 23623114840) (lf 936852087592583204) (lf 23623114840) (lf 23623114840)) (lf 3359055)) (node (node (lf 17044242358287) (lf 7822257255745224917044) (lf 17044242358287) (lf 17044242358287)) (node (lf 56630687948871) (lf 1044959921273897028) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859755) (lf 140752387964976) (lf 1859755) (lf 1859755)) (lf 3441023)) (node (node (lf 1035920284480454790) (lf 1144040757645852726) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323533) (lf 7305586271203111387150) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986667575) (lf 122060556238916) (lf 7986667575) (lf 7986667575)) (lf 102261024309276))))) (node (node (node (node (node (lf 286739) (lf 1035940071326973980) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 918836585008037946) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 1153012773601722382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17181769944) (lf 1153040265150922822) (lf 17181769944) (lf 17181769944))) (node (node (lf 80999653353768227677749252) (lf 7600896322462261133356) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879678096) (lf 117655261102166) (lf 11879678096) (lf 11879678096)) (node (lf 121510330785941) (lf 846767999477399574) (lf 121510330785941) (lf 121510330785941)) (lf 3244303)) (node (node (lf 117110136283283) (lf 13690994764) (lf 117110136283283) (lf 117110136283283)) (node (lf 9224227824150619963546) (lf 1022431474957811738) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876195) (lf 7674701308757696561188) (lf 1876195) (lf 1876195)) (lf 3375445)) (node (node (lf 1288063580369010702) (lf 9371783757939645825076) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 118211393167559) (lf 124809469542470) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584194661) (lf 122058408656952) (lf 7584194661) (lf 7584194661)) (lf 1089564))) (node (node (node (lf 106501) (lf 6443188252) (lf 106501) (lf 106501)) (node (lf 12416589993) (lf 1135009369000984634) (lf 12416589993) (lf 12416589993)) (node (lf 122609439695047) (lf 1153025967741452302) (lf 122609439695047) (lf 122609439695047)) (node (lf 1711436586065756268) (lf 140753059430504) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 113810124972175) (lf 1144008871808548908) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716797751741530132) (lf 1144039658134306916) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311441748167) (lf 7969849206241004863510) (lf 119311441748167) (lf 119311441748167)) (lf 3490077)) (node (node (lf 711652314142883974) (lf 14227865684) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8523341855) (lf 124807187578918) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 1153022670817132582) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 105014031999119) (lf 1135006070466101300) (lf 105014031999119) (lf 105014031999119)) (node (lf 5436416069) (lf 17181925598) (lf 5436416069) (lf 5436416069)) (node (lf 1957999) (lf 936853188714823742) (lf 1957999) (lf 1957999)) (lf 6040240133))) (node (node (node (lf 335889) (lf 7822230222052832739358) (lf 335889) (lf 335889)) (node (lf 11068262641749675245580) (lf 112157702963276) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53331750412305) (lf 1153011674492731412) (lf 53331750412305) (lf 53331750412305)) (lf 141304358887615)) (node (node (lf 11879456911) (lf 125356405981236) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930791) (lf 1022399588314824718) (lf 34638441930791) (lf 34638441930791)) (node (lf 103971162662587912732344344) (lf 1153018271965249562) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3424565)) (node (node (lf 1253525) (lf 917594) (lf 1253525) (lf 1253525)) (node (lf 5033730115) (lf 140754334122032) (lf 5033730115) (lf 5033730115)) (node (lf 15638257893) (lf 846777896827027504) (lf 15638257893) (lf 15638257893)) (lf 3359083)) (node (node (lf 12013854883) (lf 112157702848566) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 990893082486964236) (lf 1663051) (lf 1663051)) (node (lf 974965) (lf 127558114312296) (lf 974965) (lf 974965)) (lf 12080021532))) (node (node (node (lf 1138699) (lf 11543511084) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 1144027563506221134) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 7674701299961603538964) (lf 6107619411) (lf 6107619411)) (lf 3514795)) (node (node (lf 10403111059) (lf 17046683702) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 1022425976996937748) (lf 1531963) (lf 1531963)) (node (lf 16913244372) (lf 990906277566218266) (lf 16913244372) (lf 16913244372)) (lf 3547567)) (node (node (lf 85232590831888008332066826) (lf 927840484519755828) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747322053) (lf 127558584074344) (lf 117111747322053) (lf 117111747322053)) (node (lf 109412288176133264657432618) (lf 1153025970023153712) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3219847)) (node (node (lf 6641602578041397330052) (lf 6443188278) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249124497688531386380) (lf 1153035863212032012) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389566565) (lf 1153040264614051902) (lf 8389566565) (lf 8389566565)) (lf 954862082686615580)))) (node (node (node (node (lf 1138821) (lf 113255738097692) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 927843784262795322) (lf 3825541157) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 990888684574605326) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140753059381432) (lf 1153049061244076102) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 112711552835723) (lf 918828888426643500) (lf 112711552835723) (lf 112711552835723)) (node (lf 3691421747) (lf 1135024762163953750) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 7010555464011580047382) (lf 119311307415701) (lf 119311307415701)) (lf 3178773)) (node (node (lf 7822230218758660702340) (lf 139651667968076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 139100906021045) (lf 1044959918455324698) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876069) (lf 1044956070835716132) (lf 1876069) (lf 1876069)) (lf 3424599)) (node (node (lf 14966579355) (lf 918833287546896436) (lf 14966579355) (lf 14966579355)) (node (lf 127007486173379) (lf 124809469624400) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389501029) (lf 7969849224932702535736) (lf 8389501029) (lf 8389501029)) (lf 113258757996572))) (node (node (node (lf 1155205) (lf 7516979228) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 1144016568389992506) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 1153035863346249742) (lf 131405532684431) (lf 131405532684431)) (lf 139104127525053)) (node (node (lf 927820697673220230) (lf 9371972904725949218860) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915996995749) (lf 1022401787203895308) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311441649815) (lf 990900779739562006) (lf 119311441649815) (lf 119311441649815)) (lf 3195173)) (node (node (lf 963857191810515078) (lf 138552693194836) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 140200551866527) (lf 124809469280294) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407277777095) (lf 122058408509478) (lf 131407277777095) (lf 131407277777095)) (lf 3473761)) (node (node (lf 10604445840) (lf 1144013269855240244) (lf 10604445840) (lf 10604445840)) (node (lf 7047094345) (lf 846758103201513484) (lf 7047094345) (lf 7047094345)) (node (lf 8523735143) (lf 1044939579771912254) (lf 8523735143) (lf 8523735143)) (lf 7516930055))) (node (node (node (lf 1253511) (lf 8486430102297896402974) (lf 1253511) (lf 1253511)) (node (lf 97318390292645) (lf 112157703012428) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901283135817486237712) (lf 7010555462912068419604) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1153061709118554302)) (node (node (lf 14026940557) (lf 139650057355316) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855638) (lf 1022418280012775438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384969) (lf 855787293628678170) (lf 14564384969) (lf 14564384969)) (lf 3473719)) (node (node (lf 1777817) (lf 15435874400) (lf 1777817) (lf 1777817)) (node (lf 13624729795) (lf 1022424879901212728) (lf 13624729795) (lf 13624729795)) (node (lf 15638241449) (lf 855787295105073200) (lf 15638241449) (lf 15638241449)) (lf 3408241)) (node (node (lf 55528357437477) (lf 113256140750902) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107521091) (lf 120958896668684) (lf 6107521091) (lf 6107521091)) (node (lf 974931) (lf 140753059151976) (lf 974931) (lf 974931)) (lf 13825064988))) (node (node (node (lf 1812062219) (lf 139649520484396) (lf 1812062219) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 1135020364117442638) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916739) (lf 1153029266679037972) (lf 14295916739) (lf 14295916739)) (lf 3211529)) (node (node (lf 14161240211) (lf 117660227125306) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 1044959918052671508) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122609976598687) (lf 140752253567002) (lf 122609976598687) (lf 122609976598687)) (lf 3211591)) (node (node (lf 102265185853586) (lf 98962489393204) (lf 102265185853586) (lf 102265185853586)) (node (lf 8412634141899923931268) (lf 124809335259198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941707) (lf 990900781484392496) (lf 1941707) (lf 1941707)) (lf 3441021)) (node (node (lf 8412526040113757855876) (lf 139646433181750) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 112713566560397) (lf 140752253452300) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852564533) (lf 140752388079678) (lf 7852564533) (lf 7852564533)) (lf 116553870131228)))) (node (node (node (node (lf 1335431) (lf 113257214492700) (lf 1335431) (lf 1335431)) (node (lf 7046897705) (lf 954865382027067450) (lf 7046897705) (lf 7046897705)) (node (lf 12322920481182758551622) (lf 936852086116188174) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1007675) (lf 140752254009424) (lf 1007675) (lf 1007675))) (node (node (lf 918828891447050372) (lf 927836087681400876) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170915) (lf 1144039658134208602) (lf 12148170915) (lf 12148170915)) (node (lf 972894631594852500) (lf 7674674279463350894614) (lf 972894631594852500) (lf 972894631594852500)) (lf 3162391)) (node (node (lf 47830836387863) (lf 13825212494) (lf 47830836387863) (lf 47830836387863)) (node (lf 138551150198964) (lf 1022424878559035428) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598382910851810972958756) (lf 7010555472807673069606) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3293529)) (node (node (lf 12819095695) (lf 9298086853637220974644) (lf 12819095695) (lf 12819095695)) (node (lf 8486430125394151096454) (lf 124809335472216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389500973) (lf 990906279579484216) (lf 8389500973) (lf 8389500973)) (lf 12482723847))) (node (node (node (lf 122887) (lf 139646433361948) (lf 122887) (lf 122887)) (node (lf 11611234467) (lf 9372080998813587701818) (lf 11611234467) (lf 11611234467)) (node (lf 8781650092566125297806) (lf 140752387686414) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1139548160517701820)) (node (node (lf 1140973581) (lf 12080037940) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447573) (lf 124807187365900) (lf 103916265447573) (lf 103916265447573)) (node (lf 999917878962176150) (lf 140752253534230) (lf 999917878962176150) (lf 999917878962176150)) (lf 3211559)) (node (node (lf 5972893719) (lf 125358687682646) (lf 5972893719) (lf 5972893719)) (node (lf 4228325425) (lf 1022421580829409328) (lf 4228325425) (lf 4228325425)) (node (lf 1071984270166999238) (lf 990896382766727206) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3391845)) (node (node (lf 1245328) (lf 963872580610506806) (lf 1245328) (lf 1245328)) (node (lf 14564270279) (lf 1153006176397639692) (lf 14564270279) (lf 14564270279)) (node (lf 16040911055) (lf 140750643232836) (lf 16040911055) (lf 16040911055)) (lf 11543085084))) (node (node (node (lf 1253509) (lf 98967589650476) (lf 1253509) (lf 1253509)) (node (lf 103915460059277) (lf 954876378217087054) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912791199888) (lf 990893083023835156) (lf 114912791199888) (lf 114912791199888)) (lf 17249067261)) (node (node (lf 1204243) (lf 14227767350) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 1022425976594284558) (lf 31339772813353) (lf 31339772813353)) (node (lf 977398781112287384) (lf 1044938477978583066) (lf 977398781112287384) (lf 977398781112287384)) (lf 3440955)) (node (node (lf 50029859676187) (lf 138553766936676) (lf 50029859676187) (lf 50029859676187)) (node (lf 1613893) (lf 124807321976894) (lf 1613893) (lf 1613893)) (node (lf 893003) (lf 122058408591408) (lf 893003) (lf 893003)) (lf 3359091)) (node (node (lf 88255274414891845003001860) (lf 1135020364117164086) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980235) (lf 7674701295563557027852) (lf 13758980235) (lf 13758980235)) (node (lf 111830139851395718072385586) (lf 999907981678657598) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 786460))) (node (node (node (lf 11476770955) (lf 810742496966901804) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 116555749474388) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1153040261795479572) (lf 1744981) (lf 1744981)) (lf 3326217)) (node (node (lf 29139004497941) (lf 126456320278586) (lf 29139004497941) (lf 29139004497941)) (node (lf 105016045559963) (lf 124807187447830) (lf 105016045559963) (lf 105016045559963)) (node (lf 122609909481630) (lf 846773497975144484) (lf 122609909481630) (lf 122609909481630)) (lf 3375437)) (node (node (lf 156132597514252) (lf 1144013269854765108) (lf 156132597514252) (lf 156132597514252)) (node (lf 1630279) (lf 1022435875822960708) (lf 1630279) (lf 1630279)) (node (lf 1958091) (lf 1153040263674527792) (lf 1958091) (lf 1958091)) (lf 3359103)) (node (node (lf 127004935774371) (lf 139646433230902) (lf 127004935774371) (lf 127004935774371)) (node (lf 114912724033677) (lf 999880490666328078) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800631) (lf 8560226106682844512324) (lf 8523800631) (lf 8523800631)) (lf 126450682740764)))) (node (node (node (node (lf 1335443) (lf 1035944469373550620) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 9298122885732774887482) (lf 15637749927) (lf 15637749927)) (node (lf 122609573945543) (lf 140750105985038) (lf 122609573945543) (lf 122609573945543)) (node (lf 1711436586065756268) (lf 140752388292696) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 81605370651179753903570950) (lf 963864884700430380) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 837768498751226002) (lf 125351842578528) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48934106488855) (lf 120958896750614) (lf 48934106488855) (lf 48934106488855)) (lf 3293463)) (node (node (lf 84023517546404981246148614) (lf 138552290541646) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228341815) (lf 1044959919126413348) (lf 4228341815) (lf 4228341815)) (node (lf 1062977070778040516) (lf 846777896155938854) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3440987)) (node (node (lf 122606218076311) (lf 963869282344288308) (lf 122606218076311) (lf 122606218076311)) (node (lf 4899528773) (lf 127558584336488) (lf 4899528773) (lf 4899528773)) (node (lf 15906676909) (lf 140752253812792) (lf 15906676909) (lf 15906676909)) (lf 917511))) (node (node (node (lf 1171591) (lf 102265185058846) (lf 1171591) (lf 1171591)) (node (lf 12550758539) (lf 927853680941187148) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412365) (lf 846766899831537684) (lf 53331750412365) (lf 53331750412365)) (lf 1720444884832141374)) (node (node (lf 5435957261) (lf 116560312827956) (lf 5435957261) (lf 5435957261)) (node (lf 846777897163571348) (lf 1022435872064864268) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1777753) (lf 1153011674895384602) (lf 1777753) (lf 1777753)) (lf 3375405)) (node (node (lf 10268893333) (lf 139652339056726) (lf 10268893333) (lf 10268893333)) (node (lf 175926021652528) (lf 124809469362224) (lf 175926021652528) (lf 175926021652528)) (node (lf 1908841) (lf 1153035864956862502) (lf 1908841) (lf 1908841)) (lf 3408231)) (node (node (lf 11208532131) (lf 1144016568389681206) (lf 11208532131) (lf 11208532131)) (node (lf 15638012101) (lf 7010555458514021908492) (lf 15638012101) (lf 15638012101)) (node (lf 62129454063665) (lf 140751448539216) (lf 62129454063665) (lf 62129454063665)) (lf 954857684640038940))) (node (node (node (lf 1384601) (lf 113261241024556) (lf 1384601) (lf 1384601)) (node (lf 103915728511117) (lf 9298122896727891165262) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 120958896734228) (lf 5839167571) (lf 5839167571)) (lf 3227907)) (node (node (lf 10134659219) (lf 15301640246) (lf 10134659219) (lf 10134659219)) (node (lf 11511025036863824265240) (lf 140752723230734) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12765696388194831515674) (lf 999903581216161818) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3350935)) (node (node (lf 50031738724379) (lf 139653412798566) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926681115941660810297348) (lf 124808529936464) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909355) (lf 7674701315354766327856) (lf 909355) (lf 909355)) (lf 3539315)) (node (node (lf 125906229436579) (lf 117654187327542) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679437) (lf 1153029266142167052) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 999913479236878398) (lf 1859795) (lf 1859795)) (lf 16912449564))) (node (node (node (lf 13624369291) (lf 837764092583657516) (lf 13624369291) (lf 13624369291)) (node (lf 7583703057) (lf 9371981933915436531796) (lf 7583703057) (lf 7583703057)) (node (lf 121510599237843) (lf 140752387735572) (lf 121510599237843) (lf 121510599237843)) (lf 3260685)) (node (node (lf 83418980732527781374738436) (lf 113263388508236) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015911276699) (lf 124809469149206) (lf 105015911276699) (lf 105015911276699)) (node (lf 23623114832) (lf 120958896865316) (lf 23623114832) (lf 23623114832)) (lf 3408207)) (node (node (lf 34636696870935) (lf 7896044232040197341236) (lf 34636696870935) (lf 34636696870935)) (node (lf 98530627489893313900199942) (lf 140752723673156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056395) (lf 855787295641944120) (lf 2056395) (lf 2056395)) (lf 3473791)) (node (node (lf 126455112851590) (lf 138546787516470) (lf 126455112851590) (lf 126455112851590)) (node (lf 130306960629957) (lf 1153003977508569102) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248887001) (lf 140752253911108) (lf 17248887001) (lf 17248887001)) (lf 102262098051100))))))
set_option maxRecDepth 524288 in
private def p26473 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7be01981ee83d700cc0f541ed806607b21b7c03506dd0db601a836c86e700d41b94371806a0dc21bac03506e90c0e30e8302860b187418243078c3a0c1a184c61d061138c63088e308a4b141c29246378c3218da319c6190c6518c630c86309ecb18447b241fb808607ea741c0351d05196e32d800c9ee7258413d886c9ee30e6428583510bc93dbe2f280f11ed13db62be823f047a17947b5c47308ea00927b4c57d0af6020475d4f679a2a351c1658c8c883b10741a783969ecb185430b8a269ec7164c0e882489eb73d6c02284ba9ec314342be81eb04dd3d7e26a860a951b17cc2fa8a8c8a3f38f428f4f5d899a182a7adc4bb096e0d441cb4f5987b602a40404f57829e06da7aac4d109713d4e303860902a20b927a8c4850bc93d3e1e984369e9b134425d4f4b984a377c20a8dd69df7004c00a816c8ed7134c30346278c22189a369cefb0ed519ae33586d29e93179c2c786218c221882361c7550d853d1e6828c650546362a7a2c3cd1c593d0e2fe85549c5738ac19d46238c22188a74cc46709b51dde74c87769e833d046d747038eaa1c0a7a0c5111b45189e31386d29e7f129c2f24f3d80ae3cee02a81b69e7308c47814f379caa1b8238dc71b0ef21ca427d46f78dee0f923a0c7410ec61c0279ac4cd09691cee3aa873a8ce31d84338804a8e0b1c1402546af80961abc0e94f338bce163c28182c1039a14543108f318e721d8c3b74f2f9e463c843054f2d8e221a5e3b286969e571d0c3904f21829a3c823acc76d0eb2175a3d5c49f0f551a463b386908d171b14393868a9e53036408e4f27828a049a792c291052625d2366c7630d991d6e3b1875b0bad1a0e3b286828cf71d9c33d4f23829e3c8606880649e3f034c03246af8d5e19ba78ec14d1e37034c0db47058e0a19c278cc0d11e2f05340db47058ec21c12358c7610d613c560648064867338ac19c472382a20192321c4cd09cd05c62fa846709b61c8c39986db0f020bb42af864282df05c400c816e9cbb38b42f48e5c9e270a7414d8ec09e231b7437387249e1f186c2da864e9e1b185c19587309ca3394438d46418c2a0c84320470f8ec61c3a785c0d500c93c2637386dc8d9f1b3c3a1c7550e853a7e30b832b1d3d1dde3bb86d30c7b184c31e85d105d13c1e39584fc9e0b39543b44f038c2e0c7c74f4f0188ce136277fc61702c2137277ec18f03613bee3b6872a8dfb1da43bc86fc9df317cc2d7863a9def0df42954ef587a6101a779c3bf00c919ce339804a8da31c9c368466b8cd61afa750c71d0c751d262d5863a8acf1d242b346658cca1daa38ec6150eee1dec33586650ed21c7475085570c493bc61b584069ddf0b4c1a04eed8ef21c6a775c6130c813ba602e8ee780c206ba772c72b09fd3b8e2d986409c8718747214ee1867a3b7e3b5876d0dc51cc62fb863e8ccf199c3984edd81ce04ba76dc5ab0bee18ea76cc71b0cd63b5e39484fe9dab13a47114ed38982128a768c46f08e20092143c61d065e1952142c28700b60a12767c3db07b20092766c5090b6e0e4c29e4ecb843e086429041fb8a1214340fd47478ace1da43bc87469d93199c391461f8c263b1430f8ec78ed219ac38d87771c7d3b161e685b30c26171c2e4863b08ae1362761c76d0e393b061eb83d50049115e22b871c9d7f17941a9c07f06a603bc0124ebd84f6170a296c5410a593aee285850d00493ae62fa863a8df31d5437c4eb782d205ac0124eb58b861dac3b6874e9d6738a43a64eb18b4a39fa757c5ab1d5b184c31e4eab84f61712754c5070b361482753ce990eed3a963b187409d4703341444ea18c2a13642e486229d3f0a4c174463b8c2618ea74ec4d907ce1bde38d87790ded3a6e38d8e998ef21da20fcc04303f119ce3a586729d2f0d241cb4531808614c40fd4e95806608640df81ea84bf03440db4093805e097c0494e9381ca038c2f24e91852a0c0a747c5e309693a3625285e49d1714cc1dc8e749d13142429a85849d0f06fc0f44e85808a0d3c1e983949d07141c285836e9d03109c1a783949cff187411c85849cfb16dc73dc3d30b0939d60218e749cf303840854e7781c205240854e7583fa008c1cc4e73876a107c22c4e71808a0ee40324e6f84be0a2a736c5091cd7186c2f24e6985860b92733c0cb0359399601780928d5f1d9c3574e6184323982731c14d0369398602181bf03f9189e33587690c4d397e30886d30db619ac33387690e46136c26e85c91cbb155c3134e5b8c32166c3194e59878601922aac5550c4e1da433586d30eae0ba42b185d68aab15542ac85d705d21d6c3b186d69caf016426b4e558ef21b4a729ce3b09f539463bc872888af19943bd445588aa017422b4e4f871a0092726cda317960f8c6d34e4b831e36b236ac6130daa1b6c33286670ef61c8c31d855d09b9392616a833a9c8f0a541614e458a0e147a721c3070ae218da720c69b0ec21a1a71fc6130b660f3431d85cf09b11b963c1833d0cd319a43724e3d877a181a71dce290e5138e60f28e378a0e0dac2924e318bd6165c31041558c260554718866b0ed2188c2e385cb0c7e0bac71ac77b1c671db436a4e318c261b4c3bb82eb0ba218fa717c6130e361c7433586650ed21dec30f85530c7538b630a846109b138ae3708e298ef21dda0d9c5970c4906c60d8805903650f261e4837d082d) (q (ReplayFast.packedGroup 6 0x413e16a828f059d41360f282c0a097284421f8a08a0930cc432750478b4618ca822c4bf1fa1410e0bd81b0a08316dc1c98536a07f03ec41b503d83a217bc28a503b8bd2188a81cc5590c4140de0e882a4a03b165480e48ad8b1e165c456503588c2136a819c1e5058526564c7843f132940c614a8f6d1d2140be17d85e4a05b09cc2008524a0573db4184502987a63f662db8fd8a04f158426c50258b2a293a0b8c15f02e1408e2f58620a04304fc093501f83ca148280ec5971121406e28285fb0eb5406614a8304a02f08fc1834eff87fe1612194c3290526058417885651dfd40560f285249dbb17ac311412f825e3b740748304a02719c43435011823217f4769c45f1da5403e78884dca01b160c138500b85260baa72fce5f05d540260a2812ca00f032c20550058b3a07a2801c21d03fd400602d805f035d3ffe02e836e9d7f191c75f8e7e9ffb159426f4ffb80b2116a7fcc141024d3fde348866c9feb07942cf85249fe716741b84f898bd23e2474d87629c7717d4260863f065b38ec27e4155865a05527f8c23906053fbe14a85e49fdb17a42608feb8c461c1636984fc889f1c142274fe99e5216547f3cec90ee618927f2c2391d213f8e11e8fe1847e3b427efc0771cc93f760ed826c9fb705340324fd9872610c27ebc5471f0d3f562da864c9c5f38bc26c85570aba1884753863a9fa738a426c855d0c753f4629f86069f9f166c2a386310c0e122c7224fc58a8e3f127e6cec909b53f1629b853b0ad23b2e7658fc503f13f2e75386209f93070c0f34fc78e161dca7e2c1bf0a413f0e1a483949f8318847dfcf0505d53ef62da83b7078a14da7ddc46d09253ee62a485369f6f087c0fc4fb582920b927d9c1c703f13ec674982ad02153ebe76184d89f5b17a47c44fab86b61b7c0254fa98b3618c27d3c05d0369147e2a6851e86d316741b48e448cef3b2433b4fa58b36391203dc07b01553e8e30483c50c153e867ce86069f3f050c0934f9d845615427cdc4c11e0d3e662bc830689431284387871e9f2f3a4c085476d8b221db27cac1e50579379e656849f1bcd3c1e78387579d8619943ab4f938cba1a127c8c11f1f1f1a5c3304f8d89a2182a778c59d1de13e2e03d80ac8c1f12fc3074f898b2a18827c3c59d06d639127c2ce9b0c450f2621f83c89f0716547948f819d3618827bfc7030e413df62d086329ef7168427086309ef3034c0d74f778f023d8633384fe9e67034c22c4f2988ce3c861e584d89e0313841b840b1818a02c277bcf451d3b3bb474cc72909f939be11485509cbb03ec4ed4779879a13623b6c3590a251d9e2dc864c8e031c0438784a0886715dc219476586920e623b1c3cb1c591d863088f328ebf185474e45558c2215523aec5071ec105c630b81708eaf184472e451f8a0e147a3aac5f91ded0f262d883c88ea700e4794474b844e3c823a2c6131d311cde30a8f00836718440d947318c261cc2399c0cd1cdd0bb630b82ec8a27140c28940fd805203f2295c5050a55075601581d483af00ac0eb41d38056074a1aec02d06b90d6e016835a86bf00b41af408b804e022a043c027010d02260138088823f00e408f411d8072047208dc039023504060148100813b00dc04e40a1806e028204fc037013d029601b80a4814700dc05141f3807607ca0f8c03b03e10416014810483b300ac0ec41f5807607d2081c029020503fe01480fe870300f41c04383807a0e0a1bfc03d06fd0e1601e83848c7f184c31f46c18eda1b02352c76d0d491bce3b687368ceb1de433a400d8e960032375c74b0dd51aee3a586ba8cff1d2c33f46898e961a22378c74b0de5197e3b0865e8dd31d8437446b98ec21ae234dc7610d351a4e3b086928dcf1d8437846a98dce1aa2385c7330e151bee39986fa8d571ccc35546a78e661a9a2b3c7550acd1ce63aa87528d8f1d8c36347098ec61c22376c7630e711b7e36f86ec8e331b7c38c46f58dbe1bd2393c7270e891b1639386c48d7b1c9c35e46b38e4e1aca32ec7670cb9196e3b2865a8baf1d7c2eb46778eba175a33ac7570bad012e33b804a8cdf19d4025466d8cde012a330c66d00950036330800c8cc7198c006465f8cbe003232ec65d00191b7636e86e70f063ab2296c5a90a0a14b2771c6131dc50ba630b82e885e3185c17842eb8c2e0baa177c61705dd1896308862489bb185426e44d98c2a136226dc61509b5137e30a84de8a2b140c28a45178a06145a28cc5030a311076022841c9e4f01047934531843614c27bac21903f1024e06680929d97141c7654e97808a3a5a76ec0411db93a4630e8e909d0301147404e8784323a1a73bc0311ced3a2e10f8e8a9cf300c473c41fd808607f2100c04304010e660228398872f01141cb4395808a0e521cdc0450735194630d86508c9f186c32746538c36194a326c61b0c99195630d865483ff010c0ff41e9806607a2185c61d061518d630c8634812f00bc04b4095805e02520e5c50d03950d562858354822300c4088410d80620432085c031021502be01f80ae816700fc059453d8a1214f2094c041025104ae020812a825f0104097412d808204b2058c03f016102ae01f80aa815b00fc0564099805e0262087c031021d049e0208126822700c408945218a0e1482291c5070a4514ee284853a8a73142429c45378a1214da0f3c03303cd) (ReplayFast.packedGroup 6 0x92439e87cd0892162c2e2827704f61edc2d1823904e2020c89283e68e7b16ac31d877f0d861ce43bd8ec30cca442c3ef82490efa184c08c87870f1618742d0912f0fa21f5423084d909b615840a9875b051a44a4260902b0fa50926188830f0f6e1f1c13d858d1d7a171429f843d088a11243e787cd0b420f4c39e8249049a1594041840d09c21f5471687d0a25f138431b4e7d8a1239f2896ce291df144ae2a085a91d7944a63c0866709fa1f5a893c2991d260b0a890cead0abe0ba280ac27b04913af62c68ebc8e7b07340e885210fb11bee28983e50df61cf271ec375077e38f27e7c22503dd046608c87d68d83151c306411982321f7c2f485e70bd61f443ec87c70fba3f3c36087cc9f9f162471c8f871fae1edc29f87db036609ec2d48eb48d8304643ef85e70bd61f1c3ea87dd0b121f642e48f21079611243908ec90df21dcc1f281b306ae3fd43db44a39fce1de2194ce9b09b5046636087e1023215a42d085a30f9a1edc3ee84490cae1934142827b1aea115427981b082331b043f0865702320b3e85287dc82331b043f086570c6218cc3e481190f9e172482187b509e21f543e983cd09b21c8439287031e120b3c3e3830f062640543e542cf8d821f8432b85f10bde1f443ec8f7b1f9e1f341e487da82331b043f086570b9216e43b384f309da193c3da87d3063a1f5408c82cf0dae1c7c89083290fa21f2c2f8830f0f8d0b3e2e585c70b921b3438782cf09460b4c25f860aa02b3ce43db46c18d82171c2e487d51e423b243c09014a24b0f2c3ea51238b56162c22485c0a21f08c417446c18d821dec2e390158e921f72360c7cd1d861b043e891230fa91b0676187cd0b8e17242f485ed0be21f7c3ec87c70b421f5436084d9202a39142ab855d0f6e1f7429f910f0c751b063e685e90fbe16842f887c70d8238cc76185cb0b92136426d85650aae15740a99127080244a482f9124a2531f342f487df0b4217c43e385ed0fb2171c316863b0fba1dfc39c91290f6e09ec2e1853f0a420734124512983ca148413a853f04ee170a893c5cb0c6e0c3c892c7cb06420ba2891c6651c66172489287df2242168431b8f7b0c32172c2e387870f16448c3ee87cb064216ac31f82e90efe156411887390f6e0c4c3e385ef0fb2141c7c3836b0a7e17fc29285c109360774131843d1d263b042065125a2161f72891c5c70b921f742d5863b0efe1dec39c8ec322423c843e685a10c6e0c4418787b70f8e163413d85ef0b861f6429f8f86a243136427083cb0f993f862f190f11fc20c2271cc5a51c71447e1b08354a21f09ec887877ea23b0a5472382bd0292043288dc1e50b3e09b288cc6f30e9d445e1e18458a22b1244162511384ea09c40ed823b004944462a08512a21f1ce42e1510d8bee1f22885c5890c4944261b58498a03f167c80f50318c3a40c2883c5e90c4144162a58fb30a79440e22a845b019210ea090c01f0032048483d51019d2643ba830c399072a3a1483050ff828603ae09580e981d603a42f250fd80e6030c05540098012000420a809f21f70dfc346c6f50d1943e624690eea1ef11e406c8100a1eb15a42bb840a882314f42a84409882215bc20450f3880a0fc42c250f1853608f418450ef828e04320f9c52903e539ee2cf85208a370dc41b6859d1cf50fd628d83f506dd43b62b88583081943ae00f801b02e53bce0a680c51de543a61e1845aa1cf0ae408746a18dea1a8221cc479068a0d6a219c433087143962da8654a1c719bc36282808d030d6c36f8680a1c3035422d50df819e116282cc05f20b1435608d800703e1429686a90df016a034406580c51c3211142248c371afa2fc413d80692149428e03790a320f9437e7ab8f170c1543761dc839aa1b706343284f4f8b723d3a86cc05d036d435e2b48577081943563b380d308b2434e03081b6a1a33954370833aa19f16fc71350cd80c6016c22c50cb87823cca864c0d10512017c0db50c781963d5a862c48d21873a4c08650c1874a19c285fc0d508b2018c14450bd9c923b7c811c58920450ff62d1863687d70fac1fe8584a177083c0158039026a19ca85cc4810bc942de28e8370a16b03b42f250b381b203fa858c1c303d542be159810aa15b167429050ab893a135a854c0e10219429e06d817501fd429684a90a3a132022a850c41f09660e5284fc0750129427603e816ca13701a404f8089213319ec3425097869212f284ac069014102b603980c3015918f67148e550c79424e30b85cd0ace1b643bf863c8b9b17342e990919d5a38d41744e4f9ed641ec25a81251c9d423e11081eaa11b3b3c830508b844607a2844c28f05aa0a92843c0d11cc53bce01a8ef2a10b14741ba50839da2125a840cf310a2541fe2e882e8a0fb01bc04f4d69875a0e9c6b44c41805200b40158c40a0f73dac25b50798bc612da3b2c3b30ec941de12d81e88507031c14150759eee3baa839c61d052a0c242be85e4a0e3052c089506f84720c1a836cea70c4941ae26080fb08be11ea834c0cb0131419e0a0812ca0cb03f4831c6910d3141862db8584a0bf0c3c14a86330ae20c22153c5f105aa0a3c07d82a6948b10fc522505d860e15e4327505b85220baa82cc059051141563399054a0af26ac54f81d111513df67be84e4a0ab1c54264472d8e5a13f2829cf6d060541462d183110c65))) (q (q (ReplayFast.packedGroup 6 0x14bc2108396a4930a5c0124f75837e3dd278fc1411e3d3fbe30e8feea48f0a5c14c8ecea48b051c0d6520fa3a6037490752438b3618da920ce91247f15c431b522fa45e101a91ec1dd03953fce7f9840ca4773aec1a485e50536009291cc50b0a0e0dc2888c587222148de7298748a46b032c03a8e64a467023c918c23b010148be2d28e65081148b60e88cf6a0c7036483150b3826642ca915c4b3025148a61b691ff069610c2913c39523b60e62912c069244938de2ce8e36a2cf017c8b35225816e0222911c2550b0948860dd81f0a43f0edc03251d780de475a90ec413093a0e5290dc18123ad48660ca81ae8e2b10b40cc80ac899719cc38a84caa42f1bd402552159a9e0b246a35213829a0b9285ac17b035d420e8d7867d08ee02241ef836c84eb0f1490640ef81de42d2135c26b0ae209d200ac3e31aa5004600c80150022007c8415211829e135a907ce41023548360a7802e8e331c64264520b8a6607f28fcc17523f148261df8370a40f0ee41cc520583ce39d40f5520388020252900c0cb1cc947fe1a483b306d947f61de84d6a3f702fc1f18088a3f301ac04451f789da47328fac3a106fd47ce1158064a36703140da50638266418c8d951f18ade10ea8f7c069016e027a8f6c3ab0cd947ae1db8394a3d3039c09551e780e6030c04a46538b72194a860c03d2181479614a8e8ca3c7004400a80648027070c14f400f801e004c03242ab855617928f0c34b06dd477e01e83451f55477608782ad0bc9476e2db85389cef0adc73b51d980ee01e42c2514f8a3a0dba85bc3bf216d086610c914ea3af105404f51d582fa02728e9c17d20f946be01491aea3a300a409d83ad235d06860d0807aa39f030c732402f805e032c03251cd8b72195231ec321046218f28e5c4ed0ecd47262fb832505aa0ce4756442f86260ff2214c429085e16128e3c49f0239093606d82a301f9091e12385590499471601181ea9caf017472b41d7840a06ec0eb51c38456088c29051c1885a3e2a8dfc46d099a125a831d06301fd46f61d9842d1f85396606a8e58a37707f400d80aea35b01bc04e51a584da09cc06680948ceb118433a519b809a0a228c2c5a3230a15f42f08f3b2336469415f4f3b8afa46b479d51b984520a228dbc0b5051146d609991b381b2046a8d8d19d16fa0e9c5c851af8ce61a5407f51ad806600bc13951ab80d6021a847c5070a1a423a8d4c06121b13c06780836ea34f04fc06f810ca34b46840a3825f04e1468e0a381b6a343051c8cfc0cb036d46761d783ab16e91abe0dd86aea33705340db80d1019609c28ccc073015d1e2e1db878aa32f2e348cac5bf1679464e0a38112a2b704fc8ad517b8a0e14348bd51918bbe142428584b9096e107c1cb518f814e10da8c6c15f2317119c26d4e838a0e142c1b88f7b1d054626283850b09160dc23aec0550eb920d629485bf10691e2e284850b09560e623c3c7870f1601928c3c3f307760dba8c2cf3d0b460c4c79d51838292044a8c0c3bb019e0fdc22d4a7f8a0e142453e8a830a8229fa8b8c77b1c660baa79dcf3b0eba45c48bfc1b722fb45ac306516f864245ba8b8c75d1ead3cee8b8814d1e7545ee11181eaa2f30fec067845aa2ef141c2848f9ca2eb141c2848550a2e72e1c5cc849f15fd45c63ae8f16a2df0c944dd516d84560b928b5c5070a1245a6030805f0aa11d7602d80d101961d728b3c05b036d45962469070a2c71c9478482eaa2c30f3426e515f82be416a79bc3c301aa1162603c31f1e723cdc19e460f8072183c5ff4ae189921bc438a460f95c22b7c01e803b1856301c30785330c0e182425790fea2bb071c14f4e758b3e3912307c03b180e00f46158ae115be183c0fe801f038e455473a812a8c1f00f4615806300be183c61884af07320084095460f8076301c10e821f0c1d456e06f810aa2b345541568f5ca2af0d241b846eb8dd61c528aac4b10bc939d6030805f1ce9454e10e81fca2a3037c09f812aa29f06fc0f3514d8bd6179c4634303853608f4181514b8a7a3edc29b51498a4a08947224cbd8892111447f4c3f997a2ee40ba8c3ea28f16941394d0197a234041228d56a28b033406a840aa00f034c8035143819610328a0c0c500f544fe020803f035544f60688f56a277119c26f46fb86b21bea898c5f71d5944a624b8401092938be23685e48eab17d42338e2e849309243ee473d88ce44a238fc5050ea909263ea87d70492117439e87e102321c7c3e785ad088a44c43ef865720a21edc2c6827b0b8a1d3c89ccec30ef144c62c491298c422d0e74d87788e3f1cf43f081b10e3716e427982868ceb1c6c3bc42498e7a1f8412487df0b121f5489487d308ce185408c861d0c421dbc3b48eed09b2136c2b0815322621d6c14685e50afa44cc18542498faa44a43e984670c2a1cf43f081190c3a1f5c89c913120a21edc142827b168a2d0c2f2828d0eb219d43ad874f0d7e1c7c6ad82f30492169c32751398e7a44de32b87e0a2531cf43f09129226b13c40d84f618c423d843b951298e7a1f843ea912922670cbc0d851298232195432891290b72195c3e787d70fbe0f3422285890c421dc43b987030cce105c27d8377097e12d2898c5fd0f9144a62d38654a24b1dc439c85c0a21b0e4c25a473d8fae44342d5863b0ef6199488587df1d861dfc39c86c30df2) (ReplayFast.packedGroup 6 0x47d690b91f4a04f08c474f46dd8ede1da43ad8eed204d0bc636e82f0a4ff16ac93f4ffd82be3ff41784f0d8526279a2adcf0d188e1df42ad875a9e0b3c14174533b843e07fa385c70b08f53ae63a284571d7140c61879030a67316ac75c533780fe05ca623c6150c761df4623877aa59b08c42c692cca66b193c32885b909ed4cce2bc8270a66338a472a9120a3773e047a250359d3640d210dc21b2375264e4c689ab0882264a997c63d0d7d4cb615785e4827f0eec2184129827e04a2995c3930b6e452a994c4e50c6d4c9e9888950a64b032c78b4c478eb63b0c81345638c26158a2e9c6171c66174a621c0b9241d1b5e623862d1885175e22b87788b9b1b5c2e645638ac6175c3ad8f090b9b1df489045638ac61732991cdc31b6e11e4632532180d202dc045531f877212ea98ec4f10ca13b7e76f833aa5fb4bf418545d38ba61d6298dc4f1050d4c6622f8f42a62f0f4c205531587760dd2989c15f1d394c4613d8866a0cb03640999064a61f13cc8e652df80fe4b7a986d22d22953a7674e9034a617053c0da53098b6a14da983c4fd02c21cac7619034a60b0ef41ba5303887a10ca980c7390e5d4bfe02680248acf06fc13745058a0a16c41e685669e87184418f82931e85155614985e90aa94bf611c831aa59b4b3417752fb82be137a97cc5e90c22117c96e45d38ac6174c174455588be15526f6c5bf1bd94bde1858307052a0c6a97ac59d08150d76288835ca5e70ebc33848b18a8217ec29548af915e150445845558bfa1552963c15f258d4bc602180450a794bbe2c1826e8d7707c435d869c81fb036c07e5065a0ca046a23ec029005a11f2976c8eb11de410447b52dd8a0a4b72975ce9302214ba618f900aa5cf003434e52e580460d8c94e42ed89be159417652e380ea05ca970c37108114b7e0778172a5bb17e43ad52db8d66198a948c29725214b662da8538a58f11849635291846e4a42969c27b180d4ade283859f1fea4adc96952d784f60cf2868d0d120150f861f085c4a5a314949688520a5ab0d3496852d39fea407c968c3bf06d94b3e1e9840ca59b174c2b352cb9b2e0f8c5e3424b810a16641254bbf989e330c0ba8bbea153052485452c984720a5418683089fcb0c347f252c7879a137a962cc51198a05d45e043ef87de100c2c252c381064a8a960c3cb09bd4afe84c9094a57b476404a52bba34a01d413952b985a6183295bc34b0b094ad61a58372a5670ef41b8523fa47e0c22958c5470a714abe07d8c5aa55b0d2c1b652ab8a8e3f14954c5210a460ecc1a4859d06d94a9e953886e9997315c6658175178d043e0a5810ea45b01141c88024a23309ec916503d8b0e1504895911920794a9e13d89629b37366c62b84791b294a9623084dea07f40fc4d752a38b1a092a950c409081a00d4760529f8c2a11843ac529d8a4a45240f3529ba2ae102a94cc3271dd53ebe75c84671f5e1dea88ec295223a0384723908b057d447614a911d03d2017c111810d057d3f7611b8fdc93bb4a64190831f13b94a6650d832513694a5e05384328253037c09452958b1e179c28a52938b4a103a948c1db03954a2e94590f0a51f16ac13d91c8a4fb1da42af927ca51b0ee41ca528b8036007c0b65289803608dc8d25287810a2ee27e5cfcb1d59443e148910e9e7715ac79d508d8a124232727c4ef1c9d40ae30e902aa0a71874829527f8b1249fa816c59d2059477e1cf91dea3bb05248ee519b80a2466a7b6c61d1ed93dc60228f708ebf0f2c3af4e9f8bee3a7a938c3a324e1483e0be920ea3cb18748f2521b8176486a8eac06f23a9428e0cd81b0824302dc85140098176002202bc0570241408606f90208b9b156c2e652858b6a452a898c5ab2261499609b9264820b04e40824f1f80823c7a126c1390499475e05d91d6a38f04dc8e35283831e06ba8ddc0c72375426e05b909a9de708ac7794439874610e287bc13721ed07ce10581f284b7033412d525f8772497a92dc22524b50fd61e183f4a4970ee49255241861e4902919c3d7246500460838010a29f0efc8a7520b843e482a3aec56b0eb947060d191c0a1cf0524873471f8b621c7a850c3b52141425605b9094a0ef088483b501d8b124072456c58911591d4e09987528e67089c39947cb84921f2a8e7c073239d4a060a390a88c1f00dc30751578766455a8ccc0c3233146261de9188a25f16848974fc387663f0a20ec3b508393a5e1d98e969d0f00cc7434e9f86561b7474f52498532492293fcfcb2261451e0f28ff50802451a93ece5505d149ee0af84dca4f30c4c31952779e220bba93ac4571d5942462a98559212149ce27890e48e47089c391425b8442096c1455271826e0d1424f835f0dd71bac264526f8292430a856c36d215a0dc2936c3ad01821982935c0cf013149a61da841f0735499e24485e4a4cb127c06e811ea4c700e409b8670a4c339140f441d5841614440dd81d48513018c02e82888dcf13bc25d4679882a02ec33e86790dce1a0c1bf80050141497e29983969f17032421281a31f1549762b784369e5b1324796811ca10b0efc842525b8a3a07aa92cc13d0ce104161518104a4af016422c52558cf6489284fc0cf07f6427a929c075213e39947588172a4a315a42bc826ca49f034c7ab4e598452396203fc07f00fa1612926c0d308b50f7603f83dca497)) (q (ReplayFast.packedGroup 6 0x3aec73093c29f3f01040218f9ea78740847cf5187850a2cda589c2d503a22c4a579c2cb03262bca7cfcaf705962c9a4afc5070a12257c4b1854112b12da6030806305c922be5b488af0bbe141c28593f11d0648e41b78f01225e3e7c8bdc14d05ca016c78b4f9f856e180c24a4b69915e2da48c48b8b8cb22e825b4d3f30cb2181a598c5070a16461a53fca7f17512c7e1d583b116ed2c46284850d22a52bbe1cb8b7295c74fcc3034a7f966214a45c548af8a1a141c457822303d246148bd82b50cb22da2457d3d70cb24f5c53f8b1f15de3e7c8c288af04f62c4253fd3d715de3e7c3018a7f0cb24614457827b15c62c469e18b3495c746145888ae32787089c1454f9fa7ae19649f98b670c5a2e7a58fcb1f173718b432c4b1f8bbe180c2494b11856e460a577d3d727e6141c32c91850c064fd45888a83163e2df45cd8f9f08f20b841718aef27862d9a588c507154e4f549eb86590c5a4f5c32c9185116a141c5538f1701a2032c58a93df16214fd68c288b50bbe124c24b862d09c2295441b808523422ada590cba916fe144459053d7a7e6141c5d48b7f164214444ac4ebb82d205ac75d4ae395c62cea7cfcaa727ae26ba75bc14323c63e7a422c1971cc51e8e473832310891e862be85e10a1a142c3d088e70f460c7c47e8eb706154fce8bb93f180ba3c5a9f7c00f1cc94f7e28893dea7db44a41b752ff956e2d6c1f18b5e80ab1434285805525fd4fae5998b13048a2ad29f4c357092d4f9e137831896232c442888b3887ef0fdc1b753e58a12142c2578398a7c7123c5a253e1828206b29efc2451571144e9b08512854b0a441524ae395c611e459c5195a32a2e7a9eec21f03f54f6e2ef85e10bb2064c0c68f6ea7b3141c28493cd80ba4f32121c5090a16090a457c5070a1222ba5a2c3bd247109662df8b448443141c2868259044207a28cbd197173d4f5e0e888b4a7ab2c6c2888b78a7a715ec2ef85070ad6142c1dd83bd081a12541b953d18c160f1473753cf878a15429e6c05b0aa14f2e1518cfea7930f0422c503fa07e2a0a78ac3c11e294f1e6888d7d048a2fc29e2cd751a1609145f352fda5fa0c1292ec56924b948a61df9228a7870adc17251f18ad247c2704ce151866105470453c19c32383420a8c36a6074c0c2e053bf8b720f4c21d53bd809a014c22d53bb97ce33a40ba8c74a77316d497853b79e52289499c8a28a563010402284bc9d974ac42cf85471d954aa62a392a8a43f127c65c4dc1808a487a6dacdb518be11e46e0515d8ef6443e7198321221d2cbe2868201165d44b689687688ac7117c2fa85628a7b14241c985b72696179429e80e922b94ed61ed80a908754dae2c6936b20291d1e281858f0e8e3d22313c62705dd43a606790e8a7670cac89851218f021b6c14985f722414ec676487810e4a3c241908f40869f14f429c834f251949f67ba81f9043a0af2854c22503d140ce14d823d06150d961b284989f2b0c34964829520663e5471c90a89f9717542e785c9064242447e5927d0c4100c601980310581463e229918ea75f0af493782c2907309ec41c52a98b6a4c2495485388d5f00ec3574f618b1e10fc7b04f318baa137a121c3b9072d06f61068243037a074a3b6cf310ed94eb62c184069f5b13fc3698f489e633cc47d653a7864a235a7e9ceed1fa5115e7a28457274d4e4e19287309d4f3a9c775507f87a64e4a7a0ceeb0c7e157c83f47639e8233ea37bc58706b20f2c3b184490ded156e2fb855aa75716ac77553a98526406a8a5c38f2295441e2c49106a74f16cc31d5275a4ea1d129d2c65723954e8e2dc8430a74310c49cfc3b707313d862f38f608517034414551f3878647ca3afc599010a1d7a9cec4f32737195c3b3539989e61d9a9cbc46709454e5622284fe8eb30a3c2f88758a727139c20353919dd61d5c3bd538f829e01941db83c108654e363328624a717435c9c4c48b21e94e1e23684cd096d4e162e48620a707195c85246af840a1aba86ac69b0d7243529c0c06901394dfe0748126a6fb35dc62984791ad94dee18883fc9fef051c73c40db8276036c7fb53798d2a0402385cedf1e911b2638586c88cef185479484670ced4dde2338778a52b4a547988f48a6eb057c8b0537381b246ba9b8c4671e8540e6719866520723c0a1aec3ab06b94b962ce92e48cf30e8433c521b80de486a8eac0b923a900261d0800880af013c02b476d8bda1db2779c03f1de54dbe7388065007e10ca75fc61d1d7d48ee022923aa6db0cc432852a99eea4aa29b5c66b05d14da62d684450b814d9e2d485c0a6cb0d5c29f8fa4a6c73bb47a24fbf9f7e188a9b0cf310c414d7e11b81f8a5b70d241b74a53888a294a0ebc02b25b6075a168c03b00720b429abc493092a0d9c9ab535d837e496a9adc577081d4d66277910ca513076c944511583ca44547fa455b8526185c230855a947b11241f24989888a112451e45d78892262212ec5d704b94d5e0848064a6ab0d5c24c52798b4649e29a9ce4123594d4674b84969fef3fdc080534f82be402a3e1c8a302be1f0a9a6c15f25814d2e1c984bc89f7111427d425d8b663ab2127c24f04ba16127e5d0911f954d260f28ff5080209aa9a3c15f12814d1631382e8a68315a49a053438b1218829a0d0d7081e0eec22c533f81f631e299ec38d06a9485e2d585b314d5) (ReplayFast.packedGroup 6 0x142c1b7840d01a63d5c2ef9239092a15ac2bd85070a160dbc055840c82a300d42ef85070a16018402f804f00b2053c91c815106dd0d9e2be857b010200d42ef85e10bb2141c2b585090a1a142c02283b30eca3da41b7840d08a6107c1b381af024a393c9f18f6e86cf053c02b40998136002c2b9857b0a0e142428580cb044e026474b83b30eca10dc1b784ef0f1610041b381ae8133002c1fb817f0a26002c06585070a16026420090d306dd02660658f570af6089c2b9809b086a0de40658099036e0d9e01a85df00c2017c027923902a34d5c2ef8367092a051c8f1810a8133177c06585070a160dcc1b78099012a12540308063077e006408592c9161605442ef86b702be055c25c819510951ade5cb815102be055c506884b093e065457e4151973e1424286815114c1144e289800a81e7032c079451381962e74079c40101e50de6283850b0a260de411384011719144e28484131d2e10541fbc3f708022e12227cf170c190fde283850b06f30dbc030919e844f141c28583bb07ed05fe0bf8efd06f2002c1138b9c86f3002c2bd85df0a0e15ac285837927a648e41b78495249e10321bcc09b001615cc2bd8509166210dc74b837906f72e3c20a8b8686f3002c8c485091d2e177c25a828322e6141c52c8a5b06f2150452e4379801646242ef85091d2e12d42838a590a162e941df8f0114be0cd62f3858f0a250a0e0a091e8844f141c285807508023ffc90141f38a0e142473741f18bbe141c28583bf27da48220d4c5410a86113a0d0c62d09d105fe00580ab034203840bf84910af6141c2b5850b028e063c0d4836f1cce10320d4c147031e3e9a0d0c0e102fe12445ce417fa472018408641518a5207f45964087a132021a096c0dd023900c616687928017002c57280ab16fe15ec2b5803116f213a4205800b23422b92018c65700622dec2be85e11dfa06c40cd8b6d06161e82093d007036d03ce04c918509d102ae0a38f1a812706448d9400b81262ce40058b4f015606c40cd8b7a81ab06340d840ab866e2db2049c00b15e62d3a03dc0d327c100ce0c5914080173c7478b8f191672002c019867b0196031455c8ad500f601a40438175160606c40c78b7a80f7141c2868241048a422c58b403396ea030405d80bf16722b5455c809316b5002e5888b2b01562be40998b23005200ec03d866d016a03cc0198ab901aa002c5ba40d58bc2141c28680c101762ce456a822720ee024c0a68e68801700cc55c80ab00f62be459586b70dde03541e083b507862ddc5b98b7d093e07cc294800b070503560558af90d3203642f085d90a1203545bb91911ee22dcc09391c681ab02ac57c869901e6177c0a880d5093a135c8bc849881ab054485a875280f71424285839d00f603543028b7d074a2dcc1cb841f16f503561ce85e10bb214240968b7680672cac0558af902662c8c01d802901aa0534019412d874646443d140d5816a19b4069807b96662dd2019cb2b01562be40998b2301b200ec34c802900662ce406a8ad5025a2db416691b502f605fc03d8b02825b035456a80bd0cda0e7434c85e10bb21424093811d093a3dc45bd8b7303520e841bd837916ea1094427412782f6398a06ac0bd0d0a42d49c040338d0a00cc56a80b7163e4e02019c03316da03540d48b7a80672cac0558af902662c8c01d86b70d3200a416681f1236a06ec0bf8b1716062dec0198af51f16257c33640d5844e0b94141833103424b22055c685028625645b68335167203543998ab9025a2b540d380ab0032049a399c3351672089c0a180f30bc2141c28690770e6639a2096c68512b22db419a8b39115e0e740a18b2b007600a405b938102f604b42678b7702762c92457c0d5044e064c75b40d58a12142c02e80c701aa033456a8b7515724254209841515dd0cd64ac8b6d066a02d405e80b915722b54039819301550cd6595895916da050c014857316022df44578b1302762ddc0c98603025a0cd4256864c96670eb48d8860516ed256618e857312b22ce478e8b7516fe2ccc59b865500622d0619288e2966f06540d84b338b7e18045be495992b22dfa592cb230cd925661138b2b007600a4300895916fa180c1058b77027646dc3364b2384162c045be4b1f82f6421a589c03b041619b2580c60116fd2bd628382230a120e7457a8f9d16f92bd658f919d074a03546e08b7295e72bcc169913d0c192bce06891b892bf02fc5ba49598a0e14241ce88af1cde2df2457c39d163e0e949f28b728443178411082bf211d024e03980928f473dc45b947a186420c94468403180620c743d087a28f4b4f647ab403191ce1e9401888af0a0e14249e886088f4b1e9432c468ba02646b2018c5070a1a00c434590a9254e257c5a0468b80621a2c284850d040222bc2f082c112b24a9c59b8b2315e60cd24acc86f115e46849f5468b90de141c4ac88af0a1a07b458988ce80632d443d289650a1214341008031115e090418688cf05aa2d345998b25066a0bdc1038b0103262bd485e8197159e02e48ea868b05012d463d289650a0e25642c785e711fa0a4c7e087e102be252a3d2c031230a1e941878333254e461a3d2c0310f4a22bc5aa88af0c5a2d423d2c2d5119d00c65ab8333115e2d247cf857d0bc20c2401882d50f4a3aec0d840318bc215f41848b491f3e142401882bd057e)))) (q (q (ReplayFast.packedGroup 6 0x3eba349c0391f21073e0e7840e8b23074494343f79db23ca21d9c44506f73b649bb437988ce0d9e2c484a286bb178c24c42598bc6125a113c5e9263107c68b184da83ab169413741cf87a61162043c069016e021c9c041af872e12f20bfc0bd048a075435a86b10dbe19f41ae8005011505461a2804b23be1bd423b90ab06fd04161d992da81e7186430e831681bf120c2f240a38546318a04dc5910df5026605a8f57016a45fc05a8f1680e70d141bf404f8d76046a020c3a50ce500d613d92a28017002c01a8041018a0542020c035009e002c8c480c5089d00d60058041009e00d403985070a1606c41bc80410016013c04c8ac5155605d4564818f15b500d60398b312312026456280350bbe141c28591a90f4648e41b78ad708ee44a40518ad3036205ec04d8141029a2b1c56782c920c5026e56c8add0a1206dc02d80d103f62b3441a8aca80e7026403981b70bbe01840a78495247102669f18259089e01ce283850b00ba026a027c00b0a0e142c1df920906de013c24880992345013e0058041009e01cc2ff83bf0c022b3c283850b241214fc01a85df03e2125478080a315a64f7456582c711ca0cd446f40a38362064c0c693db020a144a039c0c522d606da027c041001601cc05183bf009d028e039860681370dbc04cc57b0ad6034c8a14073829e3c6c8c493e302fe00d42bd856b081a032c0a7850d0a162b7c01f8073004a06bc2ef85e10322062c078404fa2ee182a020c0410132002c02791a92471013e005857b0a0e15ac28580a3009e051c248809b06de467c206409b809e4f8c1df805d089d013e0d8850908263a5c1bd809b006a177c2f085d9032a063c08280df01e6013c7b741058bbe17842ec804d01963dba079c5e10a12104c74b837b031e177c0ca809b006a176406f8f6f00a601443c340df8bbe037c079849481bf46242bd856b0a0e142c1de836f218e1032051c00b01562cc406985df1eae125204cc0410146002c283850b01be0eec59880d3044e0dbc1ef809915761ccc84d40998776142474b87652472089c0698b31013602641b38189099a464206fc09b001600d42b9857b0bbe17842ec8509020a1a4c0228e970eca037c21b878b096607c43c94105813615cc2bd85070a12041406f84350d6e2e22082c3f701361e8c5738b890a0e142c0e78abb005204141d7857b0ae6026c21a80bb006e141c2b5850907be10349129189102a204c33e8b830a8604ec33847a3806a15cc2bd85df0bc2176428385090a16011474b83b30eca455c21b836f0f1612cc89487939dfa3dba082c09b0ae615ec2ef85070a12142c5c08e9707661d948ab843706de11dc3c584b307be2bec06f8ae9225242cc55e86950cfe489206fc5730af6142474b84370eca13bc283850b07660dbc8ab856b0922450c04c40a38082026c00585730af6141c284837701be028c082843517221ade40a86b7102504162ef85070a160eec59880d324720dbc1ef8105213605ec3c9930b09291e4e0a381050a0e142c1dd836f07be426c0bd8f788f1f04cc9b94105844e2cc456040a386ee0efc05180b701721a4c11381f31565028e1bb81050d0e1a4c59880d301461cce0bd80988d27026c39941058a0e142c1df836f07be0ddc01b809b0d2605ec84d81050e651a4e1bb809b0e662cc40698098820b089c349850b0a0e482423b83bf0a1215447ce8203044a2ad4558802b020a1bbc55693e3157d1cce2b9857b086a1f3a377c3a324b11ade2a0881681bf002c06f83f7819603cc0a8c151036d0de620081cfa3520dba06fc00b008215ec1bb8573013610f421a80df039e462477e85df096a0a0c8b9880c839f141c2bd856b0a1610340a8836f00ba4a0c5ce40df8af60ddc2b9809b087a10d4005878f006a15ac7b480df039e10340bf41cf80160ddc2bd8573013610f421a878f006a3da406f83f70bbe17842ec8f6f06f21ef406b80bb006e46240e78abf17320504283850d032a486480080d103d22cec1228b18839f11dc59b87bd0a0e204c2868aed23a2080c0e781e916390fde04d85df0f1e178401a85d91ede050491c8b451016017490c84b5101a2e64260881081bf0ddc2ef85070a164f8c06f84b9101a0fdc248923906e6202c4088ee907be13040bd909b157d0fde5cb849f15f90de62bd8573086a141c40991851032163c2f383f7028e4d842838813230a20642f3858f0afa15ac1bc43f78a0e204c8c288190bce163c3c7800b006a177c2be85e10bb215ac7b781410c421dc439d83798a32073412f826e82ff177c283850b06e60dbc1de8494813305440d6404182fe002c04c837900820966248923900ba468a0d4cba904b22e52020c00b01360de40d480410af615f404080350bbe17842ec83f701e23dbc02a8513809e06da1fbc09b06f20fdc8338195158605d457643f7835246242ef84b5166e12e20d4cb31006a15cc2bd85df0bc2141c28480451d2e1d948ab8f69086e124425980f080832abc05b802700160de45988b0723122c2401b809b006a15cc2bd85df0bc2176421a8b05082a06a402084b91ede1eac57840418af6002c5988573086a00d40208f6907ee04940d843f7961a065427b41a9960a2cc4583918916120eb42ef85070a12142c24883732412469c1ef8b0f09722bc409b849f14b206a452d437982a243642bd85070ad6) (q (ReplayFast.packedGroup 6 0x3c443a245bd803616f20fecf3d10b5071e0e381fca09715ac318503789ea377a3afc4490ebd3dc67bd8f709aa320dc54d8d51152127862fb85f30bea27827c8c4491f212e0e94b8b82a06304d4164920ea0570b2c90750278a3a3f3a675cbeb19d605d463c5015897213bc1214ae787a616dc21a4721a27e06ac06280648b7b006414f424b8e421c9437c86c31e120f9c12585bd15cd29362a08a4ca0130a3c2fb8c468b5f16bc81389ea9fff36dc98a8dbe827f041409f83749ff71dfc9d54fe38bda156a3afc4670ebd394e72993aa9fc3070c0f64f6985223da20f8c29303e13f6e7be86349f4316b42d4891a870f0e4c1c38fa09f9b46fc0828aba9f8f254422089169f4f112421f8816902320bc401844110213e7e2f685149f2b0a5c85486089f23110444b4a5f8a2221a23f2c4450fc9281e502904b1459281652f8a07088a2812679ccc719d216fc6794f8f99fa09145e64f8b8266483a7c0c5ab0d6d3dfe7148eda9ef34c7c3034f3d9e7a21ba7bbd16f12a93dc62838fa91ede139240ac15f10293dbe7d4859b0c32182c23f848b0bca4a740e185249edb0e6c26684e49ed7057c2a9400f801e478c0b94f6993020a3c4dc4f3d865621625cbce331d86057c93d84db0aca2e5a79ad0a905793cbe14a830f247d3c8e2ab85c909b13c7e2248f768e070c0c0f4468b852e07a220cc7390e0611149b4827d0832105c1d2868a9e3b0a441744f159fa61c1a369c4ff0da61892789c5e509260d5c005405fa75e017c11190c3057d3c2e02c82e49e030a740b483049da3055c76c84dc9d9f28044e5844913ed3b066c08da7058e34aa624cc5b18aa0b1c624472d83f2087410f86088c7b1c2439643e18b5608c413d83210c7a374c849874d07c1158e2f882910ac53afe0308ffa9d7b2ecc1f18c748457089411582c09d57162c22493668b3316647554ebb8b5e16ac4ad4eb7846e48f2753c3bf1ce30d341b84e69857a0a5c0fc4e67807249941d18f8e9c5703148e04b0d817e47e20c0c3251c564e4a043c181010d1a068fd83e30d010d6e374835a921709ec48547598a0e17922a9cfcd1cb1013e2e385cf1619000e31286230aa6171c7504001840e4354343809d0002000c02746138296123c8fe4129832a04a22b0c5f71cb23b24309846109b215742b08ead0eb21dea731c5470c11394672884d89cb31e04398d3ab0e62238a727c5490ed539062ea82ea9ba708c42d5827b265e4a8a6e0ce4123dd3546794815f24ed1d963b2843498c70f541aa4bc1803e079a5d4c59d0c3a1614758823f25ca00925d2c58920da4ce2123c027005609ec123447d8bd211f47e393428d7f18f435f8adc84bb0c9412e4b9986ee2aea5cbc5d505dd11f6230847c972b167c11c830d259207947ca92ba972307fc100806300460e5a380c5f906fa16c41e684670e02105a5c7cf3d1e292e2679e8eba970f3cf46e04b859e7a4e3a5c1cf3d26dd2e0679e930c96ff3cf48184b7d9e7a48b25bdcf3d1e3d2de679e924696ef3cf49244b759e7a48ea5b9cf3d1cb12db679e911296b73cf47f14b559e7a3f825a8cf3d21192d3e79e8e4e969b3cf48154b3b9e7a41ea59ccf3d20a52cde79e8f6a96673cf475f4b319e7a3db2597cf3d1edd2cae79e8f6886a73cf41a94b259e7a3cba591cf3d1e451d2e79e874a963f3cf47894b1d9e7a3b3a58ccf3d1d812c5e79e8ed096273cf473840259e7a0092032cf3d00c92c465e08d7307c635aa587c5df26aa002a586cf8509b52c262ac855f1d4e1882583c5b503f92c1679e83c11e152c0e09a811a80d301a405b8b018d0e02823a3c14b21851bbe01e86ee8c2318443a346af80561aba57ec5f524e92bee2f491ba83af00ec0eb4abfa7c62afa558c5db15612be61e19174854b17ac1524845818a211257ac14124312bce1959120869f15dc1a74af18a122cba577c3d3231d01ce1cf8072840b08149104aed88e64cf2574c0b727012b9e30b92cc83af06ec0eb4ae58aee4d0236ec6150db92b7e06592528a3748e428d4add8b1a405256cc02d23bd2b5e18f934e95ab14741a6848524112b4e2be830a959f17c4835449588da133424a4acd8ad215bc21a43c99e523dfc1e44acb82964312564c4ad20112b1e207840d07762b16064845886ff119c12e40df9e7a47ca04fc14b01be430a002c6890de2027c002837e958703648e349f98b0e16244fc435f868a0e7c1af4abf891e052c1de84d70c0a3a4c8ee90e708e642b2130d26b012a09848ec4abd807a131426091f4957711b479a47418a561d0420b4ab99e7a181c305822b1fb52ad67bb93aa9567375461184151bb92ac60a5848321852abe00e802102e52ab61d4835a9557169411d808f04dd298679e85e325624cf4012414382864dfa08ec1370239297e2248441141d296e36d8f091d921dd426f8a598aae1892506c5a304d609c40e081ea8e473cf40328723045218224afd34f1e224b02126c175049925666ee8bd907c6374a457c5e91f024a92427c02d07c60e9c7d5484b8ad215e4139483588ba3d0a40cc583081505fe1f1817e802b2ef400a8d50902b119c0f8480d8bde40da051c0a31b111ef62f287ab85523d4a3d1c175198d1e4e1518bc48f1f112470b47878ae2102a19cc32504f60ce476d47338072132a37dc5ab0b851b7e2d58ebc8d7700e43c746b78796) (ReplayFast.packedGroup 6 0x139c274848b200d1ef6514831f13dd1a061d383450d011b5e2b5857b08151afe158809e8d1b10548eb868d00e51ac615985e48d431a843588215040e3492358c6a11a26082c6a546a18412085c1098d1a8cd7349c1038d4c8b37085c979419f833e12d21c2c49f238e1a841c2451fa02e00921afc4610aa5076672b8f56836b05f483140f99c2e2fbc1f18dfe8057195c01586310ad203dc0d8402b81f2053432b8619005606c407b85690aee15cc2da86330cd606dc9e6805b200e181c272847f0f7903de326819b0c9d00ae0d88357001603e40a686570c3206d430383bf00563d4424880f71e1e3e7472d82a922d900ae07c8657036a181c77983bf27320d5c005814d0b3618640db835f016a032c06980d101ee1944787864f032a3e7474b85690af2139428e83df04de147c01580f9029a06dc06880cb0cae1ee40ec87c5041a091460284151a11083660884151ae1076628780f9029a06dc06880cb0cae181c0bd859b22da0a843db86bf0f4608340ec86ad0d621a5c33e86d7176a2fa45618be28daf05d49908c028a3f4f143c640f781f205340db80d30cae181c779939903363f5474b93c1033603e40a681b70cae032c3038fd5077e3e749cc8e9701a2034c05a802b8f9e03e47798657005603da0dac657273205342cd83bd09164844278931d1eae19347ea88450326016c02680cb0ad215e42bb8e9705ca400c3198081097a0aa415a81cb166d03e62cd86570c32182c7d1851f1d0606d4245921103623d5c1af931d01a2032c32b93a50c12064c0cd832f0c9a3f542b48579279a3a5c319851d01f106d632b860b029e18c47d485690b420414982864d0c9e3d740cd81b509ee034c0628acc8b37195c0d88efd21b5147e32b860b029e18247d186190b361944787864f0ad215dc2b985b90c6218cc565924f04be06c47ab84f1032a066405a80cb200e4f34272839b0c1e149423b847f265a3dc4120878d0792147c3dc86d70f8b2eb420a8be28f732fe420a8c708daf1b5c3d1478d97ce30bc6f18ce92776021a2cdc6570b3618c42b490a30c99166e0d886570c16053c7d186192732065c0c9819b0c9a3f542b485770ae62b2c927825f1eae02d406590071eda139423b8f5d18fe0f242cd93ba8de731645fc8c3d1876312c09a902a8b37183c3d186d717e1147e32b8fa91cb6166c335860b249e06c486493990a3e13c477e819b032a484423b84e10f1a1e8c3798be702ea33a23d1c7a317851e366378ebd11fd1bce30786d7176a2eb45e48bdd176e0b247c546d782ea33346728ce31906084c09a8345109d19ae3358e4481ef195c72d859b01ee147430491c3056a3d4a07bc6571f52396c0d8859b0a3e3aa486480f70c16122c90884f1263a193419781930af203e625e826f0bc60b0418a40f78a9e183c0d8817b1e2e18140698e131aee381c5f48c771862343407b83a1004e03e48f7820d202519ae0a68525056a45b2015c60f1f5205ec28386190a3a0d7c0158d7517ce342c63a8e03185e009c106813b07461b5a015c02b1786314c6be81751dfa331a1afc491220100ae35f820d00560eb4307817b06be19ac09d8c2b17c61b5e338868723dd1afe72d8d110dae2eec77e8175197d19ae1d6860f02f60d7c09d867124da1a1c34b8ac30cd647bc83e8bf11dfa2eda335cbff032a30da1afc17b17662fe463f91ef032a1a1c9318c3a81ef183c2878e131aee381c5f48c310742009c8f786870d061ac4374835f1bf61474686820d048a19840ec82a101ee3ed463b44fb8fba13ec3e281cd0f961afc27d81cd0f9619ac3db46bf8b561ee411886be89f71f1483b84fb0a2f1dec39844fb8a2e1fe40f287f50b0e41dc0e687c50fe617742f085e305561bcc27d85c70be617d428a87f70fe214fc820860d0fda12fc2228e5289f71bcc0f285170fea1fe43e290771d5e1dfc3c087390cce13ea28bc7dd0f8a17dc3e581e527661dfc3bd87810e761ce433387d909f710bc2ee85e10bc60aac14685030a2e138427d88270f1a207227dc587039a13ec7cf87d089f70a3429f85410c1a12fc27d87fb100e3dd48ed48078a06202c3c6880e8ff7140c40f88290f1b17b494f4517839a07842d185dd0bc2178c15582970532145c3c688030ff614fc2a0860d100e12fc27d880116a216dc9af85388ff7161c08c85148a2f161c3e285ab20ee073421785dd0bc2178c15582b309ca1fec41383cb1f5e209426691bf0c1a0d5c29f85168ff7448c224853f0c1a12fc72947c58f8a1fec7ca908b8cae49e27cac7c50ff207343e59077051a1ee4118936a8f8b17742f085e305560abc0e687cb21161f1432b8e5b1f291f1641b866b0f89422e89b92788cd708c479c866b15b9421e1b08024a0ef41dc3e546fd888a16b41e684170dfa4d0a83dc75126d141de18f87c887931f543eb87cd0f9e1f4c1e487daa0db0eec22d44a188ce12849bb441984fe1062835c27b10c13d8e2c587390df20f949b285c09d632c6475840df829a034c06f4e318a0e167c2c2480d84620a4471887691caa0ba43b786c70ee21b0c40683371ec518461e685ad0c212e3e01f8b8e84ab0954833c1c103cd414e2bd8573086914c624384e68703105490d868d0701001e0038100849f06fc2988043077e1474743824f16324782001cfd30ed2000a79ecf75043e39a23a2c15f05de))) (q (q (ReplayFast.packedGroup 6 0x3f2434580870d4225c442b88bd1186231c1b288cc8d4330fc64285bf01451a2e58f8787060d11667ab80cb00b6094c27b8195227a10f430d81c30bfe180c32b8649103e3e1c2698477161e1024876835106ae42e497b9309038e1a842918fc9101a116435d87c68a471a2c1624459838e3f24406845912e227e4603885688b3312461f82a31101094e129848d08aa2c1c0e185ff0c06135432b8253091e123422c852322660c62291c4550c3619542b986bf050a148a22cc1c30bfe094c2468459091e192422a86030bfe186c89e85239b7646545e9852313121d8c3b0cd85066e355222cc4550c361c045c682852329094e1298cf708aa1162129c65703860c6489986030cae070c18d8319052a0b0467b84550bfe186c32a90e5103e15a42b982532172391440e8e870ec133de77e865709d233da40fc319103e15f497b4cf7838617fc30186570c92186c587881f19eb1154583c84f1b75207e18c831b052a40cc97b8fef21722c1c2b88b5b1c8a207a674cb77057d32fe65f8e3099cb25e4224898299c70afc16285e104cd335e1658000908b00e44224cbf877a4ab2652c2970581292e7de8a4b2611070e0e181d8992f4cb44c942538c3603ba0f5ce7f25bd070e0f581c304a602447ab41c3a27a070a129c65709d1070e0f581c3091625cc32b84e90b4a094a5f4c05b1ead094e927840a8387134c1298f3303d618b4245847f0c362fa42d2840b0af60f5c1ea85e50386466c5bb8b1f062d070e23f857b0bca160c2d2848b04de17fc99681c322ce48125f4c1a103d51c06380809e93eb186c2848e6d0e030ac443a43998a1614242bd83990e011e2e3e684490fad1c062dc9103274514065e9827283d7094c0f5435d8f16414a132c3d32525094e0d884f30bfe44f42dc84d30caa3d5c927819701962ff421b91db1eea31120f5c5ff03d639d47e19309203e3e1c32b89f483d7195c26a860309a617fc30d913d03d619247ab8efd0362493c0ca805b009a0314065825304ca1afc3ae81071655094e30d8351261207fc129850112e60d72280cb0f03fe1c041aec873109e303447288d311be23547b088dc84a712fc1ae8499081211741298b55057e213c2808be884a7325c204825306161d8418b4c97960e09aa5b6c08f012248ba583c2c1192d07ae89e84d50c3607ac7ab80cb04ca1afc2b5857d0eba0aec137426584d630745e941eba27a134c30d8b0f04ca07ac7ab80cb12e621cc22cc84f1b7907ae866845908aa437c02685a504d625cc138840f038242e41b081eb05322db2132cb0f160e191c2ff84d306a24c2489e86570c363d5c0d8924f00b60134065818d065e07fc18b9291194a094c132932d0b0a11c458c83c9019633aa652cc4510e633ac1e44b07a27a195458390c710f52c1e32a85ff09a60d449848b0f0cae1354301861b194a098c7ab924f00b6435c65f932d055e076c2388b0702561d864278c0d11ca238446f85410ec132fe98489f5897e213c4fa4ca58caa15e42b4913d218e09ba380d0b923c20d2c58f83d70e01325e97e831694d315ac2be82728d7f1afc7cb4a4ba5b20e5401181f89313262453489890882292a60ec56b0afa09c25e9c14b1d2642bc04f49738ade403243dc569266506d658b81b4900320447d3844510010e6e1db839a90ef42e4204487582963e5a439c5a508191c065bb83168c2321d443d88770e0221ca1b2c2310c2106d61b28024810f06d42df8c1d1a06335c6d78bd3048a021a0dac973036930c66188c8599ee351c1518c4c97d3233445c88b7118245347a14a5f91a6112446e49f984f6215a4b3c967088a25ba4fac50113e3232446188bd0e022302280cbe9204617ac3b986670a02250449a8f83120d274e4fa844513ad27460f680130eb11aee35d8973a42a323235dd31104fe16fc22586ba836b30246468cc1036a31324b8c97b088a260a441c2d5110332546bf82cd1a3d20364fc880d12ea25c452f8972901b203422289d3110240f44e8480d93e226ec441880d13e9099e1339222988b15bc9774b859aaa16fc6e34a5f8a82297a35dc0a3188a1aec642405380c6014c5c28197239930c62df8c309913009458b835498ef4c042e24c6f9b0231741518cfc989705148f44c318146340a615c589224a408a5f4c91f127a25743808948976300a401680271761264e90290b117d1087610e81c6908b00f442245d7932611142eb4c0d981a363465282cb1a6530366068c97058e3222606c2c9059a3482602c2c9059a348a5ffc57127592ff62dc843708660f641cc41ed9fc207b45f4c50d0bc929365268a4a877f3044663817d1925067e0cf84b884230efc0828410841708441058cf48cff1a5433f91f88087010c0324bc9a61e19625ddcbbb1c360e947014bbb875e0e847074bb3816e02fc60646f38f721bca47fd36d11fe13da5bec27b10c92b361df8349020a151c1cb445b852e0a645bb8b7d06a9073e0e7845a958715b42bf840c94bf3d242f3908091ff16e49cc904890bf09ec42f484f997a3f1c483482580862092422c03717f920a61228a5e904f036408f43519f860e541a88498904b2ddc01281bf0585010601e804081930324836481f80a207a240ec60d09aa13340954807805a3eaa3fdc14f0fef03140db47f58fe22e9a3f9c01b24011fc630d86190cb11f162bf856d0c32) (ReplayFast.packedGroup 6 0xb1c6454c8182321f2c3ea87e10ab71f442ad87c88cff02fc33f4c7b85761c047f7856d0b024f9a639ce19219e35f2628cc3721362fc2602cfa9077a31cc9824c019bde368419b8d7c97eb37ac6cf83371af52fb60668aee97d738545f583e31bf91bee7578eb30df52f4e28585090af615cc9d04bc79bbe37b46b24bb384f6218a09cd13d1eae493c86380b5103e04e4029481f903e0e6209cc03720fa1a1c1cc859b02ea04e45e3459b98a216fc63d4139805205d409c859b17d92eae8638cea960f355c6e585bf1b7927c616284fb057d25c67ba8201052e0af20e4c013053e0724136481f998a16fc67641e383c639ea280c5870b1a21a2247ca5f09064c4413d844910b9120e6b18c0519210a261b281ee80a72fd45d58175180101464278722802f06c44b88053002e120c144814b00a20a1432685730af215a430d87010a01031e01f80c68907431c4b880530c9a005c40f887b0ae615a47ea861b13e21d1c24784830bca32ec9e68f5693e325c4029864d002e15cc0a5861b13e23262525c319062e098c160481981760304608435199660d4200bd0c7002d148e65f8e74893302f405f8d7485cb02f45d941b5a65a0d3485b8608825733bc63e817517dd005e0ec897100a619347ea87670736194430d84d5025606d400b829505ca06340b742e59032178c2bb85790ad21264245840b06aa4f245c782e4893315dc2bc8569081e2b94563836105cb01342918b76802f014c4b887670c9a04ac40c84d505ca014c4b884d50256186c32681b50bc6126452587671032134c2bb85790ad23f543048b070aa2122c71b80171f924514138481980b62062583c5770ad2103c6408ae4949744cc32844998c3625c4029864d025606d426987671faa126415482af0c1238dc2a893cd103343345e9449992e2014c328861b0c9a04ac0da82f31ef60c5a0dac5732172292a095c1b112e2014c86d8989036213544b880530ca206d424c847102561d9c7ea817b08aa065c8648f5710ee016c05a884f0c0a07fc40c41b592e2014c32685730c36120485c8b071fde4db4326829705321d9c22a85770af219447ea819721923d5c0408877009a06d49e64b07836225c4029864d0ad218c43b38651065e115418b8b06996732cc69f82cb1b3132ee2a7852505663f22658d0670b0932be1de810523c210d264cc0530c1132061b593cc9497179423f8a4a98eb46140774c73881216847d4840d07aa0dc2624c1c503f130c62df8c38985b04cc09c8c9892e325c40ec4873881243b42d2887304de0f5485b887697e71694439848b081525c64b881b097d305d45e74be782ea2f525f2c5a504e12f4e9c48ae4978332ec64985bf19652e862df8df0970b169458fc23704dd292e2b4935a92e3014c4b880f71eae03362bb856901a6032c06643519aea34fc6cc8cb306a230ba4fac2cb059a3522391cd73103202e46164351817204d400040cd86a2401a028c0cd1d4601443914971836243244c48053273225c430289f503363c3a4fac45502f63d5c0ca819900b602d40ff884f103320646b949f19f2e0ab404f4971a19225c44c4c02b09d125c602981b12732115443b496797862fcc2df8be6918f314c64085bf18e922f615b860890ef385c6bd85bf1c491afe0a58ba10d7d207e0a5861b01ee15cc35f47ab8bca1eac304481d93a208945e040c7818e1c8a00bc06523c6154400b829f0eb11a862a580648a3f4bdc18c439998e62f940ba8ce68387147c23f848b0dae179204bc2af1f91021e20584e880a706c404385b909e6014c0c6865480a7014c04381c309e6493c8e785b9086e3d3c1ed8096850f465c3a340a387a616842064053810e014c0a785ff09e616e430d80a3036e493c241805d00b60314577860317fa0e645e992d913ea39a47cb405389e6484472b80528147053c2ff808709e616e40e181b7249e44f402e80c515de180c9cd8bfd09d20a1c96c83191eea0b1435087c7014636ea350c319058a13a46dd86a1118633940af8cd2903332c46cb8d3d185a203609a8cd68fd310245a283bd01de18440b947e58ae220623c3cb451dfd1aee5a28252810f021c0ec4611881200741eb8ff28a470f5c04040a3990a16fc0518d0e880f00e46574087a18e021a129c56b0af6101a043c08704a6123c24680ab081107b62b5857b081d021e0e181ed246a021a1b2c523057d021e129808703da0354927938b0ca90d4624590d683db431c35d82530bfe3e1c30181c303da0afc5f4852283db17fc3018253010e1aec3c38f8706a211fc30d81c31eae493c0d8913d0326016c52581ff1b7a07b41b286a112ce27e47b343518bfe180c12986bb1f0e134c1a89309038612fc7ab924f227a016c0f78b851ae631bc7c786108f0f19543c3848b249e43d23c3cae501a6435a3b1cf990ca91aee2ff86570c06070c30d83192266207a043cefd010d1a2e58c90871911147e587887689ef3c04095445986063c0428f4087810e094c27b861b038617fc30186570c92207c7c384d31eae0314927913d032a016c02680cb08b211fc597852303da31bc4fc8d5288b3186c40f8f87097e2c3c2048351090242e4984852303da31bc4f8436583da30c43f287e8810f10f412984f70c36070c2ff86030cae192440f8f8708ee3d5c062913d032a016c02680cb08b211fc2458b2f0a46)) (q (ReplayFast.packedGroup 6 0x12bc321832b064211842568a108c8712bc2f4854b144a298c81d85b316121dda257c4af1535152e3ab8516895f118453884ad968640ea203caa9150228cc54c8461276213642b2855d1d3e27fa1f6ca19145a0efe382903a8657289419589ea83fb07f4206438187a62fca17ac57f25bd06be29c81ae82a30544203844514850106864804083fb0f5497041c78aee15a420690f50916139a028c5891d6a442a020c0510c8601040e3924f0351071e0208097a2d64f640db4041808217fc266809682a31124203410d8d361d4a04bc097008206c40c6810d05e9025e0d8805109ca0e040208051029e139c0db93cd018a02d402d90c7249e00ac317861902f61afc302849d07be054448883bf032a12ac7468845012e0904828878d038e1bcc0148c2d03fa1e8c4b8866b1eee112c33886610cfa1a5c3fd41fd8f9e12b42228f76812f025c29283ed0b76161417c84af0f4625c413d81fc88230a6c14b8314877f01040a882f58c0a30020a8c05109ce01040a78381036e4f34062804d218e00ac31786190d7e066c0c98411097a0efc863814f036e03140bd83df03360f14927805b17064f0462887a32776064c9e680b50c0a0bd41f68bb10a4a398463f866b185a4c44706844b02a110460158619094e1d721dfd233166e07745c242f58bc6401c56a82c1062a0bd42dd87868703014427280510082053c1df81b102f606dc06280b5218e493c30c854b0c0a398c29386bf078a12741c084110e4212ac746887325660d0c25793bb12e219e46018c3d19062ba45db4679956a30ec62c8bf90f7240c2257d077095b31b46138cad15d22f72208c381077e01040a783df00a206c40bd81b7018a0134863924f005618642a586051cc61afc1e2819b205219e42bb83d70eba129c59b93c1082231440df87a3188a217a1c0c3bf0082053c1ef8051036205ec0db80c5218e493c30c86051cc6149c35f84a9095a12bc0c985e510e64acc1a193c118a24eec3d1897115862ad45fc838118e12b0e19b8ccc956b05d45f18bad07030e841c0497198da2f740ba8ce08f471e8c62948bd99b62f5c0ba8c6690e743d4882456d8ada15fc205482789e23f521afc15f06bd0e0e1a2839f0705207e99680128cd7084c33547fb8ea6320c5868bb48d7f07b42734679899a139c63a862f081512660ba8cf2877f139c0284041a49e014426684e500821afc2568c72821b063c08640418d7e0104863896680831afc4398c7317762f0402887fb103e231c24e8499008235d41068d71182209e40bd810d077d09e63a980050d39010635f849910e631cc5dd8051103e231c5e0813300721fec1ef8029093a209c0208e1b1c1e1054034867104f219e499040418d7e1264028881f118e04cc014849d0b7e085470190c1008219f434e91f90ea633cc0bd810c90e71afc2558c72904f30c461741518c1e19c40a8868717be47bc614481f917a4592086c4a502191d061e993a28d7f0144321c62d0c851aee1938ab48c2b400c4b845058c2a1412308c2a11ed10f862c583e08b6316249b4435d86ba32fa2a7c133104d078e2a781e287b30f6457642ff85fe2cca29ec4ef0a79036e01480da891f16c43a044418c3a2dd2203ca6d08822942143cba11bc506d613181ca821b32cc0b740e58a120e5a028c1b100a2493c301860510ed014686384cd00a203945d186be81cb01442ff81b5021a465c072422d807a101a0dac61900a206d4825874683db18643a341b58c32043402885ff050d04361e0810d2499052e2ba857f08750436266805103da06d4072c14b20e204340728c7a83db133430c8747036b2d140f64139838a07041164051899a014409c80a709a206da09cd24f00a213bc09c841302f6127421984af091d0146927813900a2207c5c88139249e0144267861115861aec876840910e613440db851f063601340cd819303692e460288139249e3014204881f9c2e04ac400413980a204e4927881f0ff624462778433095e06aa40fd24f0fe204e42778051032e064c2198045094e2cbc179881f0cb2191c21b8b79062d207e0cb8433008a1fc40c98b2f05e6195c19941398ff604e22cdcddd1ae60cdc6cb4139a19617fc09c8195122104e65c890cb0bfe01440bd81ab09e212ac6408139103e0e64029859b082a05d45f04c75a566455c23984bc9723066c2ff90cb122338546bc85bf1c411d763ae85e48fd34ec47a2475d85e60cca0dac1b50582178c84b8b76891f2fbc63e8c35196e37043a9405180a206345fa436d8a662e42028c18b00a107ae30c831118e9014602884cd250101462668f5700b6431c927818d031e06240bd81eb261e439432a81ff21ae01420f5cf570bfe493c3f8805b218e06340c7818902f6196431581eb0bc2178c17d80ed25be12f43f481730af247fc00d8e45192e09bc0fc848f0e4507ae02d805d218e493c0c783dd03d60b041878313155e1fa41b690eb24c10f762198cbf1e7d07ae25f81530312063c0c6924f009a016c863817b03d6326418884a707ba07fc29b90d70907213c70a43dd8e460f74988848311b90f7622289111d3a24520f5c05d249e2abc3f4831507ba0db43ae8e7503d617942bc85bb094e09bc74a853a997f15ec2b9843698eb31d40b94cbb89de10ca659c61d205d326630e82fb17121792574c7530d3a1a245744c8b8592) (ReplayFast.packedGroup 6 0x16ba27bc6591eae016c02e8015029e1c8427b830f0c5a456c31bcbab0fad14d600a85351eae44f42ff80c5155e47ac7bb8bc71e9629aa2d7d2610513340414445359eae005402d814f00ba1c843f885af01d50bd621983b717a62abc913939f0a6a10dc2b782f4884f15d42bf8436802b493c00a4355999e316c0ba8bca802b26e47ab80150bfe02d4213818f0332065427a84131b62362c66c8ca32062307a00acf571cae005400b84f300562a4c5458aa114d64e5c428858f1f0e2a7a04fc7611b5500560ca8199031e109c89e90c71eae016c05a8e5709ea1824026817b179244bc04f8f0106060c1c83783051c8611645aa90f903f22c742b8829509160d541c7929d24c21f5c4cd8c3f118e415c98880151499027e7ab8e57225e44f43f8835d016a013402d90c7145618dc1fe92430ad232bc04f42898ff622aa04fc3e10512278404f428985121f02515c7f1091a11fc59789e19eee3ecc4cd47c1858a30fc3219057118e227c3e085bf0642275466049db9ace32b46138d93101a34ea4cdcd291a9e35fc64d880d1829231e6c483371ab118be5e28c5502ea3322213d24f084e26e45cd899b084e26e40c7819909ea0d747ab90c70f8a395c23f89db0c5e1f5c30485e5118e01348289033052a0a7417c8f6f16a24f324edc48b09d20f4c5f987e50a3d275654a815f145d231e7bb8970850f0a1c6b34499918e12644b3499b884e12340ec4427833226e44ea842713361fc438049d586ba13d24cdd13d17e9109e86389b9031e06544cd8f570bfe016c27a87f1179218ac21381ff0fae19e46658c8b11b9109e8ed85b70a6e109c6248e88933726e427a90c7031e06640ca841318fa30d45f78cb71b3e33bc6f58c2d0592266a250c5f906fa12824dcc01712a1266e05b920e9307177c9f4800a8daf002c1ab86d692232d6c18548a185120aac0f7489f9aa6369c19b8d808c87190c6a7488d983a1ac413548898bc2177c7894643979635fc7268c5b0c8633ea439c06124ad1e4e5d78793177121c6035806f175921568788307047e1a2a429c6370cb121462c49024908b0b2458147ff8ffe45e2417c88f1f2222a21b9c37506e6018c8e24801819e49ac7ef83ea8cd72004335466193c218ea0a8c1510cc1207e4ce84c11345200e75d8eea8fff0eec1da83548ffb17d42fb89de8ff722a4450889f1f02223a3f5c32102e10f861f087fc8f8328b45158983223222221f0c831105e200c1f087c08fcf119c2a947bf8f7e1fbc3f3928f1041174e14885d28f733ebc76485ab0f024e4c4de478da5ae22323c3c5ab1d711dde0a88aa283e30b8c0f8475d846e0092398c1db275d1c1696481a51fc91bce66f8c6b02ea2f6a364c56d21ea4b7a35fccf117e205d463f467998d233740ba8bd88cd73e9c404466194aa10fc538464385460914438429f945a0c8455141af9c1a389c2948d4482ff0a7c40f8b1e824f0e841d38df281f7049c0d780fb209617fc8c2800b0a0e1434268913d218e06dc927805b03f607a45cf8b3d15822e34596817f1635049e26880fb0ad615ec26784cd2472049c27245af9eee2dc20d7c4cd01f6139c5c581b109e203ec26684e7171606c42b9864d0bfe19542ef85e10bb21424286850b099e0804927819703260f740d7454b807e011421944af916a28d46038a00877f0c7c50040fb81f601044a840fb81f600ac2668041097e0efc5408a7709fa1cac203cec30cca0d7a1dfc40701f6010425f81b10e360efc7838ef714dd0efe1df8a98880f03ec01584cd008224b407d80411eca101c8e585ff208225842f4903b0ede251c23088f912b64ea4471440792c240ec3b48eed1caa251c7a2881714222b5c4ea43ed8b2a10fc369435f8c4a3c8c311425d8bee0972196cfcb06421cc49d8877b09b2199452c42a7864a26e20f8c2e100c907b67628ec70c4505567148e3e81f7133402084bf02aa1964301862d03da03ec18782a7207e26bc50082d518ad03ee0d884cd008203ec4178a2d14f607c455140fb82aa133432c81ed0c5a17fc02084bf07da03ec203854b0626010425f84af06420d7c451832d208216bc4ad432d94c60cb477144af897e12ba203c4bf080e1ffa07dc4cd008212fc07d854b9432101e27e83210cc103ee02084cd080e152c190835f134a03ec634819b18f1152e4c28a25267e13bc33c44079042101c3ff415587da05542668041097e152c18782a7854e266c4ed856185aa0602153c561105e2a4c4d589f308c217c407d82a68ac313f43948e292726238a2a5c4cd008212fc2a58a7b13ba19aa2a5c041097e152c4178a2d03e32a4c4f9832102be11840f8454b895e0c844a3835f0fb912be51289bd09fa11842fb8fd30e5112b65cb83210a2d101e190882b0fd615843fc42a78d920a9a1f6c04112c5055602084cd0d7e05545408a770657276c38e939282ab01044a884bf0082133435f815509ce190c2a591e51c45055619584ad095e0fb4428815510410cae2738407065613bc71146bf899a010425f8aa315520efc541467988c2261450885f10b6640244de466b89fa19863338e588c873c1c4a3454b95522a0454c89ad13fe0c942b044af895a17a42578feb152512be25783ed0642152a257caa3146a4c1c42a44ad90a62a845408a33260e2a62195c32b1506295c50c8a77079a3f2c9d884d88657))))) (q (q (q (ReplayFast.packedGroup 6 0x13fc397872b0df21ce45cb8085114e0f9c2ae85989127282c44988a114911b562b086d50f1a26f4448c5f50fd60c84451915d0c7d1e3678f93388dab15842fa878d1122282436a8a468f1b4ce43c1866913621fac190878c92df25bc51c844914b925be2228a4492bf16244aac4450da5244651f8fe914c5231e3a288c5887e294a3a2c45509d2385236ac2310522057c36a82ee8e0f17d44a384671fa61d143838acf14311d161488745128d22ae7148eed276e282a447c61d0a1216dc978888e84cb0dac71b826304c922a67f4898e91430a4444bc23102be0bbc788918a810b0214453488f9cfa0be45ad85e486d315341b4404f91fa25944a588cf12c6442c0af8467009e0a442f586dc90f325944a58fe9121d21d66aa83011a59077611b81dd2059056e00d801902b60442428cbb3127520be5be894690232df44514085810a2922406c5f90bfa27f23fec31b050a4a9c6ad45978b2e4e5a125c58d0462057c40883cb010a092a37dc15f079a189a04ecf9301391b7e0af86de871316dc1c48fb88dbf0c7c4af413fa56a04fa31dc1f10c15000e2fa8467000518d611593ce8c4f4ec479886308c4338cc56b45f18a7e39d2247cad714010bb6176871e82bb1f5c00ac015005605720d9cf8503650bb6795937683af390417641b382be0dfc2ab84dc82b716740ad415d83ae005438d832f02ba2a2c5508a9314d64ddc76487731dba06cc4d58fe5115105764a981d7002a1c6c0ae41d783ae254a1bfc6210ed23bb40af84dd09b615942ea862683af075c4794339820e03c20ebc01503ae13cc0ae895083af00544a88339063a16240eb829311b9075e31287691dda39540eb89410b923ff219cc9510ca22f240aec58902b9075e4a0815f0c4e24d42b2913a82bb24d44a09397122d00563eb801512a9056e1b5929c802b25441bf848f002a0c3c31a8339050a4c9c49a8295054217d42f88309060a43c4117857924fa0c74757877f0d86250475c8faf02ba056c2ab83cf0df614fc29c8867129e150468a81d715b917c60a98eb912810ce61bf80150c6a4b240a989411d7224d200ac935002a26ac2b089f2802b17c42d585f5002a1ff443c863b0efe1ce436f853f067225ba3fec5f10b564c9c8e488dc8be316ac2fa848f06fe0c4411c87fd1282119c75c815306120a3462389270be223123fec37f091e0c442d5912f12823ebc1e58906891f1ff431a89411d42254a1bfc8f312aa0dfc190880c86ff17d4190837e813717b404d437d86fa123a19cd2b906711d160af87450abe3ae2408c467269920363fe8a8b13be2a147578e3515ad0dfe31a8ead0ef638cc1bf880d02be3c32406d34705d51fee9e6855116260f0c219465389e62f2432947c1a01e2b5a3adc5fd05261d6a3d5c31120dd1d8618e872da7561e0c33492d68c6f17ac93f46358b562542318c32122e23baa29ac43d0147138405144999d921dcc885437fa5d2237214fc31706320a5c0ed82c0851312346e44015937200543028603227a493c144831d03360a7c6398a8b154629ac54985f506fd0a7e1448f57018a066c9278e57002a1814301805b17a62fb492e8ed50c6618c430c847f0f550a267ab8e57018a013402d90c7227a493c00a86050c060a7c0c784f506ba0a24179c2f307c3178c48842898512254430c83e10e0212643eb43e19ef618d4823848d09320f82144c289070213a443b895085130c6414442f385e6178456942f39fde3d4a14fc0150c0a180c89e924f18e62542144cdb11b7e373c6ad85bf053d005600a87c11eae395c02690c7249e0cbc89e8193031a066c0cb817b0a6a2f4c94b925d17da0a242ff8e8b05e613a43fd8cb7186a367c1808d4285e7187482f86330c6221d4179847f165d0a26927925d17a618247ab8e57009a016c863861d227a0a243808b9b0c6d0a2630e8b5520e60a2229ac015032e066c0c6913d0f820cbc92790c71eae013472b805b00ba18740c9817b0e5a1fc43b085ff0a6a0bcc38087d70bca11fc5d547618ec218223f8cb5315b62cfc57f830115e11d8630e87f10e021d823f8c6590c3a2d548398875051236f43148ceb10211cb600a8197033644f492790c7032605ec3f88d7d197230dc6d0860906023514745872d1eea4f045c293c7112d1fc600a87c1249e431c36b832f0c3a1fc432c47c193721f023fdc4e91af50a2632c885308fe122c7d28993141a0a223b0cb9b0ec11fc67ab8e57218e06340cd912f09c21c043b047c18666005229aced50c321f047318635208e11fc24688a10a691f062a88e5b1da916be60d8d871942355c1808d2e802b493c00a44f78bca42e423f840e860302e440642f59bd235e419b8d9c802b3d5c062805d002a13dc17a90e517f90bd62d78f57002a13dc5e98e57009a016c02e90c7227a053c3f88bc905ea1f040b583008f8303ac39042f589ee3d5c5e4913d0fe217fc00a8bd3018a431c17a8951160e1c04316876199d61f5a27bcf571cae005427b80170caa00ac5458a6b154203344289397152513de27b85af802a44f460045359b7a340441744f79eae395c026805b218e44f400a814f0fe2196429a84f702d62e24180c301061e0bec31683110e0242e40e18beb14a2293c4e2888f251e2632180c5ff225e0c0c58b8fef0bca39e418085af07fa490c45082888b5f44bc314848b04e2) (q (ReplayFast.packedGroup 6 0x1da43ba8e550cd2392446d915f137a09ec43f43ef809e1664147865700da45ec8b390c90a26186c0bd930f0caa43942b485790aee15cc0ff80eb06b606ac2d7831706360bec0b58cb307d32c5c0e58eb704c613dc30693cd22d206da1add199018a06dc7ab88730c1a43d41b5916881d70504075434fa4661b7212dcc4d177a05d4660406d851e013c2cc86570c8a19240c785130d6e186c8bd83470e0e01b42738dab1b0a317c669833727962fa412d8d5480db013c2cc864903320a3c32b8645031e144c35b917b068e0654279815d0daa01b21a3cb571692432419b8b3480db186c372861b0e0e45ec28986b7219201b425f924f1eae431c0e1805b09fa3f243958c850cca3b747b9406da1921c1c8bd85130d6e01b4900807707de43cc24d406d8c1a14fc23b83df069e184471b8793187e32141f480bd048a3dcc2ab806d10d21b4c04583350cfa0e9c1a3835a8c233f3c112859d19610d3e306853f078e0fa440e8471069d0fa671b8793187e32141228f7310d23b7419a876906ae3bb424b845d09b220421a7c3c70c1a3d947ba89d1204e0d3c441845d09360fa444f86411dba17ac3b787691dda1364499861125ba27a2372c7070a261adc91986e48e0f051c7cb46e5a2f6432436ec5130dba493c863897317e51b762d2860d0dba44a4354cb17046e1aa42c246dd84e209ac0e08b1724b6125a36ac18f1e020c0c837830708b2215458c8571047e0d84900840b200e39ca35bc31706364bf481985e1053a3ac2354c98307e20fbc24d4599809e0a3c35486510c9a0cbc0ae90a5005645ec18b85992326362c63282d51cb91aa6027828f005645ec07b819b0c7f43242cc84e717e916667af860b019a06da21fca47087e298a147c28f0ac300ac02743ed863e32f4471428f851e24f40ae8561051e18fc274845507da23140c78b8d009e186c2cc82d51b2e4c940a68f97073118fe27484550c7e25bc70a463f918e0fb65328a6f07ee2902147c15d1dba1dcc3338561051e25bc27f428f82ba3b743b986670ed23bb42f5856109fe0fb4222844914762704233828f0bfa1b721f6c91107da4ddc5234599939227b42cc89d68ac3013c329832f062e158427488e505aa45ec6c24561809e194c1978317063a104c76e87750cd2392419e833b05ba13a4042c18d032e064c6698c191886327a027c561119e158449f80850ac221e404285610d523b743b48eed009e1adc4a5918b02a6196431f87fc8d6f021418d85a5009e08e40ae85610d523b7430e86b71cfa17ac406894b08ce1b7414788e68d6f3b743b9866709fe1da477686b726ee248235bca67088a2a6a354c561010a2592027c085009e158635b8561010a26844cf871d0d511ade2b086b700062e944d246b7810a158446646a9a72625aa2b0c5610d6e17ac46c87550d511ade042856111c91aa65d289ea8c83274c4ff463fa0de066c6e64085810a0052318c18f03361eaa289c04d0a25166621f837a88bf4e4c19286e488330c8445c408588be233c22f896308be24fc22f80851296243c1fbc44907ed021622f80850b4216641d989210c624a9c1428419225e13846bc888f1dfa06540cd90331922358c1008d19059a239a318c311225e10622ccc94b08bf117c460845f1196117c04285ab11861adc45d93390f02199c27e84c10f0619a445b8325067a22fc4fc8311225d162e13d858d0b99117e22f856111b1117e22f856111c5117e2b0845f26721e043338a5f09fd117e99c87810cce1dfc36185ab0ac2162c04284ff087a111446b84e126f6236c42c88d51f5e09ec051856525850216042859913462884544815f08bd16660428599143a12b45434599810a16ac2cc897f133e2e5c3bd86408b330214318859882ab111427f872b0e523b0c0aa46318b560214148893302be18c22f7cebf1e35117e22f89e48b3315844db4265972e3b92042c085119e230c3f588b8810b09940428599146a282c45584491dad16664a5815f172e117c3958ecf09fd021613280850ac216644de878d11d116662b085f504820a443f5832126621b84394833d06760b7416d84ff09fa166406084c30f5a1ebc87145998f1a270a132c08504ca166447e45cd98ee13fa2ccc5a3083213842cc894b02be2e5c8c5872b0e4a13fc354843d02ee020c96745998b322a6c0af845f140116664a583b31241158e752855720f510662c5893084cb02142d186190ac6138489782650ac22342132c4770ac217d41ef82910fd60c8431f9091266217343bd87350dc23a94719833d0676416c17482dd05b608bc2af85650832099473e89471286251413f85ef2222150456c852a883317d4190863f0efe1fac4f5817b139a1e9c3d484188ac7158c2cc87068ac715843f583210ac6276222fc31f05aa4342125c4451381021618a8085049644bc22f89871352267440f931288bf17d422f898112fa119c260863d9fa63a6222fc7eb064238ec4cc424b88be26bc4c389a910fa092c4c8445f88be1fac4c2878d12f1117e4d2878d1315021618a8085225e117c31e858b143518f6148858b14f2225c44e458b959e130431e445f8bea162c2cc8a19144a2b3c22f8f148b33158499c877d0e122b3c4da458b8fd60c8444893ab0ac61dec8878898810b1b544498085146a222c3af8a28810b0a4404288b504623542042c4490b16) (ReplayFast.packedGroup 6 0x402786590c5a44bc12186190c52144c8d4818d03123ccc36b80ef03ba46a479986d725be459c864887b04a907760b58303166e2c6425e81dd0815095636b8aaf21d64b7c36481e70b764aac1b84037807200dc5fd42438002014c027824304ce18643168629225e01b416e840107f6152c81491672352431c8bd802f0c1a048c7a6916b0aa212dc29285e304aa2d342148317866606aa136d17b04d9090e0298b9b04850c1e2a486a085b727cc4e789e70b561bea121c04f0002099c897806d0486431c16e426d8666155a121c267225e18a430c804f000209b402bd1a922ce144c065802f1e2e015c091860d096e12ec7ad824308e614bc8ec90f30eba4802136c04f00da0b72133c0530cb108e61d683a71b6507760b483e88393360464e8d53080a305a098c15f0f86111444a40e5982a326c1808d2881b71114443409999a231740ba8bcc80033bf40cd804f00a6196430c84ef0002456c8b2809908da0392000c0530cb2000418b84e48003014c00086590c5a04c420083fb00a619648bd8199032a032c86390c901b60c1c3d58fde81b7227c0898ccf18b6326c6d18c151a9e36a46bf8039074e11e405d821301b504c602986590c5a1582089c419119d000602986590c320d6c04c819b000102668c1811320e245f4975400180023bf404c40f5a30a08e204cc0530cb218b43d58285060e08fc8bd92010c21000677e917b06b6139402986590c5218b430c8561218e183402791a922ce144c017916b02620fc41fd8401218e06540cc917b09de12740bd90c90002179425c85bd06da100c9008267039231046428c6f01ae0304441809907de0eb419b82db0d26326a000d0c92352459c289802f0262431c0ca819922f60fec200804f093a05ec44f857324662cdc11b81dd04da3a5444180f501820fbc19b8c9b182a00046944573a402006c0fc81e71106321406083ef11ae0cdc9574561a2f6155e864861081eb31346048d47191a35a401480f501760b6c3494441846e2cda202c3011a55100e29785ba87df0fbc6a3415182a21dda0cfc4cd08da067c1f4c16b08810d6e0278053099a1964236861909de0c5c8ad80e581ca12e218bc04f08da1334316912f09de46fc8bd860d159a0bee0ca84b881cb46a4383850b01c9044660c8875193d027e2369351096902168ad9165096d01b6089811120e2015a029c657009e13c403691f703264e1c04f917b00a60e4c82085ff0dcd014e02791f7031a139c8b390c923261c6c18b8193032e05ec0ff8085218e4b140298ccb1a5a0c0464f4085809e47dc27390c923261c6c18b8193032e104c278860d05f6034c0db81311b0a34b464f8d550596021217dc3170b723d3c91482fa813f013c03691f70326065c38d809e868f16842f7925c851f0c0c875406d8cae01b40c9818d065e0a3c02784f1270e464c8bd84e71756139c18b81fb09764aa48ab82fb9b6a22fa17ad38722b646fc74b8aba851f01b419781970326027e32b917b009e13c40bd8317270e464c86484e7193e317c6aa8c191b0a4f2c1808f751a5901b602784f10caa15cc2bc92730c36195c383917b2192027c03680fb03f6062418585d71d1e3a5c8df84e70cf2332c19b92c483f712ec7ad83b90c1901b627886550af20c1c0c4806c813f013c864861b09e219542b98707062e01b40c485d70c2101b69c384e7013d013e2b0815d00da07ec027828f09d20bd42798455080a385a147c15d03f601b402782f5051e0c5c027832f03f6063c201917b0c7d0a3e0ae806d03f6013c14782f5a14a232a147c15d00da07ec02784f3031e066c82e85951b62336418f815f12d908e611c85a310f625cc2c241fb809e195c00a806d009e0a3c18b832f03f60d1c98784050e890a3e0fd834709d237120fdc04f068e0a3c18b832f0636169438d90c903f60bec273917b05e90bee0b582fb065e19542b9857722ce144c87285a50472186c659917b03fe0fa20fdc32f0caa15cc2bb90e50c36175c8bd80eb03560d6c0fd428f851e0d1c027818d21ca459c141818b02f643248bd834f83fe16ba16eccd518c205d45e8428f80da43241478f3b0c5e2cd2147c04f0aae191c28983470c361c1c1a790c7051e0b721a7c04f0c361c1c036855722f6191c0cb83472192096c317834f05b918be4fc88ca8aaf0d1c02790c90ca6155c2eb917b0c21175e0659199036e05040d54595930a25fc4bd83b3130110162eb89948807144c35b4347809e13cc00a806d0cae100c1a384050da616542c4898e880b175c4b788a91349100e4d089a7135a0ecc4cb4347809e195c3228649002a144c0c786b7032a45ec036834709ce36146d58c9f059225ac4ba8fed12d10d1e027861b0a26063c35b8199068e1c1c8b386e505161844863828f851e1014201849a8c2318bc12d833706a916660ba8c5e8aaf456c0a387f7035513de19b867887df304c64a80011a3d0a3e89491d90d52480204ccd83066e36a202dc05b1e1501b6027806d0b320264147832f0cae0c5c16ec4e71b890a3e027859922f6026403690c90cae139c17a41fb89ce2b1a04cc04f0b32459c8648657051e186c0bd917b07de0c74323832f031a065c0c9831709ee2d2404c8af715a207ec59a82dd05aa000459344f7862e45ec8b390c90e0e0d3c27b8c8504b61fcc0f3434f8e0e0d3a27bcf731dba))) (q (q (ReplayFast.packedGroup 6 0x493c00041a18442002c1ab857b0ad6102c0d080010bc2141c28481b1009e0a0c31a86088507000489e80fb0a12142c9cf850d0c0a454c0d48a7f12b50886863800081032c3c72b4055857a08949e74001800202ac02a800100160d5c2bd85df0ad6142428580810c1a3c5c02e80c5200e06c465f804f072e0adc25a9151002a45cc4b78b5e8103015400583570af617642b593f30c1606c40278283081608844448080844313a42f085070a1a0bf2040c3471739015600082210c1a06c4027819500aa041c04080ab05f102062ef901480ab15f40d88199031e15ec14180810002051c02a81b685f30884305860d03620664284850b240e414c00a800b06ae0a0c2bd856b0816066c0c7857d0bc20c2c0278347171a0be45b743478bc2141c28684eb05fb46143168f348507468400042218002002c1ab857b0ad63c5c02680c50196401c77e81b11656013c15b8107265213ac5b140018bc20bf40008283036205ec027818903160b0411087f08507000417e898300160d5c2bd85df0ad614242858f1700ba03140699007197e0e5c25a81b1050600548b984e512de2e32000c0011306002c1ab857b0bc215ac1a7860d0362013c1158af9081613941a3434f85fa00044c1800b06ae15ec2b58f17200e139467542fd9dfa00042ef85e10bb206c40ca82fc80031784283850d264a182c30681b1000208ac16082bf04c607a2137c2b504dd0d1e5858ac102ea2baa007c45308a2003a18bc05702161e84473431582de42747484301a2ce07a217ec1b10a260664597408780160d5c2bd856b010d0be61f68a0685ab3dd465281f885931a7408e42c7a4ce430a076c5dd01da4cda136c6711601090e2f183ff092d08060698e7283df013c0d841eb88463cca0eec041002d072e58b8172836b169422992cf09224c5a027d17b009d067e25d80451ef22ae20c9cb310615064622c816b004905a60b4819f237d013e0c88001009e3d7430580fb1fb50646000804f0226013c0008f5d09ce3722085c10b1102326c1658d2882ff0f34457417386d6125a072c0e51ae904966538c211b1e34d41808d60822703ec30540e59ae230446b6868d198d021607280848217220416482c7190d03ce0e2856680db456c9c3806c81cb11b403640e39cfe0cca03fc46d0971015e6bf80e51a9d014e12b82690b090006029800100ae01fc32c88530c3215ac383407f80ae051c08580e3009e464c236800101e6133478940578002014c02b818f0336196403f8e4310a60ff42d0906904d901fe86480530002015c02784ef031e06640ca819b0cb218ac8bd80fb0c1a01fc8d48f33092a05ec092836d267612e42938fc51d4e044c6ee8cdd19522acc6f28dd5048603741c241138f42277408988e705aa366a092c3a70e461e847bb83af088a248203fc61922f6013c0bd937b00fe459c145903323523ccc28981f9074e1c8c1d7884f2542032c7ef802f24020c2c8b591d90bc6100c7aa407f88ea0a7407840578002014c03f865910a6168c2d0906905ba014c000807f0cb2214c09285a30b4241a40278495248646a41ba85ef22ce07bc145917b031a062c1a3817321d6190c0fc87a100ad05ce000805300fe214c32c818b068e459c2d1828b0ad20634027856b0c3203bc09285a10bde45ec0bd816b06062e041008dab0e46213c1d741258b46168483481890326390c136407fa2f6013c07d80530cb21834315851301e6000403f8125097612dc2ef817302fe0c5418b80a9085208dc5a7417f896e177c2f184bb0726459c289817b26f62cc41458429267630cc65a8d411af20c046ce41738cb218ac09284b70bbe12ec8bd91a922ce144c079817b031a062c0c892df02e643ac21081f921920e9c0bf83ae8323062c0c684b70bc612ec1c986590c5605ec18882fd02d648d41458b4f26760e9c0e583af204e05fc06981ce82ff4b3c3918a5f19163672092d1a922ce144c0798125024606240c88b7b036e00bc5c18cbf01a212c48aa82f9062205fa03fd17b009e03ec02986590c1a18ac8d491670a2603cc00084951e660fc40ee84bb096e14241c8835b0d82455c92f85e308ea01fc0f58315036a0ccc0d591e707320d3c33c41b588122ffc0da83aa83d7459c289804f26f62cc40f7858503962c648348cea80ff12dc23a85e300fe4cdc0f58b3b05fa07bc0e543f1a352459c28981230312064c0db802f1996034427b92c487df2f3c2cc8cd2875f2d044b143ab88122c645b642f9862a104417c8f59169d0e9e6b18c231b2232a41808d36869f281c190815084870eb41d08e0483f7090c0fd8e11075637d2121c3ad04850956011801f072e0184085405782a230344fd89cb12ee16444424001809e000402b834f04a905ce03a8172869f139406581b702464e1a12ac0570002014c02784e508da1964289862d270e2aec0428189032646fc1a4845904d9090e1d383af1bf107ee1d483b11bed05ce8758b3b024a05ca0eecf5b16d207ea02bc0530486013c00086590c5a015c0ee909f0a9601d40c690c7051e2d3a0eec0530486013c00086590c5a18a402b8513031a06240ee90eb031645ec8b3817b21924cac1a741dd87a605a40b58303167207741f98a6080af013c00080530cb21864314805704a90fa626884cf00c90d6e25d852f0c19099e2a38e4480af431c02b425580a6) (ReplayFast.packedGroup 6 0x13bc4fb8a6d152a0f3454a82e7106227543e04239839a0a9208bcec90d56137c0c2818707a2045c13641618cae414208cc7d502071f2c00687e10232156c08187cf001a1f843e5832d0fbe186419082490fba4eac3be877b0d9a38cc11c87d308da133414182810f8e416c0b0853d09de1f6c25b85f3022a413c3e4428184721f4c00687e10fae1f2c19093ab0ef638cc3bf87390b560cb43ef82970f924cac79c87db0f6e0c4c89787cd0f160f2c8918f630a821f6211cc00d0fc21f2c19093ab0efe1ce43bd85ab1cb23b2419687df0232119c2fa8f290ba61f343e384e1085e1edc2c6827b1ba61714041853482071f2c00687e10fae0f342d9862702ca058c1908ee30f0619a43bd8e331cb23b243c4878509b2175423582e9046208cc33186c502aa41d419e833b088e084c140400d8fba06c4006810327321f3c3eb84450faa1f243e985fd0f960a4c1be82391ef61f44260867484731f3c3eb844502321f3422a8b930ced040e006865706f900360d8800d261e1f3c3eb84f10fba111432892730fb61f243e58119063e1f546ef90cd03fe34e432b87df20721bf43a785290b6100360d8800d09e20b3c3eb400d8faa06c418e84f102f61f2c3e482930fae04643c487850fba195c3ef90390b121b2c9a193451cbe1da42b28233046a058c7768e2d09b21f4422e85cf08d62aec9c3800d0cba0ddc2118115034e1a5434286fd209e040c05287c718360ac45fb412188ce3b4c260906508f5025621f8449088a28ea03bc33d0dc61b847198e291e8100de01b8077009e066c0c78195033205ec864851322ce46a480c8095029a00bc13582b90b0902562be8069852e0af201bc04f0336063c80c80770ad6048404a819b031e459c14590690bde46a40ca819902f611dc01b8bcb1936333c60a83551a9e369c6d58d7f004e0b9406e8135091a12441098da9047239346d1926d0ce22b64403869700d236941a1921d023904860cd812109ca36aa090c04f0336063c80c80770ad50256027819b031e40648348077012a15ac1aa82ad16b204841c284f482432d640a140958336013c0c7901922ce0a2c83480770bde06640bd8413012a196430c856b06aa048415683fd028509161568487050504867268bcb199e30546a7890b0241025602790190ad636c203bc04f0336063c0ca819902f613c4279801500ee262404a41318bc6121c15f4095a2ce0a2c834809502620ae41f74131a2ce0a2c83485ef203236ec6698d55179e33fc5038245026102562bd859480ef186c2899167235243242c880cb218e02540178f17003a01e403b814722360afc671836f0bc6191424b84e51b911646864861b0a2625cc135923103b6164458b8599111a18422ccc61b055516560888d848b23186c272836d07dd16162b583548afb07e418b457b9eea39a20b0c15f02c21ed22b5c7a10ad515ce11d875c800b02ec20a80048ad7239c18f88fc854f0c8415342bd83b60af22b3c6011e79158659b83f08aaf16ac9c8454792162172297c8d511b24cac4704525908e20ec947884886fb1f7c3e987cb02321f249b887d481db17e41be4001800203b2163c001058d038e00080e280a7000402940eb800203aa286c00121fd142e00086b08a13000439845078002200227bc0010d9112e6000870088b70004659445980024af2228c00125bd113e000932c849f0004127405f8002017a214c00117510986000826088470004735441980022ac2208c001159510160008746880700049d743ff80024dfa1fec00124cd0fee0008ade87e300047f743eb800247621e4c0011f2d03be00080ee8557000415543af8002430a1d5c00122a90e5e0009158870b000471743758002449a1b6c00122010d76000906081d30004074435b800243ca1a7c00107d50bfe00082fe868f00047a8430180023a4a17ec0011d190be60008584850700042f2425382ae4582110c4011095064e14a8192813f43948fb809e83e7407c0f286010589074638f894483230c0c0c841b582be075a0d4d3930ff1052600081491f6217920d0c8252521050e000926e812f00040a14087812206d2040c3a1157901562f1845a801704dc73340018102493c040913d0016020404380010afa1784283856b0a1a431c8b3827103d20af402a40879e32181430181a90ad600042be85070a1a431c8b3827103d20882040c081012e1832040cae30c02002c2be856b1e2e3c6406582710102068459a400b810e493c00540878016431c36b850901f600047ab80c506ba0f22005c00b01a6113c005916715f1002e00580871e321832043c00b235207ca005c0970c1a181c043800100160d5c12985d911120742043c62d264a021a110c00b06ae141c590883283a3465c0058507104220cc1ac88088343002c2838ab7162a20a45b3408180160d5c2b5850d0446498202aca6900160d5c2bd856b0816141c97f8b15100a1f8c0e887ba809b0c943f740018002493c02680010bc2141c28680550c0644f40f782bd044230741804055800244f400085090a1a142c0f780550c0a454c0d491a91eae03144ad835d072e29fa02ac04d00021784283850900aa1822026c081015602041108001227a03ec0d08f570c0606c402680c51cae05ec027810716563bf40c487f08343000414187a50c11020600080fb05f206840408f5685f3)) (q (ReplayFast.packedGroup 6 0x17c475541678b3e0f4c57780f305f208bc11d82e9066a3c2445f87752045026e13d827702ce216447081e303fe069c14682910eb23adc45b8ff503ca407c96a8aab0135069e883876f0bd2162497c934511b208bc22088d3034e17fc2914167a20e1da472a87710df21dbc2f4827b0b12185c14982271e06402c117855f046a08cc0b3893910d6110495b89091192112406485f11855059e366817b0bf6406c168846108ca118c3cd89330cbe20bc22086a3256e013c0b3419d8c2e249c46e894f220e17a4149876f203611844a040a5827e09ec008804509e616e408d803f033a029442c8ecb11c2069c4698e39008d069e88587710ede1ce43638eab0a7e183480f8e7b05a608e445b40a58b72195418e80a50236186c14981a703ef04642c486250ee21da419d87391caa0b4c7818ad70c1a157c29f85c1089224120d3c58907a6167417c822f07f9067627985b90c36219c0ce844102b906764838941059e442c74d82bc827f011427985b90caa0c7421140a58b124e34371409b95de0cd2022c4f30b72195418e804500221f7c472893d052620544a44045808a47dc18e84f30b72004430d803f01360f4c5778043014a0ddc1c6813f0b4a0ef417c823b02723c942d282f9045e0ba436c874311ca25744ab85a9116104fe279871b050a3dcc18c8d5682732ddc14140f38b4a08dc17c40a589e616e4326809b15de0f4c01f91f70c364ed43a093bf034e12ec25e81dd0bfe180c1f48b37077a0a147b9813905f20fe46aa4043a6563b341c9838903ee010c0918f4c813713cc01f85b90c9a01148fb849d082605ec23a813f09c60bfc04d932b1d9a41042ff84bb034e067409191f119760c1c1be90e9016a03cc7b98cc51ad635bc607839f068a029217fc475008a0e4c04dc92f1292254c4ae82ff121a255c1e58541013511d62798045023611b455d810509d2124a022d1f7063a13cc2dc871b0c3611d4472843f007e11ec1c28abb270e0ddc1c6811501d215cc7188b7912ba004c2d485fb1cf6233429f904f0d9e14aa01fc03f008a152c9df93bc88f7186c2dc84f308ea24bc472801112921184220890d0dbe1f7a220c3d315de1104718447580223dcc4728c0710d911060f1823b046e0fa45a7443f87263f1221dc5a505f10ff67828624877b169417c823b08810ede2b39040866b0da47fa81f103ca0d8c0128b7706020b02008c3b70ca60c7408c843b0e3623dc02784f30ece16e447d910b0eea19a496b833b10b60b4c76583fd11ea14fc2ff833506ae004447484491f59004647b93b909e616e430d83d315de16941de82f911de23c411b8f9b229623b4008857288770edc08c84f30ca60c7438d85a911f623442c485fb22161dc43ba87430e7219a496b833b10b60b4c21d853f0a5617047558377087a1d04474443b8e36013c80f860d11ea005c0ee84cd0a82139c6e344239dc2442a1fed0410783005c30643bd8f32127420988f725da0e4c183812309750cfe30682d3067d0ede38d88f285ff2434224896085e30e6c86e8606859b11142d6858a85473efc2e48a5a841b0a1401842058a7a3b3482082971f6d07d632b8650826b0c3c94585a31fca4b2477d82fe8237133400b40e59ee600c601881b0814b43ec83e406f85620a0a018c17b05e2324c6be818f0336331c6b380dd01ca347416680310d0e1a6c35c8845236a08146a68c5319f20ae4023c04f023100c60bd82f1192635f40cc818f198e066c6b3803101ca34740238d77182201bc8d680a5016a206420993c91ae9011e1668c11093a04dc24f811b1ae21a7c34e86bd0d1246b4023881903ea35d4293926881cb459c0fc8d7d031e066c8198d7d0336359c8b381ff1e1e15aa018cd7d031e331c0bd82f1192603740188d77023a1a743448199182203946ba881923590436027883681cb35f40bd818f198e00c409a8d7680630bc46498d7d031e066c6b3819922ce05ec0a783b701ca034c01840e582f635f40c78199076e053c663819b05e2324c8b38d7501ca01145c384ab241a395c7408bc3021a35b41f1890317e61f947bd851f1ab5043625582a30c261a1c0868c5281cb35f40cc8d7510320bc4649818f198e03740cd8d67182205ec5a38d7101ca08341d083fd04f21a746298845157e35321dbc3c1077a0edc07243fd8d121bc48f791d700e60ff45e14031808601940188d1c826b0bc464980dd023a1a6434880d302a612fc8d480ab026a314c8598d7b26fa0fcc836420d841a06646be43fd9aea46046b643c7884a2b1209ac1350f450bc60d881951af9024e0a0809281cf039c0c48ff8854746f47e18c111032104c8e9422d81de4b8a09ad1791af5049e06c90bb05464de2087c20920a9031e0af8f6b1cb2173c2ea8ec924f615942ae82f0809712a4253847308ea12942ed84cf09a2031c07d84cd093a104c218856f0b060f4c319851b09c6385c6bd8e0b1bfe32dc1168127018201cc01686f5078e080c0258133026a31f46cf82e1021d0f1e01f80c507d1046e06e82cd02350ed60748f2686fb43841e183b526110b962368422859f16e42c4931b11e6237431287691caa2b5c08c42bd9e5224d2064c3df06ae47fc1f283c70876032421842a5865e013c5bf8014850311741f8426d942e118451141b589de09b44a092170642040c775877b1d8638cc0da426d89e2) (ReplayFast.packedGroup 6 0x1c0c20140358b56161c01a87510e9a1bb4714874927563b6c2e38515039a4a641de8619061e0a5420140358b5641ac2e1400d91f223c400688fd006a23bc0d880a511f6162430f88eb09de045c23684cd221a442c89688f6822f029447d800d11fa23b40ab8556814b003447e80a502ae045c7fd40a5806a23bc0d888f3001a23f40aa88eb09de1864052856b0666200c6f48f1f09c223a208bc03511de06c4479800d11fa16ac022815511d613bc30c82a111da045c47483d302ae4eac83a8e590f0610f4225844d0cce19a47ec84fd11ee13142f9818511ea4b5c42d842f03ca3fd41be83130441061639c87430e76161c2f6912b0a8214b4357851482af00343d088fc822f1bdc1da88f4808b011c0d84035801a23f447988f926721e04333877f0d8616ac08c804511f606c4027878d09fe13f4474843d088a130447588ed014644bc478808306263ebc42d85650069011600688fd174a23e2008c27b041900360c388eb001a47dc9d28045066100360c388eb11e623c40c287970f2a23bc23388f9001a195c47d80110b1220fc369844d08960464211910b02ae09f408b8772801b23bc0c388eb11e623c49cc883f001a23b40fa802b11f507d63ab870d20222342006c1f511d2061c4759399107e23e447888ef1ef6003488588fa83eb23e447888f307ee23ba0c3c8f311e2061c4768f451dda1ca49ca88f8830f23c447c8187107e11141e681f4830f23e422285ad11e20f340c384f115764e0c1bb88fb082e1bf437f85c92271061e47c88ef076623c20c2c8f311e2061c475818511a100363b48eed2316055c006418791f211140c3837b11dd061e47c8445079a061c278883f03eb3b440064187863a23e48e681f511d623ec1b385c908c2119c37e88ed173223ba0c2c31d261e0c8c41f40a182aa16ac19381570d76396457e844d08963b2433386ab09ba13f40c2818707a204dc26487110d06028212bc25721d90f860a0802e84730f841ab823887c316dc8a543db84760f6c17c43d9a0d608321dec849009e01321dac3cb08923d8a1cfc82f041904d67f29279065e04d21c7d2c9031a3f92025c39300950e261d683b11c0104e6289813886fb144c22043598a260ef2152c51305490d5e289857286a7144c2b041918a2606420c9c51303250d16289863a81bf144c06f41cb8a26072a19ac51307d10bce28982f2860f144c1f041f18a2607c217fc51319d10bae2898c8885d3144c34540558a260152168c51308510b3e2898b04857b144c5bc42a38a262dda017c513005d09d628982748523144c5b9428d8a262d6a13bc51316a908e62898b50846f144c5a742358a262ce2117c513166d087e2898352840b144c59241f78a262c8a0f1c5130e95075e2898b18834f144c58b40258a260092032c51300c9067630d838509cd052e0af85890c4a1da47768e5503ad05160a286570296013c1978fe5008a3e8442f891f1236014429f85410caa24642b485790a423a4415a81dd0c19052e32b804511d6195c022814b123d059e18f88d48297195c02288d5007e24520a2d0e5065e195c02288eb11aa051456b8914828b3c243ba910b123d04fe00a88408243387c90f8e0c81e7111476c9374809716dc9789041078a3b3410f804b2696051403285ff087e13340798453171e38f4881814b07b20f6c07483b5050604e4012829b0a7903ce21892970afe0ffa025d041078a3b3410f85b725e203cc03285ff0096114c92640f389523d32025c04b0865032614292a7006102961c2846d0409026e9ce80458022258438d801111f2004447187dd128e00fe18f829315ae057c151401189e616e400880450b12026c32a831d007e23744a689410526179c7e0815f0fad00fe27985b90caa0c7401f8011008a162430d80a50232108c31280f3070a09ec3b4828d1caa0322079c5890846189413d87691dda3954064829311b6463446c40c985d60ba40af822f027e2192052c4f30b72195418e803f02360044022910b0ed21dd47768e550cd207dc46d81d702be046201fc4f30b72195418e8045084613cc2dc8655063a00fc04d80450022162430d827b014a24a446b8861124e179c7a4829320721dc43b787691f821d3c37c86c71caa054c781822f0abe159409f890108920f941f385c1010614fc2a085111eb224ac8448167261222fc491838f106a04e2052c4f30b72195418e80450022162488387710ed21ce472a80a511ba0674781855f02ce155449a40a5808a004488387691caa3bb43b7870f0e1217a413d84f30b72195418e809b014a032442c80f311a63e2446d40f38a4e16e4209817b0c360f4c079813f0a5e08bc46d82e91e3a46342e881208193441c3b48e550ee21ce42c484f30b72186c7818227045e157c2b2816710a204fc0644167a082010c1c9853f014e4c0a064c7710df216240d340a5808a004488387691caa1dc439c873b0ede17a413d85b90136162430b861b014a0a4c781822f019204fc0b341a7920624dc1ac8a3c82cf059c4848f891289059e2f4901b08c2250c48285410ed904fe1e9843a819309ec435901b08c220ba052c8df10b2238488885a90a820d5c1ac85c111a610f42d2907e8137011400884f30b72186c09f827b014a473418e8767255200fc0ce809b0b12235c430892b0526059c480844922161dc437c87390192)))) (q (q (q (ReplayFast.packedGroup 6 0x1ae21e80971b86009c6328477264611e46e483f304363ffa024c0d7007a025c6e18ca300d636e424f8413004e319402480d3026600e404080671b6e2b84039408180524152035c41f1b99012603d80971b86130c024406180c23732033c3bb023d018604b8dc300c20e741d683c71b7d01860588db9018636fc0cc8efd018a3364033841321fa2f54070806100f6025c6e1802718ca00f4651811f01b204cc014803902ea01ac8d780fd06860202033c0c5012e370c01e8ca3004e319405980ad003a019c5ea8be70462038407e811f8406056c0a6806481fb036409980290072498c84140e1818a3b9a061c0971b8600f46518027084a066405683c717aa0eec1e19323026902c621681990161018604b803d1946009c63281331b6e4c8c1f1806080f7025c6e1803d19461f5c0618dcd093e36e4070802718ca1c54715807a81c300f46e68c1f1946037406181910fad03760c190a31b61030e04b8dc3007a328c0138c6501b204cc02480c301ba080c06b84c70e261a4408082a12425037602480971b8600f4651802718ca04cc01487328187012404b8dc3007a328c0138c65026600a401c84cb1b16025c6e1803d1946009c632813302b636dc99184c70e221c4c34b86910a9e0b5c87b4049812e370c01e8ca3004e319406c813300920eb41d483b10746030c6df8db71b9e36e406f8d8b01ba047c34f86d101c23d1c16f40e1a29e0fcc6e440dd807a328c5b582cb02fe34c204bcdcd1dfa33640138c650232431c5f3400587420012013c129007a328c0708cd9234602d40628c1f02fa4d4c0708cd92346034401880c5183e03f46e1803d194605f406e811d23aa468c0658bd5012e038466c80b501a200c40628c1f004e03f46e183ad0432104c20a8db91f8636dc1f1805d072a0d0c01e8ca302fa21c434386850dd219ec55691fb098204fa10cc03d194605f406e91d30d0e1a6c93191c7042a081c6dc81cb9b9e3a2c69840e1839603847fb8dcd21460c5204bc1b1012e072e0c78dcc812f336404b80d788ee022204bc0d71b6e00f465180dd01fa370c1d48137093a025c79640fd851203f2094c0ab1b7d03f65b5840481af37242488b6b06d9025e01e8ca302f605f492280c5183d02266e48f7d09cd00f601e8dcc80f72f9c66c403d832a2b240ca803d046a2f5405f807b1b7d00f601e823517a900f604b8d8b1b8604f4073824919b205040ca803d1b7212cc110922b0252008406b8c65214236fc044806107c636dc0e5815b235d02260138d8b1b8604f423b9323039646f40ad91ff183e19b41ef9254807b039c66c806b004e025c6c58dc3027a09240ca803d0746093c37786730cde19f434a87272356022412083df04fa11dc8108c652646093407e8d05054242141b982191b9e143c69885290a8909f604b8d8b1b8604f41d18027007a093c339869501ce33640ca90a720423192127c0e719b201ac12480971b1605040ca8213042e40840ad8d5b1b9e08c41488dbe812f06545b58096849306548108c6519b22f9c11ac0cb15e908c66db93230d01083e120801082b7362c107815b1a0908861d680c3214236fa10dce5b09d504d66db92710072373c6db849f026e0e9457081351ab60e94013838300e6149c2948543082634c482a821b016e307a09ac3a5004e02f409a41cd83ae4bd20adcd8b16d6082410982171a62356c6e7824f0042056a0e5c03d0c1e46f46dc41c585723ed20add35d216e093c14c8107057d030e1d183a91b720d246db40618cfe429a02ccf8702b60dac02c85db092e0f142ee85750c3a0714270859d22920f4c30291bf09aa07d40329317018610d490392e506320afa02cc15b038a13842ce8e3707a607340308059008a077c0f884d502e6072c09882210b720be411f8318844301140e6806100b207c40e284d50c16138432c41cd86d616747c39149039a07d61e1845300c907362ce836b22923e1c98b854d005d056e2ce836b22923e1c0ad83c308a6051c032415b86d616748a4931702b63e1c065854d27dd056e02c810902b639920e2c59d06d645247c383d3081e3bd40678e6507864fbc00d84d5253a042424d4191893a04fa0bfc34924960fd49058533038a107417c414b8fae013c4a8814b001a0a941f8832f0e36254c2368193122e25042c4817f124d052e3eb804f11ba0c7c0c88953029625020c8c8dd09e2195c845939b104e219c48b894f0462163479c86d90a0a25020bfc15302fd061e95f9320830b0ab4306404389de0e4c94b804282af0a541c241559e02064209ac21520a9040e1b083568193196406440af88c24bea052c1ab018a02ba050c471053a0a0a02fc24907e2013a026c04f049100d601a8047061e09dc1f84035925a00d449281ef020500d601a8925026a3f94964831d02a624c41408552806b013402f8035014a017c01a80a10f7d045e31680308143249402f8035124e028429240a5809e1efa02fc03503de208a01ac925006a24c414a805f02a64e9c30c855308ba1d6202fc30f052a0c1418e872d10c100d64928035052a0c3c4348a7d00be054c3b0830480bf0a54187878714e60fc411a845d063a154a01ac035009b195c1ec40359262249c2878035009a1e0c33487810cce14fc27e84ff097e16fc9d3833e809b16ac30c93ab1db64a6418e8849009a013c187829500be) (ReplayFast.packedGroup 6 0xc4c2178055015a139202ac313057e178c05481e50c3210bc04080b9011e1004048806700aa0cd4631860d22d22c4a05cc42f09c20c4c15f85e30152079430c8081001e168c43d80b9081621cc1678f370c1902e68ab80b9099e07da05cc2fb096901260f286190626018c21785a321f2142c30681311d4e08bc02484e510e6023c20540a98c3210bc189808110963a8c928408183c20dd492882c5045243e430640638046006c033400fa4f20c4c00783b70c29003e2779279062610bc2d18619001e407c02184e100c6183420282c503c20cd4048845325364a5a031c42f09de18642d1831324f2003c80f80432522180c05c8236808718642728fcd099a06141c2400fa5223b3427786010bfe010a003d279062610bc2d18619000e13bc00786010bfe3cf47669291008708dc00e80a907b608ec02181e5228e445496840438102018c0bf400fa4f2195c00383130c32410430a9291001e18342668405008627c2007d279000e13bc21785a30c32180c17082e3046e02a41ed813308422aec272800f246504ce189842f0c3205d405cc08f1e3221ec13580b9055502b601b8fcc800f04cc93c8657062610bc24e85a3048218640be845509ca4a2423b846d099a0e142b583331bb6001c88a860d1f6e34cc05681e10a1609640c185bb042102b66c68209027a11dc15082c51a0e12440dd81d31ba21ad41d48718800f376c15082410c020b8415682ab203e37840fc8c671a0e02b4105813b000e13220bfce6f0aa20784928417d82661864189842f09c206b40be92790cae168c2b5833302a205fc0c885bb08a20be405c823b00ce06fc1558da7062610bc85f87ff04d506fe18986190c1a27c402993cd222e22f20bfc4cf02fd06b614b8508832310bc270817d24f20c4c2d186190306180417081f90a7214ec1c8838b22ae019c0f8808f228a21ea0c1c60d0a9205fe7998da682a318641b64133a4f2195c217809509c20544222800d026605f621784e124f20c4c30c934903e641641d74151885e49e432b809509c2054451a817d1421054621792790cae02542708151105605fc41b4151885e49e432b809509c205440c18a8315364b1c3928f09091d060e2218447048212b43d789250f5a0c8477180770f021e0c333866909fa0cec262821321c5025604a8a0682ff205c3f4882082fb286451284570bee26f20a8ca71142212b4531413382a204cc4904151901e206c40587ed1fc6204a099c321018e245204ac09502a212b40994167828e469c940872082470aa4305411f82ce0032075c2a70f79029e9658d9481270c4c4f840898c4618942e485cb0ab2296c177407b81262dec0ca8427024603aa021d167235213bc0b687f50086024c0914043a2ce13bc8d4816d008607fc3fa817b270e047c7ab913d014e01ec14a8333062e180c044411f89de1fd49c3836d02fa41e4053811e82db2dec927907900c1048e65d838d09de12c409183ab031204e401782bd02d905f665d84ef009e1fd40be81751e9e05fc01a83330ad636b20bfc4e70cb24e1c2368f5d070e0e5c0b9417d89de497404d88531b9105d627787f509ca4e1c09181b709de03140659297071a13949c3838501ce0af4151816d886e15e47ac415b831a36b20a6d20120d2006c80283ea829715e42b4826f04e104fe1548282826b20bc95387e710a100d60d8804f006a49040c68f2e806b04d40d8804f031a4b2414a8309047e00d4878832f063a0d4c14280151aae214471d92a6826b06c40278e91052a01847f290190b0615e478083fb0606055409a828d0c320a0a09ad11d09ca0d8c0e641338cd61f5a094c0fd03ea3bc2030c0d301560182093c583047e08f4175411f83e20afa08ec0cb08b1041618c8026807b053401e40078e2e1c4c3598691000e074a07fc371225e0dba06ac5a503f900f6027803c816f06c405b92c9008d02de06a80b720de3f9403a8ff1053a011c0b640e1844a09d205bc0b701fe0382056c1fb020a02b207fc87b2266195207ecf8706d61674778840f0786437a07ac38505621252072c507081d038632c802681bb026c0d840599fae0162025c39300961b9a06bc28501c9030e30b875a817f026c41e40b98bb60d6205bc61d01e902ce1ea911e8163052c0ae40ad87460e22050c61d014102068b487fa80f70bf41ee405380a6338a039c1d705a101ae26984d500c9019e1518139070a142411740619e2e0afa024c46d075d00f602d81ac804f009c05a8b6b007a307c05d80b7017236fc5ea8d5b1b9a01248d481ea8093141c1308251069d00f601e90fd0332373201ec02717aa02fc6df8dcd033210947748ac4804f01ec04b8dc3009213046e68061183e00f4651802718ca03640d8817b031e04749a98cd8809300f4651802718ca03640998067012e370c01e8ca300d6127c6dc80491b7e0eb40138c65026600a401c86950ce601cc6c581270412085c6828d311b9e06fc9054073807a328c01c802718ca00a409980971b8601246df83ad0d2a19cc035849f1b72127478c8031042a081c0e5406b812e370c6e68061183e00f4651802718ca0364035868f0d2e037408e406b807a328c0138c6502660364033c0ff02020a840f740499b9a01241008db88093012404b8dc3007a328c0138c65026600e41d1849f00d6020406980671b6e11541ef86eb0871)) (q (ReplayFast.packedGroup 6 0x65471140678c16037c303403580ee284450e8a250bce163c39e402b8176180430181b10242069409d8645001213c430d815305c20b4c7c3824502ba060c0c2813f08ba00ac01a910b01021dd201ac02b0316136c03382cd0069062e39280818cd20642015c18b115a02042c9802a8317062c3718191868204cc41783290015062e761866509b6189402a418583060a3c0f48e470586090c22841839fca1694228417f87e211b405d417d888a047a0bac0bb2252002200fc01b003e0682064cc231bca37540028ca8800f001c0644171800e06720b6c007053d058600381c682b7001c5254151800e147a09dc007179104d600385308267001c7b94125800e2a32090c0070cb1045e0038318820b001c4a440ff800e2572071c0071279036e0038a1281af001c55040c7800e287a05dc00709cd02e60038a26816f001c47240af800e280a056c00712a502a6003891e8147001c4b24095800e28da049c007151d02060038aa480f7001c4b04079800e2aa203bc0071465019e0038a6480c7001c54e4055800e2a62025c00709c50126003886c806b001c452402b800e22ca002c49f0009002600384e8800b001400482c88053001c18d4021800e041200ec0070cb2035a005c8ad0c49001e0228007061e046401a81b0800f00ac199802b001600748b38007051615ac6b2400b803a002c024811922ce001c14581b11dfa13c4277804b00aa00840148d5f198601dc222815f14cd008602a801d000e002c0d884f1004201dc257402180420efa02ac01d001606c42788055146a117c4de4055803a459c003828b001606c4278804b09de01240148d5f01b6357c96b84450dc226cc7bf8a148097002c0d884f1036a28bc22f89ba8053002c0d884f10ad5008608c84ad01d5007608c8007005615ac953882f018e0032005c01d0096002a00ec02b0665002e005802b023206c40ae804902f6459c003828b2352007481b8d65012a03040108c25005231ac02a8189155e32ac6f4839509c2375c7a5921102b60e8413c862d024101560d583e10de500a68b391a90362059c2708de8804304640d88007239e03140c591a30de50076005802b023206c48b38007051646a4022807b1aca04d40a981ab0e42473c0a386f2801700ac08c81b10092459c003828b2352186477e819b09ea002c90890c7014615ac00e8bbf0822358a005c00b0c320db4025811922ce46a40a3802f0362066c01584f50092028c01b801d22ce001c14581171ac500760158119000e151c9538851105e05c4010400b836206540cd802b03323bf4024817b22ce001c14591a90c320154834920101963f7c2d0801d00363c5c1ae81f90ad60494005802909c20e9a014c119036205740038851098220bc01592a700c612b450c400b9986323c6278d17181635746af8d49005208244fa80bb0015018e003906b0982214202ac1190362066c77e804b0cf225c43168354809700ac2b5404981a63c5c2f785a122ce46a45bd80ab249e3ccc0d88045000e1864024805509de012c83c84b70dce18340b68551058211cc925862d0a3a141c0e74055836246a4799809b087a057402a84ff0cce15ac72c40558362001c8d48f330136057421e805500c628d44458a21145209ec2c684670b9a13fc2ae8e5080c7001c0318a9b25a6229a031c11909fe18843954055823206c48d48f330136057421e89bf04ca27ba024c0d31e2e493c3054035806a3bf40cd901880870c944f1402188ce0f2c3dc8f20801f157439b40078232001c1888042800f0124199856b001e0c4c0038e4b02dd003e003804702dd001e0d88055009e49e4189800f22ce46a402480070b4618648648fdd00420b8c3008f170a1a00bc199901f018a25cc13592310e420aac01b81a71ce2401a010c1b100aa013c189800f009200842b5833300c6431c1aa406383620154027831300420afc14c8049001e0ccc2b5927903e6168c8648fdd000e459c8d486190c1a154411c84f51b5900860d88055009e4324189842f2352168c8d080ab04e209ac0f2806309c21f94877802101fd018e0a381b7018a168c0d88055009e0c4c86491a104e208ec4b9887b0156003c0248007006e10dc1999151014901560d885a30c32011c217831321923f7402a84e500c609c4135823b09f6069c1414063a2ce46a401791a105c6024a02ac007001e06c4023842f09c20c4c2d190c91fba49e48b391a90092186419981f902a2024c17186011e2e143401780d3018a1c845f2887b12e613d43f285390ec9003e0d883110c62003a009c30100260a0a024c657211605840038119009e23fa021c1b1009e1c1401a400fa19202da003c04503620c4c21785a30c32018c00780070b06010c033822f06960f5414184e5234a0acc8df40438b060c4c21785a30c32007403c83d704e6139423684cd070a0aac285860d229e0962007d2c902d60d4a003d2790cae10bc18980070fae003c0248601203e01542d38081036a010c21784e1124e1f5c93c865701522a544fb8a6d15ae3c4496340a98fae0b6c3eb842f09c2249c74f8af30aca3b2405789408103186451789bb1446283c12e845d04da0a0c89782ad0159015693c80070cae0c4c2d180548093001c18992790cae168c024805581c600347bb81b51b590126007861901520154180804880ab02a40f280070fae) (ReplayFast.packedGroup 6 0xc4a3807b008604ea032c02d150629540098aa680b3004c80e402d8362251c02c802d00f60cb44b1405980f640ec3b48eed0136251c7a2891c805b0164821807b0bd200b44268a250136188c50893630ed100b602c802d02a606c403d85e90c461da4776832f013601941f8819308ba251c03d89510ef23e6c52e4065809e01ec2f486230ed23bb404d882b08c21de440b4059805a054c821807b0bd2048431180270ed238a40068843024201ec2f4847700b206a402780bb061a0a141cf80310eaa00144284059800e4b24086402d80f617a44a390350c45004e02280131c6e38e401d802d090e0aec285861b01262d92016ce3900b2004c7c38fd721ba00b40098e390c36024c3fa402d805a01940368e3703be3e1c112836b00e6125c05982ab089e01ac04680ea80e70da401d8e39005a38dc0ef81a7011a07c408b813080db38dc0ef836b0b3a13dc0e6856d053211c407480f080cb3e1c1e180c31e6500ee71b81df1f0e08941b5859d0076442424d847103ae3bc420780cf00d500ee71b81df1f0e0894083810903ae04a2016cfd700263e1c71c805921ba0a5430e8e3703be0dac2ce80a107e2075c09382e905f200b415a80fd08fe182c0908647061605ac0d8402d9c6e077c7eb80131f0e38e402c90dd01420ba41b581d707e2167413b8075081e073406f81308027004c30e815700261874236836b237e0e141e4806d0142052414d8f8d00e619140904013805a11b41b58e37099a46fc7dd915b010a004c03f861b0076011c27c8087248900ee7eb8e371f0e08940f3805904a900b6236836b1c6e00b428591be805b0dac2ce82671c6e398424e8e371f0e08941b58477099a46fc1b4810905720aec0328b4b16ba2d8459480b5005a04f41d4803b021d03360d8804f09e201c40bf8285026635e2026c04d019a193c2dc8913009a033449d804d019a038c49a85891266040406b404d819a193c2dc8f0f01f2005c026894f122e3f4438f873f1d864ddc4a0404d809a033407c80171e1e181c29f80ed026e03fa076c44501da158c38f404d809a033407c80170c9e16e4787861b05e2182c08f850d1bce3762026c0cd01f2005c32785b90b4e4cd40928445015224542c48fd1027e1d3c2e1804d0c9e16e47f2885e827f101c0544125819a03e400b864f0b72169c78781250b1204dc48a8fd10b82101c3a741379fa216242d887510e9e3a9408081d0824b03fc0548105079a3f4407640f98c9e16e4787895b123a251c250904505d9035e3959394819b44d432840c1a1ca47dc7ad409786ae2f92049c05909e901e675d866080b704dc42c4055a49e06c4301805501f6025a02ac15d0c0a180c0ec876b03c6015402d8903019a0b4c863807914aa06044e34079806212fc13d8967121e00c42fa923718e611142df8199030e30e202dc14f027e033402a860300f2016c2b580091bd501e602a86030c0a016c03c90c722ce0bcc22d8009090203e203cc15508de0fc48bd4055829e04fc02a80cd0c06181402d876b03c60a1c8bd856b10ee11fc1f84055819a029c301860500aa076472790c702c214dc7428bf3004218740e1829501810156066895b097e052c02a90c700f22a8c54880071fda0e0454140799df21dec203894680ab01e4049812501ae0154233863c8297256c3018605073613d45d381af043a029c0a790c7038604fe72b81b6819b180c07b857900b619440c7814f23523c5c12f90c709ae033408c8037009e052c0a8405b8c06025c07d8f171cae428c02d8ba7027e11fc71141598446071209dc4070a2d04de192886e822b045408b412d8e4a1dd41af411587e200a2080cec30cca4e143bc40899d36022207ac3f1051a02ea075c025020e0bfa068c2b503a9030e71c80588183001c040839f050a00c442880c10c5d02f614c829705460d24174408b976604cc4178fe7231501c61978fe5009d018e14c8338802320b454a81b10022018c03880bb02420342038c1210022018c0d8804f0116009c5d180f480c701c454b8a890362013c5ca8a292352018c4f78227124a2a6c0908e3901162924926878e80e306c402782a100c62a244f78011071e28a411380708023229c090801080e328a40318f490eea19a43b986a70ed239543b8873b0ede163c2f385030f621ecc4f780eb1e064ba4061833d067601c4119815908d2084c16c865d0cb61a3c3568101037a05e494a8519017a47b2045c1b1009e0a8403180270176002423b83df022a09041868e39152e140c2f38f490ede1da43b987751caa1a9c334812d151228a43d887b313de03ac78192e901860cf419d80710466056423482d90cbe196c33e868f020205e405e808a825b009c08982d301d61c2a08ac8a7002309040088a9a81a3009c002c0fb000a3872053d1a31cae123405387f509723712053c1150242005c30d80a70c26468c06580d31cae123420481b1097200dc40440a7a346045472b848d0c06184c06880cb01a62c440538337025a032c06981b103362562096d1a31cae123430980cb01a62faa08ac115091a2e8c25c8026822b395c8d140c18bd61d5201ec2b700790206099820c800b181c03b811502f602040688229033e13bc0cc8f37040a0ee47058c35000a385a040c077026e12740bd80310c16037c70b80c11c4606640c78c3519de4d4c0964077996e))) (q (q (ReplayFast.packedGroup 6 0x5600580070242003408982d31dbe442a006c1b1001a02bc0a9804f02260b4c19d86e31c664ba404a82f702fe37aa006c0af063e06c404a804f02fe0012003c0070146001c00b800f02a6026c05880b7001a031c06d83b30171003697486db01523b248b08104800f054c2c480150c4a1da43b98e550cce001c0078017013600349ca88d4801b4ba400640078362162431287691caa3bb40a9801123162794974800714410076027817b0026062401991670242162431287750cd215ac8648423067609fc16982d513b5005600a81b0802f003c0b74013801639dc009801d001e005a00ec013001639dc00b800b022e011415880131cee186c306828302de026c022928105ca0424244846f1fea43ac9469285279a06da00bc1210c15004e00580fb014d002e009814704be06c48d49167015607bc0db817b005e031400f8023003a186c007809b0162005c1d7802700160034014819500ae05f40e44029828a00d40798b7c8017186c0a381b7018a46a48b3802f04be01a443d800b034e195477e804a804f063401280690096069c005401d8046007200fc01f0047009c009814703de06c412f91a922ce00bc0ac826b055a02ac30d8143058e09140148409006d007e009814703de007430d83af02363cf4306401d8026051c090860b014e13341d780bb1745005e30d804706d9004e0138017003a008c022801f0012169405d811b008a186c0d891a91dfa066c0cc819501363ccc0269233002619140d381d702ea0162011c01d002e009c00780450c3602ec004811b2192008c16e80cb02ea3c5c098402381de2abc1168096803f008c00f401d802e009c01580270362026c0bd80452352459c8648f33003a16947ee81f9007643b45f2403ba2ce46a40659199005e3c5c0a081111b0d00ae30d81b1008a3bf40cd803703320fbc02692330122191478b805307aa0bfa00bc027008a186c015803b036213c400b91a922ce3bf41f780cb1e2e0b141a28645029900ee0158029804e011403881b10162026c0a28285003a00ec0148d54807711141428027007600d4280813300862df2015c0270176046c01581b100e205140128285013e00d40998b7d06f22eca015c0270176046c004804500560fcc12c80608057002405d8027001e011430d8073057e0b0c1708075009200ac0d886450c024c3c0588f8703d207041ad835502fa026203ac071004d01ce01380bb0236002402285e302e601cc162860d044a0d92039c027008a02ec08d85e302ea0b840388049005606c4987809901620a2c222885f04b501c6012804c80db4c940ad406b888a244c0548ba512410196091828280c701140f8815a80bb092c4e2405b80b2075c0ed8c4480b3102c08182f880a3003c08d804500ba186c03782b708da11bc2439151072a166c50283ed0191012e4b99230805300a409940498c920482023c11b0c1500960d88025000e0032012c02505ce04840104025850a009404081330c9200d600781171aad009601281b0805b091c23e87908053162442f906b15f62df2012c00f004202c4324811912be051200ec00919e9001e0078025008e00740038025008e003c001861d005a21bc02d885924fe00a42f48295070a2182016c00f000604841074007804a011c0078035005a001a01ac025008e003c05180350091011e7f28046806b00b40078241003900b6023800f004a000c7f28ba50242083c431402990ae18dc42c40258232003c0278025004f04840134025801e0c34003830d001e0074001831d061a442c3b487751c5219a489892d710b1003e06e8119000600a400789410162210424c811904a6245a007c0030b12003c4aa8914801f000c88587730cce13f40d884bf0006257c88587691dda0cbc038802510be244c00780348053046405681050152000c1d980cd01c500968fb802508aa000c0d884f1005a213c0258e14804b009403191f7022a00a42f1819302e201642b48577246a10340698ae4804b410c02880250089018e08c807103610096181861d07e23a4480c8fe501de087c2b8857900fa00941a680f501ca2ffa028c0511d2240642bc80599dfa1952028d17b0606000c028845500c60164073906f050a213c6a98ec11f6e019202cc06302160164023900080cb41bc3b1883909e20f02031c0471079016618181f880a3000c05f809b239a13b4097810b002e0c0c7db860c80870404772403f800604cc2c4808a806b442c02887750a7e19a4777860c802711c4031400b80de2232001d043000606c40058013013613c44a3807b12a21e7448e879f079a00b4471800d080e04b4149831f0dfe3c2472f8f0302c6059455d85590abe08cc1bb84a3082e106c2358447013900b623684f126360fc42da82f4802700b4496400b928e00b403d800b06562a0a005c00303620114005846d099a251c03d801312b607b49ac891c8027251c03d871d1df1002e23683f1128e01ec51a8a01007e20da001c1b10026000c08c807b065e026c4a3802d009e01c41f8800b14ea295c2cb889a801711744a3807b060e054c26d8ec90ee6189402c800a8027251c001809b00f605740168119080e1cac27f8043006a28640098a06808706cc0af85c90112136a009c0131461000e4a3807b000620dc548804f02423fa401380650b1e179c1bf8a35061a001a001c94700f6) (ReplayFast.packedGroup 5 0x6c4027800f050616041f8800700160044004812123520454009811303c60342008c00d0506001c0908ba2801f06c4027800b000e048400782b7014e182a007c00f001a001c000812100223d5c09587c50505004600580070242003c00681b1009e000430582b51e3204ac0088283001216040ea40118362002c02f8116801f00340d8804f0002002c06593250582098c0128fdf02a100360d8804f00160ac42ee800700020484032800d218e04aa006c1b1009e002c00381210bba01940d8804f00160aa4003812102263e8c14a8117055e459c90890c7040a493c6228bf30011001e005800f03ba46a48b38007001a00bc00981470bc605d2006c007036246a404d8f3322ce003c005811703ba013c000800d0036006400885e3001216940eb9233081606640cb80c5090a39c40b38f172099004600781170c36113c00490c91555003630d804f0022005405d800d0011005623780ba8023045c30d804f027200242d280110816121405d4011822e16942bb8135017611c40d3805b1e3205b2003c1b12352026c7999167001e002c08b81dd0c36013c00080110b4a095c00382f907aa0f5c151813900260054622825f1e32051c160401583b607940d380d48027459c8d4802f028e01b2003d0d7000e0244017808f068a050432380a4802306c48d4809b1e6600440038482802306c48d4809b1e66002c05881dd0c36013c0bd80f7002200f40a382b100de0db4306825f036e0e14237928d018a01440248e0902890046005861b001e06c408b801301ee0004008804919d500460d891a901363ccc058800f00020042009c269023900461cc86790892281418f805c801b01bc14180bd092d001e322864b009900060d880070c7204840008efd1c45000605d8011249e0044269848b09aa0034625815d009e05ec00386390242004c00480010066459c89e802f00aa3d5c87a82d515de01ac1a8400180120044269847f001a013c00386390026002c27a83d3002a10ac1f881150b4a2fcc000809100c500560038639001a13d41e981a302a62b9c21a807902c21dec04186a502ed004600386390242019c006804f000e18e4090860b00160ad400981230c0e08ac004815300220d1c8d49325040a1f9401881d5007d004677e87f4801b013c00386390242004c00580410226048c15a8005001202ec0b4846d070a0084894858121920752003c00b000e0104006801109e206240c691a90181004600b800d8362002c0098007024200340278011002a0c7400e910b0ed23bb43b886c302f612740a9816907e205ac186817f08ba08bc016807718fa137c0dc803901b21d4c1e883cf25cd)) (q (ReplayFast.packedGroup 2 0xc0d88005001a001c027800100160484007800900220adc9928f170d7e02ec85184f5090a0c1c01083d30b4a401a008c00b000206c4027800d000e048400780050c12182c1e2847f2421003e2f1800f0c12182c20c812b01c20b02007c2b7264a04aa002c00d000e06c4005846d01760484002400d801a) (ReplayFast.packedGroup 0 0x232))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26473 : (runProg 6 (evenMask 217) (s26473,get4 s26473 0) p26473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h32 h46 h47 h64 h78 h80 h87 h91 h96 h109 h112 h120 h122 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s26473 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4838 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z5505 u91 91) u120 120),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1968,(R Z6928 u46 46),Z1968,Z1968⟩,⟨(R u124 Z3096 124),Z7821,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z225,(R Z5091 u91 91),Z225,Z225⟩,⟨(R Z1205 u23 23),(R Z5784 u120 120),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2164,(R Z7172 u64 64),Z2164,Z2164⟩,Z3380⟩,⟨⟨Z464,(R (R Z5248 u23 23) u87 87),Z464,Z464⟩,⟨Z1490,Z6250,Z1490,Z1490⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R Z7528 u30 30) u47 47),(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,Z3683⟩,⟨⟨Z719,(R Z5332 u109 109),Z719,Z719⟩,⟨Z1788,Z6630,Z1788,Z1788⟩,⟨(R u117 Z2750 117),(R Z7691 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4864 u78 78) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),Z5558,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2009,Z7004,Z2009,Z2009⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7849 u46 46) u47 47),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z304 u23 23),(R (R Z5165 u109 109) u112 112),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1288,(R (R Z5848 u112 112) u120 120),Z1288,Z1288⟩,⟨(R Z2210 u47 47),(R (R Z7254 u30 30) u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3430⟩,⟨⟨Z523,(R (R Z5267 u23 23) u87 87),Z523,Z523⟩,⟨(R u32 Z1557 32),(R Z6398 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2608 u122 122),Z7582,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3738⟩,⟨⟨Z745,Z5388,Z745,Z745⟩,⟨(R u4 Z1825 4),(R (R Z6698 u46 46) u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2787 117),(R (R Z7731 u47 47) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R (R Z4250 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4930 u23 23) u87 87) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1076,Z5661,Z1076,Z1076⟩,⟨Z2033,Z7087,Z2033,Z2033⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u4 Z353 4),(R (R Z5199 u23 23) u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1338 u122 122),(R Z6014 u46 46),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2243,(R Z7333 u30 30),Z2243,Z2243⟩,Z3528⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R (R (R (R Z5285 u23 23) u87 87) u109 109) u112 112),(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z6486,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2667,(R (R Z7627 u46 46) u47 47),Z2667,Z2667⟩,Z3787⟩,⟨⟨(R u65 Z843 65),(R Z5443 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1862 68),(R Z6825 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2880 u64 64),(R (R Z7759 u30 30) u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4761 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5063 u23 23) u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1118,(R Z5727 u109 109),Z1118,Z1118⟩,⟨(R u57 Z2089 57),(R (R Z7134 u30 30) u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3323⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5217 u23 23) u87 87) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u124 Z1435 124),(R Z6100 u64 64),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2391,(R Z7369 u64 64),Z2391,Z2391⟩,Z3614⟩,⟨⟨Z615,(R (R (R Z5308 u23 23) u87 87) u120 120),Z615,Z615⟩,⟨Z1743,(R Z6552 u30 30),Z1743,Z1743⟩,⟨(R u53 Z2731 53),Z7655,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3854⟩,⟨⟨Z901,(R Z5476 u91 91),Z901,Z901⟩,⟨Z1928,(R Z6865 u46 46),Z1928,Z1928⟩,⟨(R u121 Z2943 121),Z7785,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R (R Z4783 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4845 u78 78) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z978 4),(R Z5528 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1972,(R Z6972 u30 30),Z1972,Z1972⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),(R (R Z7827 u46 46) u47 47),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨Z250,(R Z5108 u112 112),Z250,Z250⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5795 u109 109),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2171,Z7221,Z2171,Z2171⟩,Z3386⟩,⟨⟨Z482,(R (R Z5253 u23 23) u87 87),Z482,Z482⟩,⟨Z1498,Z6274,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7551 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3710⟩,⟨⟨(R u80 Z732 80),Z5352,(R u80 Z732 80),(R u80 Z732 80)⟩,⟨Z1797,Z6646,Z1797,Z1797⟩,⟨(R u53 Z2755 53),(R Z7695 u30 30),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R (R (R Z3983 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4878 u78 78) u109 109),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5565 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2016,(R Z7015 u64 64),Z2016,Z2016⟩,Z3198⟩,⟨⟨Z322,(R (R Z5174 u112 112) u120 120),Z322,Z322⟩,⟨Z1315,(R Z5871 u120 120),Z1315,Z1315⟩,⟨Z2219,(R Z7261 u46 46),Z2219,Z2219⟩,Z3458⟩,⟨⟨Z541,(R (R Z5271 u23 23) u87 87),Z541,Z541⟩,⟨Z1565,(R Z6412 u30 30),Z1565,Z1565⟩,⟨Z2623,(R Z7588 u30 30),Z2623,Z2623⟩,Z3758⟩,⟨⟨Z751,(R Z5396 u109 109),Z751,Z751⟩,⟨(R u4 Z1833 4),(R Z6710 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2807 53),(R Z7736 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R (R Z4339 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4956 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1098 u30 30),(R Z5686 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2044,(R Z7097 u30 30),Z2044,Z2044⟩,Z3247⟩,⟨⟨(R u68 Z367 68),(R (R Z5203 u23 23) u87 87),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1347,Z6038,Z1347,Z1347⟩,⟨(R Z2266 u60 60),(R Z7343 u30 30),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3569⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5290 u23 23) u87 87) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1689 65),(R Z6494 u30 30),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2700 124),Z7634,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3806⟩,⟨⟨(R u65 Z854 65),(R Z5452 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1874 53),(R Z6838 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2917 57),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R (R (R Z4769 u23 23) u78 78) u87 87) u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5067 u23 23) u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1122,(R Z5732 u112 112),Z1122,Z1122⟩,⟨(R u57 Z2097 57),(R Z7141 u46 46),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3339⟩,⟨⟨(R u65 Z427 65),(R (R Z5223 u23 23) u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),Z6146,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z7387 u64 64),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3635⟩,⟨⟨Z637,(R Z5317 u91 91),Z637,Z637⟩,⟨Z1750,(R (R Z6566 u30 30) u64 64),Z1750,Z1750⟩,⟨(R u117 Z2737 117),Z7662,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3873⟩,⟨⟨Z913,(R (R Z5483 u91 91) u109 109),Z913,Z913⟩,⟨Z1952,(R Z6877 u64 64),Z1952,Z1952⟩,⟨(R u57 Z2952 57),(R (R Z7791 u46 46) u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4792 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4852 u78 78) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z5538 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1976,(R Z6981 u64 64),Z1976,Z1976⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7835,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z270,(R Z5134 u120 120),Z270,Z270⟩,⟨(R u57 Z1242 57),(R Z5813 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2180,(R Z7234 u46 46),Z2180,Z2180⟩,Z3413⟩,⟨⟨(R Z491 u78 78),(R (R Z5258 u23 23) u87 87),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1535,Z6354,Z1535,Z1535⟩,⟨Z2576,(R (R Z7565 u47 47) u64 64),Z2576,Z2576⟩,Z3725⟩,⟨⟨(R u80 Z736 80),Z5362,(R u80 Z736 80),(R u80 Z736 80)⟩,⟨Z1805,Z6666,Z1805,Z1805⟩,⟨(R u53 Z2759 53),(R Z7701 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z4149⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4888 u78 78) u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5573 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2024,(R Z7030 u64 64),Z2024,Z2024⟩,(R Z3205 u122 122)⟩,⟨⟨(R Z332 u87 87),Z5186,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1320,Z5974,Z1320,Z1320⟩,⟨Z2230,(R Z7279 u46 46),Z2230,Z2230⟩,Z3491⟩,⟨⟨Z546,(R (R Z5276 u23 23) u87 87),Z546,Z546⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z6446 u64 64),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨Z2646,(R (R Z7596 u30 30) u64 64),Z2646,Z2646⟩,Z3762⟩,⟨⟨(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112),(R Z5419 u91 91),(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112)⟩,⟨(R u4 Z1838 4),Z6740,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2818 53),(R (R Z7740 u30 30) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4645 u109 109)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5017 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1105,(R Z5692 u112 112),Z1105,Z1105⟩,⟨Z2057,(R Z7114 u46 46),Z2057,Z2057⟩,(R Z3260 u123 123)⟩,⟨⟨(R u80 (R u68 Z377 68) 80),(R (R (R Z5208 u23 23) u87 87) u91 91),(R u80 (R u68 Z377 68) 80),(R u80 (R u68 Z377 68) 80)⟩,⟨Z1367,(R Z6062 u30 30),Z1367,Z1367⟩,⟨(R u124 Z2278 124),(R Z7356 u30 30),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3586⟩,⟨⟨(R u68 Z592 68),(R (R (R (R Z5294 u23 23) u87 87) u112 112) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1700 65),(R Z6518 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2715 u120 120),(R Z7644 u30 30),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3828⟩,⟨⟨Z882,(R Z5458 u91 91),Z882,Z882⟩,⟨(R u53 Z1891 53),(R (R Z6845 u30 30) u47 47),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2922 57),Z7770,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R (R Z4774 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z192 1),Z5076,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1126,(R Z5749 u120 120),Z1126,Z1126⟩,⟨(R u121 Z2119 121),(R Z7157 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3353⟩,⟨⟨Z436,(R (R (R Z5227 u23 23) u87 87) u109 109),Z436,Z436⟩,⟨Z1473,Z6170,Z1473,Z1473⟩,⟨Z2446,(R (R Z7396 u47 47) u64 64),Z2446,Z2446⟩,Z3645⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5321 u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1762,(R Z6590 u47 47),Z1762,Z1762⟩,⟨(R u117 Z2741 117),(R Z7672 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3877⟩,⟨⟨(R Z938 u23 23),(R (R Z5488 u91 91) u112 112),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1959,(R (R Z6882 u47 47) u64 64),Z1959,Z1959⟩,⟨(R u57 Z2956 57),(R Z7796 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R (R Z4804 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4857 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R Z5547 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2001 u47 47),(R (R Z6997 u30 30) u46 46),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7841 u47 47) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z280 u78 78),(R Z5149 u109 109),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1271 121),(R (R Z5833 u109 109) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2187 u122 122),(R Z7247 u64 64),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3424⟩,⟨⟨Z512,(R (R Z5262 u23 23) u87 87),Z512,Z512⟩,⟨(R (R Z1550 u78 78) u96 96),Z6382,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2585,(R Z7574 u46 46),Z2585,Z2585⟩,Z3732⟩,⟨⟨(R u80 Z740 80),(R Z5374 u109 109),(R u80 Z740 80),(R u80 Z740 80)⟩,⟨Z1815,(R Z6678 u47 47),Z1815,Z1815⟩,⟨(R u53 Z2763 53),(R Z7722 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R Z4200 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4904 u23 23) u87 87),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),Z5654,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2028,(R Z7036 u64 64),Z2028,Z2028⟩,Z3211⟩,⟨⟨(R u4 Z340 4),(R (R Z5194 u23 23) u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1328,Z5998,Z1328,Z1328⟩,⟨(R Z2239 u123 123),(R (R Z7291 u47 47) u64 64),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3501⟩,⟨⟨(R u4 Z560 4),(R (R Z5280 u23 23) u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6462,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2661 u123 123),(R Z7602 u47 47),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3778⟩,⟨⟨Z811,(R (R Z5423 u91 91) u109 109),Z811,Z811⟩,⟨(R u68 Z1854 68),(R Z6796 u30 30),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2846 117),(R (R Z7753 u30 30) u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R (R Z4753 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5058 u23 23) u87 87) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1113,Z5719,Z1113,Z1113⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7127 u64 64),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5213 u23 23) u87 87) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1400 32),Z6078,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z7361 u30 30) u64 64),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3594⟩,⟨⟨Z605,(R (R Z5302 u23 23) u87 87),Z605,Z605⟩,⟨Z1729,(R Z6536 u30 30),Z1729,Z1729⟩,⟨(R u53 Z2725 53),(R Z7650 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3835⟩,⟨⟨Z890,(R (R Z5465 u91 91) u109 109),Z890,Z890⟩,⟨(R u117 Z1909 117),(R Z6852 u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2939 121),(R Z7781 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R (R Z4778 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5081 u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1195,(R Z5767 u109 109),Z1195,Z1195⟩,⟨Z2151,(R (R Z7167 u46 46) u47 47),Z2151,Z2151⟩,Z3372⟩,⟨⟨Z453,(R (R (R Z5231 u23 23) u87 87) u120 120),Z453,Z453⟩,⟨Z1478,Z6202,Z1478,Z1478⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z7511 u64 64),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3675⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5328,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1770,(R Z6614 u46 46),Z1770,Z1770⟩,⟨(R u117 Z2745 117),(R (R Z7682 u46 46) u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3881⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5497 u91 91),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1964,(R Z6900 u64 64),Z1964,Z1964⟩,⟨(R u57 Z3013 57),Z7810,(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R (R (R Z4809 u78 78) u91 91) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4842 u78 78) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,(R Z5508 u91 91),Z970,Z970⟩,⟨Z1969,(R Z6931 u64 64),Z1969,Z1969⟩,⟨(R u124 Z3097 124),(R Z7822 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z228,(R (R Z5095 u91 91) u112 112),Z228,Z228⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5785 u120 120),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2166,(R Z7187 u64 64),Z2166,Z2166⟩,Z3382⟩,⟨⟨Z465,(R (R Z5249 u23 23) u87 87),Z465,Z465⟩,⟨Z1495,Z6262,Z1495,Z1495⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7529 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3684⟩,⟨⟨Z722,(R Z5333 u112 112),Z722,Z722⟩,⟨Z1789,Z6634,Z1789,Z1789⟩,⟨(R u117 Z2751 117),(R Z7692 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4867 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R (R Z5559 u109 109) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2011,(R Z7005 u46 46),Z2011,Z2011⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z7850 u46 46) u47 47) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z306 u23 23),(R (R Z5168 u109 109) u120 120),(R Z306 u23 23),(R Z306 u23 23)⟩,⟨Z1302,(R (R Z5849 u112 112) u120 120),Z1302,Z1302⟩,⟨(R Z2212 u47 47),(R (R Z7256 u30 30) u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3445⟩,⟨⟨Z526,(R (R Z5268 u23 23) u87 87),Z526,Z526⟩,⟨(R u32 Z1559 32),Z6402,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R Z2610 u122 122),(R Z7584 u46 46),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3739⟩,⟨⟨Z746,Z5389,Z746,Z746⟩,⟨(R u4 Z1827 4),(R (R Z6700 u46 46) u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2788 117),(R Z7733 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R (R Z4252 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4933 u23 23) u87 87) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1077,Z5662,Z1077,Z1077⟩,⟨Z2035,(R Z7091 u46 46),Z2035,Z2035⟩,(R Z3237 u47 47)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5200 u23 23) u87 87) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1339 u122 122),(R Z6018 u47 47),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2247,Z7334,Z2247,Z2247⟩,Z3531⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5286 u23 23) u87 87) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1659,(R Z6489 u64 64),Z1659,Z1659⟩,⟨Z2670,(R (R Z7629 u46 46) u64 64),Z2670,Z2670⟩,Z3789⟩,⟨⟨(R u65 Z845 65),(R (R Z5446 u91 91) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1863 68),(R Z6828 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2881 u64 64),(R (R Z7762 u30 30) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4764 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5064 u23 23) u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1119,(R (R Z5728 u109 109) u120 120),Z1119,Z1119⟩,⟨(R u57 Z2091 57),(R Z7135 u30 30),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3325⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5218 u23 23) u87 87) u91 91) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u124 Z1436 124),Z6122,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z7376 u64 64),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,Z3615⟩,⟨⟨Z618,(R (R (R Z5309 u23 23) u87 87) u120 120),Z618,Z618⟩,⟨Z1744,(R (R Z6554 u30 30) u46 46),Z1744,Z1744⟩,⟨(R u53 Z2732 53),(R Z7656 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3861⟩,⟨⟨Z903,(R (R Z5477 u91 91) u120 120),Z903,Z903⟩,⟨Z1937,(R Z6868 u64 64),Z1937,Z1937⟩,⟨(R u121 Z2944 121),(R Z7786 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4787 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4849 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z980 4),Z5531,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1973,Z6973,Z1973,Z1973⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R Z7829 u46 46) u64 64),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨Z251,Z5114,Z251,Z251⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5798 u112 112) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2173,(R Z7223 u46 46),Z2173,Z2173⟩,Z3388⟩,⟨⟨(R Z487 u78 78),(R (R (R Z5254 u23 23) u87 87) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1499,(R Z6278 u46 46),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7556 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3713⟩,⟨⟨(R u80 Z733 80),(R Z5355 u109 109),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨Z1799,(R Z6650 u64 64),Z1799,Z1799⟩,⟨(R u53 Z2756 53),(R (R Z7696 u30 30) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R (R (R Z3984 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5566 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2020,(R Z7021 u64 64),Z2020,Z2020⟩,Z3199⟩,⟨⟨(R Z328 u87 87),(R Z5177 u112 112),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1316,Z5954,Z1316,Z1316⟩,⟨Z2220,(R Z7262 u47 47),Z2220,Z2220⟩,Z3465⟩,⟨⟨(R Z543 u91 91),(R (R Z5272 u23 23) u87 87),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1566,Z6418,Z1566,Z1566⟩,⟨Z2634,(R Z7591 u30 30),Z2634,Z2634⟩,Z3759⟩,⟨⟨Z757,(R (R Z5399 u112 112) u120 120),Z757,Z757⟩,⟨(R u4 Z1834 4),(R Z6727 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2808 53),(R (R Z7737 u30 30) u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4520⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4968,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1100 u30 30),(R Z5687 u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2047,(R Z7106 u64 64),Z2047,Z2047⟩,Z3257⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R (R (R Z5204 u23 23) u87 87) u120 120),(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨Z1349,Z6050,Z1349,Z1349⟩,⟨(R Z2267 u60 60),(R Z7349 u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3574⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5291 u23 23) u87 87) u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1692 65),(R Z6496 u30 30),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2701 124),Z7641,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3823⟩,⟨⟨Z859,(R Z5453 u91 91),Z859,Z859⟩,⟨(R u53 Z1879 53),(R Z6839 u30 30),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2918 57),(R (R Z7766 u30 30) u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R (R Z4770 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5068 u23 23) u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1123,(R (R Z5734 u112 112) u120 120),Z1123,Z1123⟩,⟨(R u57 Z2100 57),(R Z7142 u47 47),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3341⟩,⟨⟨(R u65 Z428 65),(R (R Z5224 u23 23) u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),(R Z6154 u46 46),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2400 u78 78) u112 112),(R (R Z7392 u46 46) u47 47),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3637⟩,⟨⟨Z639,(R Z5318 u91 91),Z639,Z639⟩,⟨Z1755,(R (R Z6568 u30 30) u64 64),Z1755,Z1755⟩,⟨(R u117 Z2738 117),(R Z7663 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3874⟩,⟨⟨Z914,(R (R (R Z5484 u91 91) u109 109) u120 120),Z914,Z914⟩,⟨Z1954,(R (R Z6878 u46 46) u47 47),Z1954,Z1954⟩,⟨(R u57 Z2953 57),(R (R Z7793 u46 46) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4795 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4853 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z5540,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1977,(R Z6982 u30 30),Z1977,Z1977⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7836 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z275 u78 78),Z5137,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1248 57),(R (R (R Z5819 u109 109) u112 112) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2183 u122 122),(R Z7237 u64 64),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3415⟩,⟨⟨(R Z492 u78 78),(R (R Z5259 u23 23) u87 87),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1544,Z6358,Z1544,Z1544⟩,⟨Z2581,Z7567,Z2581,Z2581⟩,Z3726⟩,⟨⟨(R u80 Z737 80),(R Z5366 u112 112),(R u80 Z737 80),(R u80 Z737 80)⟩,⟨Z1808,(R Z6669 u64 64),Z1808,Z1808⟩,⟨(R u53 Z2760 53),(R Z7704 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R (R Z4196 u23 23) u87 87) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4890 u78 78) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5582 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2025,(R (R Z7031 u46 46) u47 47),Z2025,Z2025⟩,(R Z3206 u122 122)⟩,⟨⟨(R Z333 u87 87),(R Z5188 u120 120),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1322,Z5982,Z1322,Z1322⟩,⟨Z2233,(R Z7282 u64 64),Z2233,Z2233⟩,Z3495⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5277 u23 23) u87 87) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),Z6450,(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨Z2649,Z7599,Z2649,Z2649⟩,Z3763⟩,⟨⟨(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112),(R Z5420 u91 91),(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112)⟩,⟨(R u68 Z1848 68),(R Z6747 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2820 53),(R Z7743 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4647 u109 109)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5052 u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1107,(R Z5703 u120 120),Z1107,Z1107⟩,⟨Z2060,(R Z7117 u64 64),Z2060,Z2060⟩,Z3261⟩,⟨⟨(R u80 (R u68 Z378 68) 80),(R (R (R Z5210 u23 23) u87 87) u91 91),(R u80 (R u68 Z378 68) 80),(R u80 (R u68 Z378 68) 80)⟩,⟨Z1394,Z6066,Z1394,Z1394⟩,⟨(R u124 Z2282 124),(R (R Z7358 u30 30) u46 46),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3589⟩,⟨⟨Z599,(R (R (R Z5296 u23 23) u87 87) u112 112),Z599,Z599⟩,⟨(R u65 Z1703 65),(R Z6522 u47 47),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2721 53),(R Z7646 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3829⟩,⟨⟨Z885,(R Z5459 u91 91),Z885,Z885⟩,⟨(R u117 Z1900 117),(R Z6846 u30 30),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2927 57),(R Z7772 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R (R Z4775 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5077,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1127,Z5755,Z1127,Z1127⟩,⟨(R u121 Z2123 121),(R Z7159 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3355⟩,⟨⟨Z440,(R (R (R Z5228 u23 23) u87 87) u112 112),Z440,Z440⟩,⟨Z1474,Z6186,Z1474,Z1474⟩,⟨Z2447,(R Z7397 u64 64),Z2447,Z2447⟩,Z3647⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5322 u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1763,Z6602,Z1763,Z1763⟩,⟨(R u117 Z2742 117),(R Z7674 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3878⟩,⟨⟨(R Z940 u23 23),(R (R (R Z5490 u91 91) u112 112) u120 120),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1961,(R Z6883 u64 64),Z1961,Z1961⟩,⟨(R u57 Z3010 57),(R Z7799 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R (R Z4806 u78 78) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4858 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),Z5550,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2003 u47 47),(R (R Z6998 u30 30) u47 47),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7842 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z281,(R Z5153 u120 120),Z281,Z281⟩,⟨(R u121 Z1279 121),(R (R Z5834 u109 109) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2188 u122 122),(R Z7248 u30 30),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3425⟩,⟨⟨Z514,(R (R Z5263 u23 23) u87 87),Z514,Z514⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6386 u46 46),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2598,Z7576,Z2598,Z2598⟩,Z3733⟩,⟨⟨(R u80 Z741 80),(R Z5378 u120 120),(R u80 Z741 80),(R u80 Z741 80)⟩,⟨Z1816,Z6682,Z1816,Z1816⟩,⟨(R u117 Z2784 117),(R Z7723 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R (R (R Z4221 u23 23) u87 87) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4911,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5655 u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2029,(R Z7052 u64 64),Z2029,Z2029⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u4 Z341 4),(R (R Z5196 u23 23) u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1331,Z6002,Z1331,Z1331⟩,⟨(R Z2240 u123 123),(R Z7292 u64 64),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3503⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5281 u23 23) u87 87) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z6474,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R Z2663 u123 123),(R Z7604 u64 64),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3780⟩,⟨⟨(R u1 Z814 1),(R (R Z5424 u91 91) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1857 68),(R Z6805 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2857 u87 87) u120 120),(R (R Z7755 u30 30) u46 46),(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩,(R Z4756 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5059 u23 23) u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1114,Z5720,Z1114,Z1114⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7128 u30 30),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3317⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5214 u23 23) u87 87) u91 91) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1405 32),(R Z6090 u47 47),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2318 u46 46) u47 47),Z7364,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3595⟩,⟨⟨Z606,(R (R (R Z5303 u23 23) u87 87) u120 120),Z606,Z606⟩,⟨Z1734,(R Z6538 u30 30),Z1734,Z1734⟩,⟨(R u53 Z2726 53),(R (R Z7651 u30 30) u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3837⟩,⟨⟨Z895,(R (R Z5469 u91 91) u120 120),Z895,Z895⟩,⟨(R u117 Z1913 117),(R Z6853 u47 47),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2940 121),Z7782,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R (R Z4779 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5083,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1197 32),(R (R Z5770 u112 112) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2159 u46 46),(R Z7168 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3373⟩,⟨⟨Z459,(R (R Z5233 u23 23) u87 87),Z459,Z459⟩,⟨Z1479,Z6210,Z1479,Z1479⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z7522 u30 30),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3677⟩,⟨⟨Z705,Z5329,Z705,Z705⟩,⟨Z1773,(R Z6618 u47 47),Z1773,Z1773⟩,⟨(R u117 Z2747 117),(R (R Z7684 u46 46) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3882⟩,⟨⟨(R Z966 u87 87),(R Z5498 u91 91),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1965,(R Z6907 u30 30),Z1965,Z1965⟩,⟨(R u57 Z3014 57),(R Z7811 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R (R Z4812 u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4843 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),Z5521,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1970,(R Z6958 u64 64),Z1970,Z1970⟩,⟨(R u124 Z3098 124),(R Z7823 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z248,(R Z5101 u91 91),Z248,Z248⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R Z5789 u109 109) u112 112),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨Z2167,Z7213,Z2167,Z2167⟩,Z3384⟩,⟨⟨Z466,(R (R (R Z5250 u23 23) u87 87) u109 109),Z466,Z466⟩,⟨Z1496,Z6266,Z1496,Z1496⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7530 u30 30) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3691⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z5336 u120 120),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨Z1790,(R Z6638 u46 46),Z1790,Z1790⟩,⟨(R u117 Z2752 117),(R (R Z7693 u30 30) u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R (R (R Z3981 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4869 u78 78) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R (R Z5562 u109 109) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2012,(R Z7006 u47 47),Z2012,Z2012⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7851 u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z307 u23 23),(R Z5170 u109 109),(R Z307 u23 23),(R Z307 u23 23)⟩,⟨(R Z1310 u30 30),(R Z5858 u120 120),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2216,Z7259,Z2216,Z2216⟩,Z3452⟩,⟨⟨Z532,(R (R (R Z5269 u23 23) u87 87) u109 109),Z532,Z532⟩,⟨(R u32 Z1560 32),Z6406,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2611 u122 122),Z7586,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3741⟩,⟨⟨Z747,(R (R Z5393 u109 109) u120 120),Z747,Z747⟩,⟨(R u4 Z1828 4),(R Z6702 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2789 117),(R Z7734 u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4310⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4936 u23 23) u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,(R Z5676 u120 120),Z1088,Z1088⟩,⟨Z2038,Z7093,Z2038,Z2038⟩,Z3245⟩,⟨⟨(R u80 (R u68 Z365 68) 80),(R (R (R Z5201 u23 23) u87 87) u112 112),(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨(R Z1340 u122 122),Z6030,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2255,(R Z7339 u46 46),Z2255,Z2255⟩,Z3550⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5287 u23 23) u87 87) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u1 Z1663 1),(R Z6490 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2690 u60 60),(R (R Z7631 u47 47) u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3799⟩,⟨⟨(R u65 Z849 65),(R (R Z5447 u91 91) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1864 68),(R Z6829 u30 30),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2883 u64 64),(R (R (R Z7763 u30 30) u46 46) u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5065 u23 23) u87 87) u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1120,(R Z5730 u109 109),Z1120,Z1120⟩,⟨(R u57 Z2093 57),(R (R Z7136 u30 30) u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3331⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5220 u23 23) u87 87) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6138,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z7382 u64 64),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,Z3619⟩,⟨⟨Z619,(R (R Z5312 u23 23) u87 87),Z619,Z619⟩,⟨Z1746,(R (R Z6560 u30 30) u47 47),Z1746,Z1746⟩,⟨(R u53 Z2735 53),(R Z7657 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3866⟩,⟨⟨Z908,(R Z5480 u91 91),Z908,Z908⟩,⟨(R Z1945 u46 46),(R Z6870 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z7787 u46 46),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,(R Z4788 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4850 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),Z5533,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1974,Z6976,Z1974,Z1974⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z7831 u47 47) u64 64),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨Z258,(R Z5130 u109 109),Z258,Z258⟩,⟨Z1235,Z5809,Z1235,Z1235⟩,⟨Z2175,(R Z7228 u30 30),Z2175,Z2175⟩,Z3390⟩,⟨⟨(R Z488 u78 78),(R (R Z5256 u23 23) u87 87),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1531,(R Z6282 u47 47),Z1531,Z1531⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7560 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3718⟩,⟨⟨(R u80 Z734 80),(R Z5356 u112 112),(R u80 Z734 80),(R u80 Z734 80)⟩,⟨Z1802,(R Z6658 u46 46),Z1802,Z1802⟩,⟨(R u53 Z2757 53),Z7699,(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4004 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4882 u78 78) u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1018,(R (R Z5568 u112 112) u120 120),Z1018,Z1018⟩,⟨Z2021,(R Z7023 u46 46),Z2021,Z2021⟩,Z3200⟩,⟨⟨Z329,(R Z5179 u120 120),Z329,Z329⟩,⟨Z1317,Z5958,Z1317,Z1317⟩,⟨Z2222,(R Z7264 u64 64),Z2222,Z2222⟩,Z3488⟩,⟨⟨(R Z544 u91 91),(R (R (R Z5273 u23 23) u87 87) u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1569,(R Z6434 u46 46),Z1569,Z1569⟩,⟨Z2635,(R (R Z7593 u30 30) u46 46),Z2635,Z2635⟩,Z3760⟩,⟨⟨(R (R u80 (R Z805 u78 78) 80) u96 96),(R Z5413 u120 120),(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R u80 (R Z805 u78 78) 80) u96 96)⟩,⟨(R u4 Z1836 4),(R Z6730 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2809 53),(R (R Z7738 u30 30) u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z4633 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4975 u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1102 u30 30),(R Z5688 u112 112),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2050,(R Z7108 u30 30),Z2050,Z2050⟩,(R Z3258 u123 123)⟩,⟨⟨(R u68 Z372 68),(R (R Z5206 u23 23) u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1358,Z6054,Z1358,Z1358⟩,⟨(R u124 Z2271 124),(R Z7352 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3575⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R (R (R Z5292 u23 23) u87 87) u112 112),(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨(R u65 Z1694 65),Z6498,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2706 124),(R Z7642 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3826⟩,⟨⟨Z864,(R (R Z5456 u91 91) u109 109),Z864,Z864⟩,⟨(R u53 Z1885 53),(R Z6842 u30 30),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2920 57),(R (R (R Z7767 u30 30) u47 47) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R (R Z4772 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z5071 u23 23) u87 87),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1124,(R Z5737 u112 112),Z1124,Z1124⟩,⟨(R u121 Z2112 121),(R Z7144 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3351⟩,⟨⟨(R u65 Z430 65),(R (R Z5225 u23 23) u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),(R Z6158 u47 47),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2444,(R Z7393 u46 46),Z2444,Z2444⟩,Z3641⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5319 u91 91) u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1760,Z6570,Z1760,Z1760⟩,⟨(R u117 Z2739 117),(R Z7666 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3875⟩,⟨⟨Z915,(R (R Z5486 u91 91) u109 109),Z915,Z915⟩,⟨Z1955,(R Z6879 u46 46),Z1955,Z1955⟩,⟨(R u57 Z2954 57),(R Z7794 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R (R Z4802 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4854 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z5541,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1984,(R Z6992 u30 30),Z1984,Z1984⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7837 u46 46) u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z276 u78 78),(R Z5140 u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1268 121),(R (R Z5822 u109 109) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2185 u122 122),(R Z7238 u30 30),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3417⟩,⟨⟨Z493,(R (R (R Z5260 u23 23) u87 87) u109 109),Z493,Z493⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6362 u30 30),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2582,(R Z7568 u30 30),Z2582,Z2582⟩,Z3729⟩,⟨⟨(R u80 Z738 80),(R Z5369 u120 120),(R u80 Z738 80),(R u80 Z738 80)⟩,⟨Z1813,(R Z6670 u64 64),Z1813,Z1813⟩,⟨(R u53 Z2761 53),(R Z7708 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R Z4197 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4894 u78 78) u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5583 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2026,(R (R Z7033 u46 46) u64 64),Z2026,Z2026⟩,(R Z3207 u122 122)⟩,⟨⟨Z334,(R Z5189 u120 120),Z334,Z334⟩,⟨Z1325,Z5986,Z1325,Z1325⟩,⟨(R Z2236 u123 123),(R (R Z7287 u46 46) u47 47),(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3496⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5278 u23 23) u87 87) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R Z6454 u30 30),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨Z2658,Z7600,Z2658,Z2658⟩,Z3775⟩,⟨⟨(R (R (R u80 Z809 80) u96 96) u112 112),(R Z5421 u91 91),(R (R (R u80 Z809 80) u96 96) u112 112),(R (R (R u80 Z809 80) u96 96) u112 112)⟩,⟨(R u68 Z1851 68),(R Z6763 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2843 117),(R (R Z7744 u30 30) u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R (R Z4734 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5053 u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1108,(R Z5704 u120 120),Z1108,Z1108⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z7118 u30 30),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,(R Z3263 u123 123)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5211 u23 23) u87 87) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1395 32),Z6070,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 Z2284 124),(R (R Z7359 u30 30) u47 47),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3591⟩,⟨⟨Z602,(R (R (R Z5297 u23 23) u87 87) u112 112),Z602,Z602⟩,⟨Z1706,(R Z6530 u64 64),Z1706,Z1706⟩,⟨(R u53 Z2722 53),(R (R Z7648 u30 30) u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3830⟩,⟨⟨Z887,(R (R Z5460 u91 91) u120 120),Z887,Z887⟩,⟨(R u117 Z1903 117),(R (R Z6847 u30 30) u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2928 57),(R Z7778 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R (R (R Z4776 u23 23) u78 78) u87 87) u109 109)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5079,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1128,(R Z5757 u120 120),Z1128,Z1128⟩,⟨(R u121 Z2125 121),(R Z7162 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3357⟩,⟨⟨Z446,(R (R Z5229 u23 23) u87 87),Z446,Z446⟩,⟨Z1475,Z6190,Z1475,Z1475⟩,⟨(R (R Z2448 u109 109) u112 112),Z7495,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3651⟩,⟨⟨Z657,(R Z5325 u91 91),Z657,Z657⟩,⟨Z1764,Z6606,Z1764,Z1764⟩,⟨(R u117 Z2743 117),(R Z7677 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3879⟩,⟨⟨(R Z942 u23 23),(R (R Z5492 u91 91) u112 112),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1962,(R Z6897 u46 46),Z1962,Z1962⟩,⟨(R u57 Z3011 57),Z7803,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4807 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4861 u78 78) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z5555 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2004,(R Z6999 u30 30),Z2004,Z2004⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7845 u46 46) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z302 u23 23),Z5156,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R u121 Z1280 121),(R Z5837 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,(R Z7251 u30 30),Z2189,Z2189⟩,Z3427⟩,⟨⟨Z515,(R (R (R Z5264 u23 23) u87 87) u120 120),Z515,Z515⟩,⟨Z1553,(R Z6390 u47 47),Z1553,Z1553⟩,⟨Z2602,(R Z7577 u64 64),Z2602,Z2602⟩,Z3735⟩,⟨⟨Z743,Z5381,Z743,Z743⟩,⟨Z1818,(R (R Z6690 u46 46) u47 47),Z1818,Z1818⟩,⟨(R u117 Z2785 117),(R (R Z7727 u46 46) u47 47),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R (R Z4237 u23 23) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4922 u23 23) u87 87) u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),Z5657,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2030,(R Z7067 u64 64),Z2030,Z2030⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z346 4),(R (R Z5197 u23 23) u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1336 u122 122),Z6006,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2241 u123 123),(R Z7310 u30 30),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3505⟩,⟨⟨(R u4 Z566 4),(R (R Z5283 u23 23) u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z6478 u46 46),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R Z2665 u123 123),(R Z7619 u46 46),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3782⟩,⟨⟨(R u1 Z817 1),(R (R Z5427 u91 91) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1859 68),(R Z6819 u30 30),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2869,(R (R Z7756 u30 30) u47 47),Z2869,Z2869⟩,(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5061 u23 23) u87 87),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1115,(R Z5721 u120 120),Z1115,Z1115⟩,⟨Z2083,(R Z7131 u30 30),Z2083,Z2083⟩,Z3319⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5215 u23 23) u87 87) u91 91) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1406 32),Z6094,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z7366 u46 46),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3596⟩,⟨⟨Z608,(R (R Z5305 u23 23) u87 87),Z608,Z608⟩,⟨Z1735,(R Z6540 u30 30),Z1735,Z1735⟩,⟨(R u53 Z2728 53),Z7653,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3840⟩,⟨⟨Z897,(R Z5472 u91 91),Z897,Z897⟩,⟨(R Z1919 u109 109),(R Z6855 u64 64),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2941 121),(R Z7783 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R (R (R Z4780 u23 23) u78 78) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5087,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1200 32),Z5778,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2161 u46 46),(R (R Z7169 u46 46) u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3375⟩,⟨⟨Z461,(R (R Z5234 u23 23) u87 87),Z461,Z461⟩,⟨Z1481,(R Z6218 u46 46),Z1481,Z1481⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R Z7525 u30 30),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,Z3680⟩,⟨⟨Z716,Z5330,Z716,Z716⟩,⟨Z1782,Z6622,Z1782,Z1782⟩,⟨(R u117 Z2748 117),(R (R Z7686 u47 47) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3883⟩,⟨⟨(R Z967 u91 91),(R Z5502 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1966,Z6910,Z1966,Z1966⟩,⟨(R u57 Z3015 57),(R (R Z7812 u46 46) u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R (R Z4819 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4844 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R Z5525 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1971,(R Z6970 u64 64),Z1971,Z1971⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z7826 u64 64),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨Z249,Z5104,Z249,Z249⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R Z5792 u109 109) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z2169,(R Z7217 u30 30),Z2169,Z2169⟩,Z3385⟩,⟨⟨Z476,(R (R (R Z5251 u23 23) u87 87) u112 112),Z476,Z476⟩,⟨Z1497,Z6270,Z1497,Z1497⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7533,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3707⟩,⟨⟨(R (R Z729 u16 16) u47 47),Z5339,(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨Z1796,(R Z6642 u47 47),Z1796,Z1796⟩,⟨(R u53 Z2754 53),(R (R Z7694 u30 30) u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R (R (R Z3982 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5564 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2014,(R Z7008 u64 64),Z2014,Z2014⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7852 u47 47) u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z316,(R Z5171 u109 109),Z316,Z316⟩,⟨(R Z1311 u30 30),(R Z5859 u120 120),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2217,Z7260,Z2217,Z2217⟩,Z3456⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5270 u23 23) u87 87) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1563 32),(R Z6410 u30 30),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2613,(R Z7587 u64 64),Z2613,Z2613⟩,Z3756⟩,⟨⟨Z748,(R Z5395 u109 109),Z748,Z748⟩,⟨(R u4 Z1831 4),(R (R Z6708 u47 47) u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2806,(R Z7735 u30 30),Z2806,Z2806⟩,(R (R Z4337 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4942,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1097 u30 30),(R (R Z5683 u109 109) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2039,(R Z7094 u64 64),Z2039,Z2039⟩,Z3246⟩,⟨⟨(R u68 Z366 68),(R (R Z5202 u23 23) u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1346,Z6034,Z1346,Z1346⟩,⟨Z2264,(R Z7342 u64 64),Z2264,Z2264⟩,Z3566⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R (R (R (R Z5288 u23 23) u87 87) u109 109) u120 120),(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨(R u1 Z1666 1),(R Z6492 u64 64),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u124 Z2694 124),(R Z7633 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3801⟩,⟨⟨(R u65 Z851 65),(R (R Z5450 u91 91) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z6835 u46 46),Z1871,Z1871⟩,⟨(R u57 Z2914 57),(R (R Z7764 u30 30) u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R (R Z4768 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z175,(R (R (R Z5066 u23 23) u87 87) u112 112),Z175,Z175⟩,⟨Z1121,(R Z5731 u109 109),Z1121,Z1121⟩,⟨(R u57 Z2095 57),Z7139,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3337⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5221 u23 23) u87 87) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,Z6142,Z1447,Z1447⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z7384 u46 46),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,Z3620⟩,⟨⟨Z621,(R Z5316 u91 91),Z621,Z621⟩,⟨Z1749,(R Z6562 u30 30),Z1749,Z1749⟩,⟨(R u53 Z2736 53),(R Z7659 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3868⟩,⟨⟨Z911,(R (R (R Z5481 u91 91) u109 109) u112 112),Z911,Z911⟩,⟨(R Z1948 u46 46),(R Z6873 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2951 57),(R Z7790 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4789 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4851 u78 78) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R Z5535 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1975,(R Z6978 u46 46),Z1975,Z1975⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z7832 u64 64),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨Z264,(R Z5131 u112 112),Z264,Z264⟩,⟨(R u57 Z1239 57),(R Z5812 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2177,Z7229,Z2177,Z2177⟩,Z3412⟩,⟨⟨Z490,(R (R Z5257 u23 23) u87 87),Z490,Z490⟩,⟨Z1533,Z6286,Z1533,Z1533⟩,⟨Z2560,(R Z7562 u46 46),Z2560,Z2560⟩,Z3719⟩,⟨⟨(R u80 Z735 80),(R Z5359 u120 120),(R u80 Z735 80),(R u80 Z735 80)⟩,⟨Z1803,(R Z6662 u47 47),Z1803,Z1803⟩,⟨(R u53 Z2758 53),Z7700,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R Z5571 u112 112),Z1023,Z1023⟩,⟨Z2022,(R Z7026 u64 64),Z2022,Z2022⟩,Z3204⟩,⟨⟨(R Z330 u87 87),Z5182,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1319,Z5966,Z1319,Z1319⟩,⟨Z2224,(R Z7274 u46 46),Z2224,Z2224⟩,Z3489⟩,⟨⟨(R Z545 u91 91),(R (R Z5275 u23 23) u87 87),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1595,(R Z6438 u47 47),Z1595,Z1595⟩,⟨Z2645,(R (R Z7594 u30 30) u47 47),Z2645,Z2645⟩,Z3761⟩,⟨⟨(R (R u80 (R Z806 u78 78) 80) u112 112),(R Z5414 u120 120),(R (R u80 (R Z806 u78 78) 80) u112 112),(R (R u80 (R Z806 u78 78) 80) u112 112)⟩,⟨(R u4 Z1837 4),(R Z6738 u30 30),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2817 53),(R Z7739 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4635 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5007,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1103,(R (R Z5689 u112 112) u120 120),Z1103,Z1103⟩,⟨Z2053,Z7109,Z2053,Z2053⟩,(R Z3259 u123 123)⟩,⟨⟨(R u68 Z373 68),(R (R Z5207 u23 23) u87 87),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1364,Z6058,Z1364,Z1364⟩,⟨(R u124 Z2276 124),(R Z7353 u30 30),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3577⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R (R (R Z5293 u23 23) u87 87) u112 112),(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨(R u65 Z1698 65),Z6502,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2707 124),(R Z7643 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3827⟩,⟨⟨Z877,(R (R Z5457 u91 91) u112 112),Z877,Z877⟩,⟨(R u53 Z1888 53),(R (R Z6844 u30 30) u46 46),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2921 57),(R (R Z7768 u30 30) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R (R Z4773 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5072 u23 23) u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1125,(R Z5748 u120 120),Z1125,Z1125⟩,⟨(R u121 Z2117 121),(R Z7151 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3352⟩,⟨⟨(R u65 Z431 65),(R (R Z5226 u23 23) u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),Z6162,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2445,(R (R Z7394 u46 46) u64 64),Z2445,Z2445⟩,Z3644⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z5320 u91 91) u112 112),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1761,(R Z6586 u46 46),Z1761,Z1761⟩,⟨(R u117 Z2740 117),(R Z7669 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3876⟩,⟨⟨Z916,(R (R Z5487 u91 91) u109 109),Z916,Z916⟩,⟨Z1957,(R (R Z6880 u46 46) u64 64),Z1957,Z1957⟩,⟨(R u57 Z2955 57),(R (R Z7795 u47 47) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4803 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4855 u78 78) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R Z5544 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1998 u47 47),(R Z6995 u30 30),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7839 u46 46) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z279 u78 78),(R Z5141 u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1270 121),(R Z5827 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2186 u122 122),Z7242,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3422⟩,⟨⟨Z500,(R (R (R Z5261 u23 23) u87 87) u112 112),Z500,Z500⟩,⟨(R (R Z1549 u78 78) u96 96),Z6370,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2583,Z7569,Z2583,Z2583⟩,Z3730⟩,⟨⟨(R u80 Z739 80),Z5371,(R u80 Z739 80),(R u80 Z739 80)⟩,⟨Z1814,(R Z6674 u46 46),Z1814,Z1814⟩,⟨(R u53 Z2762 53),(R Z7719 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R Z4199 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4900 u78 78) u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),Z5586,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2027,(R (R Z7035 u47 47) u64 64),Z2027,Z2027⟩,(R Z3209 u122 122)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5193 u23 23) u87 87) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1326,(R Z5990 u30 30),Z1326,Z1326⟩,⟨(R Z2238 u123 123),(R (R Z7289 u46 46) u64 64),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3500⟩,⟨⟨(R u4 Z555 4),(R (R Z5279 u23 23) u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1611 32),Z6458,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2660 u123 123),(R Z7601 u46 46),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3776⟩,⟨⟨(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112),(R Z5422 u91 91),(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112)⟩,⟨(R u68 Z1853 68),(R Z6778 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2844 117),(R (R Z7747 u30 30) u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R (R (R Z4751 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5057 u23 23) u87 87),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1110,(R Z5713 u120 120),Z1110,Z1110⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7124 u46 46),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u124 Z3291 124)⟩,⟨⟨Z387,(R (R (R Z5212 u23 23) u87 87) u91 91),Z387,Z387⟩,⟨Z1396,Z6074,Z1396,Z1396⟩,⟨(R Z2290 u112 112),(R Z7360 u30 30),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3593⟩,⟨⟨Z603,(R (R Z5301 u23 23) u87 87),Z603,Z603⟩,⟨Z1712,(R Z6534 u30 30),Z1712,Z1712⟩,⟨(R u53 Z2724 53),(R (R Z7649 u30 30) u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3833⟩,⟨⟨Z888,(R Z5462 u91 91),Z888,Z888⟩,⟨(R u117 Z1907 117),Z6850,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2929 57),(R Z7779 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R (R (R Z4777 u23 23) u78 78) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5080 u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1182,(R (R Z5764 u109 109) u120 120),Z1182,Z1182⟩,⟨Z2136,(R Z7166 u64 64),Z2136,Z2136⟩,Z3359⟩,⟨⟨Z452,(R (R Z5230 u23 23) u87 87),Z452,Z452⟩,⟨Z1476,(R Z6194 u30 30),Z1476,Z1476⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z7502 u30 30),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3671⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5326 u91 91),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1765,Z6610,Z1765,Z1765⟩,⟨(R u117 Z2744 117),(R Z7681 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3880⟩,⟨⟨Z947,(R (R Z5493 u91 91) u112 112),Z947,Z947⟩,⟨Z1963,(R Z6898 u47 47),Z1963,Z1963⟩,⟨(R u57 Z3012 57),Z7806,(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R (R Z4808 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4863 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),Z5557,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2008,(R (R Z7000 u30 30) u64 64),Z2008,Z2008⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7847 u47 47) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z303,(R Z5158 u112 112),Z303,Z303⟩,⟨(R Z1282 u91 91),(R (R Z5839 u112 112) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2198,(R (R Z7253 u30 30) u46 46),Z2198,Z2198⟩,Z3428⟩,⟨⟨Z517,(R (R Z5266 u23 23) u87 87),Z517,Z517⟩,⟨(R u32 Z1554 32),Z6394,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2607 u122 122),(R Z7578 u30 30),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3737⟩,⟨⟨Z744,(R Z5382 u109 109),Z744,Z744⟩,⟨(R u4 Z1822 4),(R Z6694 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2786 117),(R (R Z7729 u46 46) u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R (R (R Z4239 u23 23) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4923 u23 23) u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5659 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2032,(R Z7085 u30 30),Z2032,Z2032⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u4 Z347 4),(R (R Z5198 u23 23) u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1337 u122 122),Z6010,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2242,(R Z7319 u64 64),Z2242,Z2242⟩,Z3527⟩,⟨⟨(R u68 Z574 68),(R (R Z5284 u23 23) u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z6482 u47 47),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2666,(R Z7622 u64 64),Z2666,Z2666⟩,Z3786⟩,⟨⟨(R u65 Z840 65),(R Z5430 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1860 68),Z6820,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2878,(R (R Z7758 u30 30) u64 64),Z2878,Z2878⟩,(R Z4758 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5062 u23 23) u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1116,Z5723,Z1116,Z1116⟩,⟨(R u57 Z2086 57),(R (R Z7133 u30 30) u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3321⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5216 u23 23) u87 87) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1418 u60 60),(R Z6098 u64 64),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2320 u46 46),(R Z7367 u47 47),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3613⟩,⟨⟨Z609,(R (R Z5306 u23 23) u87 87),Z609,Z609⟩,⟨Z1736,(R Z6546 u30 30),Z1736,Z1736⟩,⟨(R u53 Z2729 53),Z7654,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3841⟩,⟨⟨Z899,(R (R Z5474 u91 91) u112 112),Z899,Z899⟩,⟨Z1924,(R Z6862 u64 64),Z1924,Z1924⟩,⟨(R u121 Z2942 121),(R Z7784 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R (R Z4782 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5088 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1202 32),Z5782,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2163,(R (R Z7171 u47 47) u64 64),Z2163,Z2163⟩,Z3376⟩,⟨⟨Z462,(R (R Z5247 u23 23) u87 87),Z462,Z462⟩,⟨Z1485,(R Z6222 u47 47),Z1485,Z1485⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R Z7527 u30 30) u46 46),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,Z3682⟩,⟨⟨Z717,Z5331,Z717,Z717⟩,⟨Z1787,(R Z6626 u64 64),Z1787,Z1787⟩,⟨(R u117 Z2749 117),(R Z7688 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3884⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z5504 u91 91) u120 120),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1967,(R Z6916 u64 64),Z1967,Z1967⟩,⟨(R u124 Z3095 124),(R (R Z7814 u46 46) u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩,(R (R Z4822 u78 78) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26473 ok26473)
